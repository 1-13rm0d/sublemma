#!/usr/bin/env python3
"""Plan Go CI from a PR merge checkout, defaulting to the complete suite."""

import argparse
import json
import os
import re
import subprocess
from dataclasses import dataclass
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
TOOLS = ROOT / "tools"
MODULE = "github.com/1-13rm0d/sublemma/tools"
INDEX = "./internal/toolindex"
CORE = "./internal/leancore"
SUBPROCESS_REVERSE_DEPS = {
    "./arith-witness": ("./sublemma-t0",),
    "./farkas-cert": ("./sublemma-t0",),
}
DEFAULT_SHARD_COUNT = 4
MAX_SHARD_COUNT = 64
DEFAULT_PACKAGE_WEIGHT_S = 3
# Local race timings adjusted for CI Lean kernel invocation counts.
HEAVY_PACKAGE_WEIGHTS_S = {
    "./abundance-tree-cert": 122,  # 38 Lean kernel calls in CI
    "./prime-bound-cert": 51,
    "./bohr-layercake-cert": 27,
    "./arith-witness": 23,
    "./ldlt-sos-cert": 17,
    "./rect-cover-screen": 16,
    "./premise-search": 16,
    "./residue-cert": 16,
    "./internal/leancore": 15,
    "./circuit-synth": 14,
    "./orbit-cert": 14,
    "./circuit-resynth": 12,
    "./fourier-cert": 12,
    "./certkern": 10,
    "./interval-horner-cert": 10,
    "./gf2-rabin-cert": 10,
    "./farkas-cert": 10,
    "./pell-cert": 9,
    "./consolidate-scan": 9,
    "./ncsos-cert": 8,
    "./catalog-export": 8,
    "./alpha-dag": 6,
    "./sublemma-t0": 6,
    "./chebyshev-theta-cert": 5,
}
LEAN_MARKER = re.compile(
    rb"SUBLEMMA_REQUIRE_LEAN_CORE|SUBLEMMA_LEAN_BIN|"
    rb'\b(?:LookPath|Command)\s*\(\s*["`]lean["`]|'
    rb'\bCommandContext\s*\([^;]*?,\s*["`]lean["`]'
)


class ShardPlanError(ValueError):
    pass


def verify_shard_partition(all_pkgs, buckets, shard_count):
    if not 1 <= shard_count <= MAX_SHARD_COUNT or len(buckets) != shard_count:
        raise ShardPlanError("invalid shard count")
    flat = [pkg for bucket in buckets for pkg in bucket]
    if len(flat) != len(set(flat)) or set(flat) != set(all_pkgs):
        raise ShardPlanError("incomplete or overlapping shards")


def partition_packages_lpt(packages, shard_count):
    if not 1 <= shard_count <= MAX_SHARD_COUNT:
        raise ShardPlanError("invalid shard count")
    buckets = [[] for _ in range(shard_count)]
    loads = [0] * shard_count

    def weight(pkg):
        return HEAVY_PACKAGE_WEIGHTS_S.get(pkg, DEFAULT_PACKAGE_WEIGHT_S)

    ordered = sorted(packages, key=lambda p: (-weight(p), p))
    for pkg in ordered:
        i = min(range(shard_count), key=lambda k: (loads[k], len(buckets[k]), k))
        buckets[i].append(pkg)
        loads[i] += weight(pkg)
    verify_shard_partition(ordered, buckets, shard_count)
    return tuple(tuple(sorted(bucket)) for bucket in buckets)


def changed_paths():
    def git(*args):
        return subprocess.check_output(["git", *args], cwd=ROOT)

    for parent in ("HEAD^1", "HEAD^2"):
        git("rev-parse", "--verify", "--quiet", parent)
    raw = git("diff", "--name-status", "-z", "--no-renames", "HEAD^1", "HEAD")
    fields = raw.decode().split("\0")
    if len(fields) < 3 or len(fields) % 2 != 1 or fields.pop() != "":
        raise ValueError("invalid diff")
    paths = []
    for status, path in zip(fields[::2], fields[1::2]):
        if status not in {"A", "D", "M", "T"} or re.search(r"[\r\n\\\0]", path):
            raise ValueError("unsafe diff")
        if any(part in ("", ".", "..") for part in path.split("/")):
            raise ValueError("unsafe path")
        paths.append(path)
    return paths


def load_graph():
    env = dict(os.environ, GO111MODULE="on", GOWORK="off", GOENV="off", GOFLAGS="")
    data = subprocess.check_output(
        ["go", "list", "-C", "tools", "-json", "./..."], cwd=ROOT, env=env
    ).decode()
    decoder = json.JSONDecoder()
    graph = {}
    pos = 0
    while pos < len(data):
        if data[pos].isspace():
            pos += 1
            continue
        entry, pos = decoder.raw_decode(data, pos)
        if not isinstance(entry, dict) or entry.get("Incomplete") or entry.get("Error"):
            raise ValueError("invalid package")
        name = entry.get("ImportPath")
        if not isinstance(name, str) or not name.startswith(MODULE + "/"):
            raise ValueError("unexpected module")
        rel = name[len(MODULE) + 1 :]
        pkg = "./" + rel
        if (
            pkg in graph
            or entry.get("Dir") != str(TOOLS / rel)
            or not re.fullmatch(r"[a-zA-Z0-9_-]+(?:/[a-zA-Z0-9_-]+)*", rel)
        ):
            raise ValueError("invalid package directory")
        graph[pkg] = set()
        for key in ("Imports", "TestImports", "XTestImports"):
            imports = entry.get(key, [])
            if not isinstance(imports, list) or not all(
                isinstance(dep, str) and dep for dep in imports
            ):
                raise ValueError("invalid imports")
            for dep in imports:
                if dep.startswith(MODULE + "/"):
                    graph[pkg].add("." + dep[len(MODULE) :])
    if not graph or any(deps - graph.keys() for deps in graph.values()):
        raise ValueError("incomplete package graph")
    return graph


def closure(seeds, graph):
    seen = set(seeds)
    pending = list(seen)
    while pending:
        for dep in graph[pending.pop()] - seen:
            seen.add(dep)
            pending.append(dep)
    return seen


def packages_need_lean(tools_dir, packages, pkg_graph):
    if "./..." in packages or set(packages) - pkg_graph.keys():
        return True
    needed = closure(packages, pkg_graph)
    if CORE in needed:
        return True
    try:
        return any(
            LEAN_MARKER.search(file.read_bytes())
            for pkg in needed
            for file in (tools_dir / pkg).iterdir()
            if file.name.endswith(".go")
        )
    except OSError:
        return True


def scoped_packages(paths, graph):
    seeds = set()
    for path in paths:
        if path.startswith(("proofs/", "lemmas/")):
            seeds.add("./catalog-export")
            continue
        if path == "tools/index.json":
            seeds.add("./sublemma-t0")
            continue
        if path == "tools/README.md":
            continue  # Index parity is added after importer expansion.
        parts = path.split("/")[1:]
        parent = "./" + "/".join(parts[:-1])
        if path.endswith(".go") and "testdata" not in parts[:-1] and parent not in graph:
            raise ValueError("unlisted Go source")
        while "/" in parent[2:] and parent not in graph:
            parent = parent.rsplit("/", 1)[0]
        matches = {parent} if parent in graph else {p for p in graph if p.startswith(parent + "/")}
        if not matches:
            raise ValueError("unknown tool")
        seeds.update(matches)
    if INDEX not in graph or seeds - graph.keys():
        raise ValueError("missing required package")
    reverse = {pkg: set() for pkg in graph}
    for pkg, deps in graph.items():
        for dep in deps:
            reverse[dep].add(pkg)
    for upstream, callers in SUBPROCESS_REVERSE_DEPS.items():
        if upstream in reverse:
            for caller in callers:
                if caller not in graph:
                    raise ValueError("missing required subprocess dependent")
                reverse[upstream].add(caller)
    return tuple(sorted(closure(seeds, reverse) | {INDEX}))


@dataclass(frozen=True)
class Plan:
    mode: str
    reason: str
    packages: tuple[str, ...] = ()

    @property
    def shard_count(self):
        return {"skip": 0, "scoped": 1, "full": DEFAULT_SHARD_COUNT}[self.mode]

    def outputs(self):
        return {
            "run_go": self.mode != "skip",
            "mode": self.mode,
            "shard_count": self.shard_count,
            "shards": list(range(self.shard_count)),
            "reason": self.reason,
        }


def classify(event):
    if event != "pull_request":
        return "non_pr", []
    try:
        paths = changed_paths()
    except (OSError, subprocess.CalledProcessError, ValueError):
        return "invalid_diff", []
    relevant = []
    for path in paths:
        if (
            path.startswith((".github/", "tools/internal/", "tools/testdata/"))
            or path
            in {"lemmas/lean-toolchain", "lean-toolchain", ".github", "tools", "proofs", "lemmas"}
            or (
                path.startswith("tools/")
                and path.count("/") == 1
                and path not in {"tools/index.json", "tools/README.md"}
            )
        ):
            return "shared_path", []
        if path.startswith(("tools/", "proofs/", "lemmas/")):
            relevant.append(path)
    return ("tool_changes" if relevant else "non_go_only"), relevant


def plan(event):
    reason, paths = classify(event)
    if reason == "non_go_only":
        return Plan("skip", reason), {}
    try:
        graph = load_graph()
    except (OSError, subprocess.CalledProcessError, ValueError, RecursionError):
        return Plan("full", "go_list_failed", ("./...",)), {}
    if paths:
        try:
            return Plan("scoped", reason, scoped_packages(paths, graph)), graph
        except ValueError:
            reason = "unknown_package"
    return Plan("full", reason, tuple(sorted(graph))), graph


def shard_outputs(scope, graph, index, count):
    if not 1 <= count <= MAX_SHARD_COUNT or not 0 <= index < count:
        raise ShardPlanError("invalid shard coordinates")
    if scope.mode == "full":
        packages = partition_packages_lpt(scope.packages, count)[index]
    elif scope.mode == "scoped" and count == 1:
        packages = scope.packages
    else:
        raise ShardPlanError("scope changed since planning")
    return {
        "mode": scope.mode,
        "packages": packages,
        "need_lean": packages_need_lean(TOOLS, packages, graph),
        "reason": scope.reason,
    }


def emit(outputs):
    lines = []
    for key, value in outputs.items():
        if not isinstance(value, str):
            value = json.dumps(value)
        line = f"{key}={value}"
        if "\r" in line or "\n" in line:
            raise ValueError("multiline output")
        lines.append(line)
    print(*lines, sep="\n")
    if os.environ.get("GITHUB_OUTPUT"):
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as output:
            print(*lines, sep="\n", file=output)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--event-name", default=os.getenv("EVENT_NAME", ""))
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--plan", action="store_true")
    group.add_argument("--shard-index", type=int)
    parser.add_argument("--shard-count", type=int)
    args = parser.parse_args()
    if args.plan != (args.shard_count is None):
        parser.error("supply --shard-count only with --shard-index")
    # All runners must agree before any shard can safely be empty.
    expected = os.getenv("PLAN_REASON") if not args.plan else None
    if expected == "go_list_failed":
        scope, graph = Plan("full", expected, ("./...",)), {}
    else:
        scope, graph = plan(args.event_name)
        if expected is not None and scope.reason != expected:
            raise ShardPlanError("scope changed since planning")
    if args.plan:
        emit(scope.outputs())
    else:
        emit(shard_outputs(scope, graph, args.shard_index, args.shard_count))


if __name__ == "__main__":
    main()
