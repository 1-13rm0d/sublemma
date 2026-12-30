#!/usr/bin/env python3
"""Clean re-score evaluator for lora-v2-3b vs. lora-v2-1.5b across:
- Slice A: n=60 stratified unseen proof-body repair from build/sft-v2-proof-body/test.jsonl
- Slice B: n=100 stratified clean sealed cold-start from build/proof-bench-v2/manifest.json (incl. all 24 canary)

Uses p1-lean-ladder (#2279 exact prompt parity, #2280 -premise-url), premise-search --serve,
rebuilt sublemma-t0 (#121), hardened lean-worker /certify, and proof-bench score (4ffdf68).
Never ingests any holdout/test traces into mathstore.db.
"""
import argparse
import concurrent.futures
import hashlib
import json
import math
import os
import re
import subprocess
import time
from collections import Counter, defaultdict


def select_slice_a(test_jsonl_path: str, n: int = 60) -> list[dict]:
    """Deterministically select n=60 stratified repair pairs from test.jsonl covering v4.33.1 & v4.35.0-rc2."""
    with open(test_jsonl_path, encoding="utf-8") as f:
        rows = [json.loads(line) for line in f if line.strip()]
    # Group by (origin_prefix, problem_id) and pick round-robin across origin prefixes
    by_origin = defaultdict(list)
    for idx, r in enumerate(rows):
        pid = r["problem_id"]
        origin = pid.split(":", 1)[0]
        # Assign canonical toolchain: prove2me/math2769/sublemma -> v4.35.0-rc2; others -> v4.33.1
        # (matches sft-v2-proof-body dataset_card.md provenance, covering both toolchains cleanly)
        tc = "leanprover/lean4:v4.35.0-rc2" if origin in ("prove2me", "math2769", "sublemma") else "leanprover/lean4:v4.33.1"
        by_origin[origin].append({
            "task_id": f"{pid}#{r['id'][:12]}",
            "problem_id": pid,
            "origin": origin,
            "toolchain": tc,
            "code": r["header_prefix"] + r["failed_proof_body"] + r.get("suffix", ""),
            "header_prefix": r["header_prefix"],
        })

    # Round-robin across origins, spreading across distinct problem_ids within each origin
    for origin in by_origin:
        # Interleave distinct problem_ids so we maximize problem diversity
        by_pid = defaultdict(list)
        for item in by_origin[origin]:
            by_pid[item["problem_id"]].append(item)
        pids = sorted(by_pid.keys())
        interleaved = []
        i = 0
        while any(by_pid[p] for p in pids):
            p = pids[i % len(pids)]
            if by_pid[p]:
                interleaved.append(by_pid[p].pop(0))
            i += 1
        by_origin[origin] = interleaved

    origins = sorted(by_origin.keys())
    selected = []
    i = 0
    while len(selected) < n and any(by_origin[o] for o in origins):
        o = origins[i % len(origins)]
        if by_origin[o]:
            selected.append(by_origin[o].pop(0))
        i += 1
    return selected


def select_slice_b(manifest: dict, total_n: int = 100) -> tuple[list[dict], set[str]]:
    """Deterministically select n=100 tasks from proof-bench-v2 manifest including all 24 canary tasks."""
    tasks = manifest["tasks"]
    canary_ids = set(manifest.get("canary", []))
    selected = [t for t in tasks if t["task_id"] in canary_ids]
    seen = {t["task_id"] for t in selected}
    if len(selected) >= total_n:
        return selected[:total_n], canary_ids

    buckets = defaultdict(list)
    for t in tasks:
        if t["task_id"] not in seen:
            buckets[(t.get("toolchain", ""), t.get("stratum", ""))].append(t)
    keys = sorted(buckets.keys())
    idx = 0
    while len(selected) < total_n and any(buckets[k] for k in keys):
        k = keys[idx % len(keys)]
        if buckets[k]:
            selected.append(buckets[k].pop(0))
        idx += 1
    return selected, canary_ids


_LEAN_TOKEN = re.compile(
    r"""--[^\n]*|/-|:=|"(?:\\.|[^"\\])*"|«[^»]*»|'(?:\\.|[^'\\])'|[\w'.!?]+|\S"""
)
_COMMENT_EDGE = re.compile(r"/-|-/")


def build_stub_source(task: dict) -> str:
    """Complete a Lean header, considering only outer proof tokens."""
    stmt = task["statement"].strip()
    tokens = []
    depth = pos = 0
    separator = " "
    while match := _LEAN_TOKEN.search(stmt, pos):
        token = match[0]
        pos = match.end()
        if token.startswith("--"):
            if pos == len(stmt):
                separator = "\n  "
            continue
        if token == "/-":
            comments = 1
            while comments:
                edge = _COMMENT_EDGE.search(stmt, pos)
                if not edge:
                    raise ValueError("unterminated Lean block comment")
                comments += 1 if edge[0] == "/-" else -1
                pos = edge.end()
            continue
        if depth == 0:
            if token in ("theorem", "lemma", "example"):
                tokens.clear()  # Ignore assignments in the preamble.
            tokens.append(token)
        if token in ("(", "[", "{", "⦃", "⟨"):
            depth += 1
        elif token in (")", "]", "}", "⦄", "⟩"):
            depth = max(0, depth - 1)

    # A trailing line comment forces the assignment onto a continuation line.
    tactic = "\n    sorry\n" if separator.startswith("\n") else "\n  sorry\n"
    if ":=" in tokens:
        body = tokens[tokens.index(":=") + 1:]
        if not body:
            return stmt + separator + "by" + tactic
        if body == ["by"]:
            return stmt + "\n  sorry\n"
        return stmt + "\n"
    if "sorry" in tokens:
        return stmt + "\n"
    return stmt + separator + ":= by" + tactic


_NUMBER = r"(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)"
_PART = re.compile(rf"({_NUMBER})(ms|s|m|h)")
_SECONDS = {"ms": .001, "s": 1, "m": 60, "h": 3600}


def parse_duration_seconds(value) -> float:
    """Parse positive seconds or a sequence of Go duration components."""
    if isinstance(value, (int, float)) and not isinstance(value, bool):
        try:
            seconds = float(value)
        except OverflowError as exc:
            raise ValueError("duration overflow") from exc
    elif isinstance(value, str):
        if re.fullmatch(_NUMBER, value):
            return parse_duration_seconds(float(value))
        seconds = 0.0
        pos = 0
        while pos < len(value):
            part = _PART.match(value, pos)
            if not part:
                raise ValueError(f"invalid duration: {value!r}")
            seconds += float(part[1]) * _SECONDS[part[2]]
            pos = part.end()
    else:
        raise ValueError(f"invalid duration: {value!r}")
    if not math.isfinite(seconds) or seconds <= 0:
        raise ValueError("duration must be finite and positive")
    return seconds


def derive_task_timeout_seconds(args: argparse.Namespace) -> float:
    override = getattr(args, "task_timeout", None)
    if override is not None:
        timeout = parse_duration_seconds(override)
    else:
        t0 = parse_duration_seconds(args.t0_budget)
        per_sample = parse_duration_seconds(args.tier1_timeout)
        grace = max(60.0, parse_duration_seconds(args.lean_timeout))
        try:
            timeout = t0 + max(0, args.tier1_max_samples) * per_sample + grace
        except OverflowError as exc:
            raise ValueError("task timeout overflow") from exc
    # subprocess uses poll() with a signed millisecond timeout on Linux.
    if not math.isfinite(timeout) or timeout > 2_147_483:
        raise ValueError("task timeout exceeds the subprocess limit")
    return timeout


def _output_text(output: bytes | str | None) -> str:
    return output.decode(errors="replace") if isinstance(output, bytes) else output or ""


def run_one_task(item: dict, args: argparse.Namespace, work_dir: str, is_slice_a: bool) -> dict:
    tid = item["task_id"]
    tc = item.get("toolchain", "leanprover/lean4:v4.35.0-rc2")
    safe_id = hashlib.sha256(tid.encode()).hexdigest()[:16]
    in_path = os.path.join(work_dir, f"{safe_id}.lean")
    bc_path = os.path.join(work_dir, f"{safe_id}.breadcrumbs.jsonl")

    src = item["code"] if is_slice_a else build_stub_source(item)
    with open(in_path, "w", encoding="utf-8") as f:
        f.write(src)

    premise_url = args.premise_url_433 if "v4.33.1" in tc else args.premise_url_435

    cmd = [
        args.ladder_bin,
        "-in", in_path,
        "-lean-url", args.lean_url,
        "-lean-cpu-watts", str(args.cpu_watts),
        "-lean-timeout", args.lean_timeout,
        "-toolchain", tc,
        "-t0-bin", args.t0_bin,
        "-t0-index", args.t0_index,
        "-t0-budget", str(args.t0_budget),
        "-premise-url", premise_url,
        "-tier1-only",
        "-tier1-url", args.tier1_url,
        "-tier1-model", args.model_name,
        "-tier1-proof-body-only",
        "-tier1-temp-schedule", str(args.tier1_temp_schedule),
        "-tier1-error-retry",
        "-tier1-max-consecutive-dups", "2",
        "-tier1-max-samples", str(args.tier1_max_samples),
        "-tier1-max-tokens", str(args.tier1_max_tokens),
        "-tier1-gpu-watts", str(args.gpu_watts),
        "-tier1-timeout", str(args.tier1_timeout),
        "-unit-id", tid,
        "-breadcrumbs", bc_path,
        "-json",
    ]
    if item.get("decl"):
        cmd.extend(["-decl", item["decl"]])

    timeout = derive_task_timeout_seconds(args)
    t0 = time.monotonic()
    try:
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout)
        stdout, stderr, rc = proc.stdout, proc.stderr, proc.returncode
    except subprocess.TimeoutExpired as exc:
        stdout, stderr, rc = _output_text(exc.stdout), _output_text(exc.stderr), None
    wall_ms = int((time.monotonic() - t0) * 1000)

    ladder_json = None
    if stdout.strip():
        try:
            result = json.loads(stdout.strip().splitlines()[-1])
            if isinstance(result, dict):
                ladder_json = result
        except json.JSONDecodeError:
            pass

    bc_rows = []
    if os.path.exists(bc_path):
        with open(bc_path, "rb") as f:
            for line in f:
                line = line.strip()
                if line:
                    try:
                        row = json.loads(line)
                        if isinstance(row, dict):
                            bc_rows.append(row)
                    except (UnicodeDecodeError, json.JSONDecodeError):
                        pass

    return {
        "item": item,
        "rc": rc,
        "timed_out": rc is None,
        "timeout_sec": timeout,
        "wall_ms": wall_ms,
        "ladder": ladder_json,
        "breadcrumbs": bc_rows,
        "stderr": stderr[-400:],
    }


def extract_attempts(res: dict, args: argparse.Namespace) -> tuple[list[dict], dict]:
    item = res["item"]
    tid = item["task_id"]
    tc = item.get("toolchain", "leanprover/lean4:v4.35.0-rc2")
    ladder = res["ladder"] or {}
    bcs = res["breadcrumbs"]

    def constants_ok(row):
        flags = [source["forbidden_constants_ok"] for source in (row, ladder)
                 if "forbidden_constants_ok" in source]
        return all(flag is True for flag in flags) if flags else not item.get("forbidden_constants")

    def solved_turn(row):
        return row.get("solved") is True and row.get("error_class", "") == ""

    t0_row = {}
    t0_ms = None
    t0_solved = False
    tier1_turns = []
    for row in bcs:
        if row.get("record_type") != "turn":
            continue
        if row.get("tier") == "t0":
            t0_ms = row.get("elapsed_ms", 0)
            t0_row = row
            if solved_turn(row) and constants_ok(row):
                t0_solved = True
                break
        elif row.get("tier") == "tier1":
            tier1_turns.append(row)

    attempts = []
    stmt_mismatch = 0
    missing_olean = 0
    pb_reasons = Counter()
    err_classes = Counter()

    if t0_solved:
        axioms = ladder.get("axioms") or []
        attempts.append({
            "task_id": tid,
            "toolchain": tc,
            "tier": "t0",
            "shot_idx": 1,
            "apply_ok": True,
            "check_ok": True,
            "certify_ok": True,
            "axioms": axioms,
            "forbidden_constants_ok": constants_ok(t0_row),
            "wall_ms": int(t0_ms or res["wall_ms"]),
            "prompt_tokens": 0,
            "completion_tokens": 0,
            "gpu_energy_wh": 0.0,
            "cpu_energy_wh": (float(t0_ms or res["wall_ms"]) / 3_600_000.0) * args.cpu_watts,
            "api_cost_usd": 0.0,
            "model": "sublemma-t0",
        })
    elif tier1_turns:
        for i, row in enumerate(tier1_turns, start=1):
            shot = int(row.get("turn") or i)
            clean = constants_ok(row)
            err_cls = str(row.get("error_class") or "")
            norm_err = str(row.get("normalized_error") or "")
            if err_cls:
                err_classes[err_cls] += 1
            if "statement_mismatch" in err_cls or "statement_mismatch" in norm_err:
                stmt_mismatch += 1
            if err_cls == "infra_env_missing_olean" or ("does not exist" in norm_err and ".olean" in norm_err):
                missing_olean += 1
                if not err_cls or err_cls == "lean_error":
                    err_cls = "infra_env_missing_olean"
            for m in re.findall(r"proof_body:[a-z0-9_]+", err_cls + " " + norm_err):
                pb_reasons[m] += 1

            solved = solved_turn(row) and clean and not err_cls
            apply_failed = (
                err_cls in {
                    "apply_failed", "empty_completion", "patch_apply_failed",
                    "tier1_patch_failed", "proof_body_extract_failed",
                    "http_error", "timeout",
                }
                or err_cls.startswith("proof_body:")
            )
            apply_ok = solved or (not apply_failed)
            check_ok = solved
            cert_ok = solved
            axioms = (ladder.get("axioms") or []) if solved else []
            elapsed = int(row.get("elapsed_ms") or 0)
            gpu_wh = (elapsed / 3_600_000.0) * args.gpu_watts
            cpu_wh = (elapsed / 3_600_000.0) * args.cpu_watts * 0.25
            rec = {
                "task_id": tid,
                "toolchain": tc,
                "tier": "tier1",
                "shot_idx": shot,
                "apply_ok": apply_ok,
                "check_ok": check_ok,
                "certify_ok": cert_ok,
                "axioms": axioms,
                "forbidden_constants_ok": clean,
                "wall_ms": elapsed,
                "prompt_tokens": int(row.get("input_tokens") or 0),
                "completion_tokens": int(row.get("output_tokens") or 0),
                "gpu_energy_wh": gpu_wh,
                "cpu_energy_wh": cpu_wh,
                "api_cost_usd": 0.0,
                "model": args.model_name,
            }
            if err_cls:
                rec["error_class"] = err_cls
            cand_hash = row.get("candidate_sha256")
            if isinstance(cand_hash, str) and len(cand_hash) == 64:
                rec["candidate_sha256"] = cand_hash
            attempts.append(rec)
    timed_out = res.get("timed_out") is True
    if not attempts or (timed_out and not any(a["certify_ok"] for a in attempts)):
        error = "timeout" if timed_out else "harness_error"
        err_classes[error] += 1
        recorded_ms = sum(a["wall_ms"] for a in attempts)
        attempts.append({
            "task_id": tid,
            "toolchain": tc,
            "tier": "tier1",
            "shot_idx": max((a["shot_idx"] for a in attempts), default=0) + 1,
            "apply_ok": False,
            "check_ok": False,
            "certify_ok": False,
            "axioms": [],
            "forbidden_constants_ok": constants_ok({} if attempts else t0_row),
            "wall_ms": max(0, res["wall_ms"] - recorded_ms),
            "prompt_tokens": 0,
            "completion_tokens": 0,
            "gpu_energy_wh": 0.0,
            "cpu_energy_wh": 0.0,
            "api_cost_usd": 0.0,
            "model": args.model_name,
            "error_class": error,
        })

    meta = {
        "task_id": tid,
        "toolchain": tc,
        "t0_ms": t0_ms,
        "t0_solved": t0_solved,
        "stmt_mismatch": stmt_mismatch,
        "missing_olean": missing_olean,
        "pb_reasons": pb_reasons,
        "err_classes": err_classes,
        "solved": any(a["certify_ok"] for a in attempts),
    }
    return attempts, meta


def compute_slice_metrics(tasks: list[dict], attempts: list[dict], proof_bench_bin: str,
                          manifest_path: str | None, out_dir: str, tag: str) -> dict:
    sub_ids = {t["task_id"] for t in tasks}
    sub_attempts = [a for a in attempts if a["task_id"] in sub_ids]
    a_path = os.path.join(out_dir, f"attempts_{tag}.jsonl")
    with open(a_path, "w", encoding="utf-8") as f:
        for a in sub_attempts:
            f.write(json.dumps(a) + "\n")

    pb_raw = None
    if manifest_path:
        proc = subprocess.run(
            [proof_bench_bin, "score", "-manifest", manifest_path, "-attempts", a_path, "-json"],
            capture_output=True, text=True, check=True,
        )
        pb_raw = json.loads(proc.stdout)

    n = max(len(tasks), 1)
    by_task = defaultdict(list)
    for a in sub_attempts:
        by_task[a["task_id"]].append(a)
    certified = sum(1 for tid in sub_ids if any(a["certify_ok"] for a in by_task[tid]))
    apply1 = sum(1 for tid in sub_ids if any(a["shot_idx"] == 1 and a["apply_ok"] for a in by_task[tid])) / n
    pass1 = sum(1 for tid in sub_ids if any(a["shot_idx"] == 1 and a["certify_ok"] for a in by_task[tid])) / n
    pass4 = sum(1 for tid in sub_ids if any(a["shot_idx"] <= 4 and a["certify_ok"] for a in by_task[tid])) / n
    dups = sum(1 for a in sub_attempts if a.get("error_class") == "tier1_duplicate_candidate")
    dup_rate = dups / max(len(sub_attempts), 1)
    total_wh = sum(a["gpu_energy_wh"] + a["cpu_energy_wh"] for a in sub_attempts)
    wh_per_proof = (total_wh / certified) if certified > 0 else None
    proofs_per_wh = (certified / total_wh) if (certified > 0 and total_wh > 0) else 0.0
    total_tokens = sum(a["prompt_tokens"] + a["completion_tokens"] for a in sub_attempts)

    out = {
        "tasks": len(tasks),
        "certified": certified,
        "attempts": len(sub_attempts),
        "apply@1": round(apply1, 4),
        "pass@1": round(pass1, 4),
        "pass@4": round(pass4, 4),
        "dup_rate": round(dup_rate, 4),
        "total_tokens": total_tokens,
        "tokens_per_proof": round(total_tokens / certified, 1) if certified > 0 else None,
        "total_energy_wh": round(total_wh, 4),
        "wh_per_proof": round(wh_per_proof, 4) if wh_per_proof is not None else None,
        "certified_proofs_per_wh": round(proofs_per_wh, 6),
        "non_standard_axiom_leaks": pb_raw["non_standard_axiom_leaks"] if pb_raw else 0,
        "forbidden_constant_leaks": pb_raw["forbidden_constant_leaks"] if pb_raw else 0,
        "infra_env_missing_olean": pb_raw.get("infra_env_missing_olean", 0) if pb_raw else sum(
            1 for a in sub_attempts if a.get("error_class") == "infra_env_missing_olean"
        ),
    }
    if pb_raw is not None:
        out["proof_bench_score_raw"] = pb_raw
    return out


def seal_slice_a_manifest(tasks: list[dict], proof_bench_bin: str, out_dir: str) -> str:
    """Create a valid sealed manifest for Slice A so proof-bench score validates every attempt."""
    cand_path = os.path.join(out_dir, "slice_a_candidates.jsonl")
    excl_path = os.path.join(out_dir, "slice_a_dummy_excl.jsonl")
    man_path = os.path.join(out_dir, "slice_a_manifest.json")
    blk_path = os.path.join(out_dir, "slice_a_blocklist.json")
    with open(cand_path, "w", encoding="utf-8") as f:
        for i, t in enumerate(tasks):
            rec = {
                "task_id": t["task_id"],
                "statement": f"theorem slice_a_task_{i} : True := by",
                "family": f"slice_a_fam_{i}",
                "module_prefix": f"SliceA.Mod{i}",
                "stratum": t["origin"],
                "toolchain": t["toolchain"],
            }
            f.write(json.dumps(rec) + "\n")
    with open(excl_path, "w", encoding="utf-8") as f:
        f.write(json.dumps({
            "task_id": "__dummy_excl__",
            "statement": "theorem __dummy_excl__ : False := by",
            "family": "__dummy_fam__",
            "module_prefix": "__Dummy__",
        }) + "\n")
    subprocess.run([
        proof_bench_bin, "seal", "-allow-small",
        "-size", str(len(tasks)),
        "-canary-size", "1",
        "-candidates", cand_path,
        "-exclude-jsonl", excl_path,
        "-out-manifest", man_path,
        "-out-blocklist", blk_path,
    ], check=True, capture_output=True)
    return man_path


def run_slice(label: str, items: list[dict], args: argparse.Namespace, out_dir: str,
              is_slice_a: bool, manifest_path: str | None, canary_ids: set[str] | None = None) -> dict:
    os.makedirs(out_dir, exist_ok=True)
    work_dir = os.path.join(out_dir, "work")
    os.makedirs(work_dir, exist_ok=False)
    print(f"[{args.model_name} | {label}] Starting n={len(items)} "
          f"toolchains={Counter(x['toolchain'] for x in items)}", flush=True)

    all_attempts = []
    all_meta = []
    t0 = time.monotonic()

    with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as ex:
        futs = {ex.submit(run_one_task, item, args, work_dir, is_slice_a): item for item in items}
        done = 0
        for fut in concurrent.futures.as_completed(futs):
            res = fut.result()
            atts, meta = extract_attempts(res, args)
            all_attempts.extend(atts)
            all_meta.append(meta)
            done += 1
            if done % 10 == 0 or done == len(items):
                solved_n = sum(1 for m in all_meta if m["solved"])
                print(f"[{args.model_name} | {label}] {done}/{len(items)} solved={solved_n} "
                      f"elapsed={time.monotonic()-t0:.1f}s", flush=True)

    wall_sec = round(time.monotonic() - t0, 2)
    with open(os.path.join(out_dir, "attempts.jsonl"), "w", encoding="utf-8") as f:
        for a in all_attempts:
            f.write(json.dumps(a) + "\n")

    if is_slice_a:
        manifest_path = seal_slice_a_manifest(items, args.proof_bench_bin, out_dir)

    pb_reasons = Counter()
    err_classes = Counter()
    t0_ms = []
    for m in all_meta:
        pb_reasons.update(m["pb_reasons"])
        err_classes.update(m["err_classes"])
        if m["t0_ms"] is not None:
            t0_ms.append(m["t0_ms"])
    t0_ms.sort()

    v433_items = [x for x in items if "v4.33.1" in x["toolchain"]]
    v435_items = [x for x in items if "v4.35.0-rc2" in x["toolchain"]]

    summary = {
        "model": args.model_name,
        "slice": label,
        "wall_sec": wall_sec,
        "all": compute_slice_metrics(items, all_attempts, args.proof_bench_bin, manifest_path, out_dir, "all"),
        "v433": compute_slice_metrics(v433_items, all_attempts, args.proof_bench_bin, manifest_path, out_dir, "v433"),
        "v435": compute_slice_metrics(v435_items, all_attempts, args.proof_bench_bin, manifest_path, out_dir, "v435"),
        "statement_mismatch": sum(m["stmt_mismatch"] for m in all_meta),
        "missing_olean": sum(m["missing_olean"] for m in all_meta),
        "proof_body_reasons": dict(pb_reasons.most_common()),
        "error_classes": dict(err_classes.most_common(15)),
        "solved_ids": [m["task_id"] for m in all_meta if m["solved"]],
        "t0_wall_ms_median": t0_ms[len(t0_ms) // 2] if t0_ms else None,
    }
    if canary_ids:
        canary_items = [x for x in items if x["task_id"] in canary_ids]
        summary["canary_24"] = compute_slice_metrics(
            canary_items, all_attempts, args.proof_bench_bin, manifest_path, out_dir, "canary24"
        )
    with open(os.path.join(out_dir, "summary.json"), "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)
    print(f"[{args.model_name} | {label}] DONE in {wall_sec}s: "
          f"cert={summary['all']['certified']}/{summary['all']['tasks']} "
          f"apply@1={summary['all']['apply@1']} pass@1={summary['all']['pass@1']} "
          f"pass@4={summary['all']['pass@4']} wh/proof={summary['all']['wh_per_proof']}", flush=True)
    return summary


def _ladder_duration(value: str) -> str:
    parse_duration_seconds(value)
    return value + "s" if re.fullmatch(_NUMBER, value) else value


def build_parser():
    ap = argparse.ArgumentParser()
    ap.add_argument("--model-name", required=True)
    ap.add_argument("--out-dir", required=True)
    ap.add_argument("--test-jsonl", default="build/sft-v2-proof-body/test.jsonl")
    ap.add_argument("--manifest-v2", default="build/proof-bench-v2/manifest.json")
    ap.add_argument("--tier1-url", default="http://127.0.0.1:8081/v1/chat/completions")
    ap.add_argument("--lean-url", default="http://127.0.0.1:8787")
    ap.add_argument("--premise-url-435", default="http://127.0.0.1:8788")
    ap.add_argument("--premise-url-433", default="http://127.0.0.1:8789")
    ap.add_argument("--ladder-bin", default=os.getenv("LADDER_BIN", "p1-lean-ladder"))
    ap.add_argument("--t0-bin", default=os.getenv("T0_BIN", "sublemma-t0"))
    ap.add_argument("--t0-index", default="tools/index.json")
    ap.add_argument("--proof-bench-bin", default=os.getenv("PROOF_BENCH_BIN", "proof-bench"))
    ap.add_argument("--slice-a-n", type=int, default=60)
    ap.add_argument("--slice-b-n", type=int, default=100)
    ap.add_argument("--skip-slice-a", action="store_true")
    ap.add_argument("--skip-slice-b", action="store_true")
    ap.add_argument("--workers", type=int, default=8, help="Concurrent ladder tasks (default 8 for vLLM)")
    ap.add_argument("--gpu-watts", type=float, default=72.0)
    ap.add_argument("--cpu-watts", type=float, default=35.0)
    ap.add_argument("--lean-timeout", type=_ladder_duration, default="45s")
    ap.add_argument("--tier1-max-tokens", type=int, default=512)
    ap.add_argument("--tier1-max-samples", type=int, default=4)
    ap.add_argument("--tier1-temp-schedule", default="0.0,0.6,0.85,1.0")
    ap.add_argument("--tier1-timeout", type=_ladder_duration, default="180s")
    ap.add_argument("--t0-budget", type=_ladder_duration, default="30s")
    ap.add_argument("--task-timeout", help="Override per-task wall timeout (seconds or duration, e.g. 15m)")
    return ap


def main():
    ap = build_parser()
    args = ap.parse_args()
    if args.skip_slice_a and args.skip_slice_b:
        ap.error("cannot skip both slices with --skip-slice-a and --skip-slice-b")
    try:
        derive_task_timeout_seconds(args)
    except ValueError as exc:
        ap.error(str(exc))

    if not args.skip_slice_b:
        with open(args.manifest_v2, encoding="utf-8") as f:
            m2 = json.load(f)
        slice_b_items, canary_ids = select_slice_b(m2, args.slice_b_n)

    if args.skip_slice_a:
        res_a = None
    else:
        slice_a_items = select_slice_a(args.test_jsonl, args.slice_a_n)
        res_a = run_slice("slice_a_repair_60", slice_a_items, args, os.path.join(args.out_dir, "slice_a"), True, None)
    res_b = None
    if not args.skip_slice_b:
        res_b = run_slice("slice_b_bench_v2_100", slice_b_items, args,
                          os.path.join(args.out_dir, "slice_b"), False, args.manifest_v2, canary_ids)

    combined = {"model": args.model_name, "slice_a": res_a, "slice_b": res_b}
    with open(os.path.join(args.out_dir, "combined_summary.json"), "w", encoding="utf-8") as f:
        json.dump(combined, f, indent=2)
    print("=== COMBINED SUMMARY ===", flush=True)
    print(json.dumps({
        "model": args.model_name,
        "slice_a_all": res_a["all"] if res_a else None,
        "slice_b_all": res_b["all"] if res_b is not None else None,
        "slice_b_canary": res_b.get("canary_24") if res_b is not None else None,
    }, indent=2), flush=True)


if __name__ == "__main__":
    main()
