import importlib.util
import io
import json
import os
import subprocess
import unittest
from pathlib import Path
from unittest.mock import mock_open, patch

spec = importlib.util.spec_from_file_location("scope", Path(__file__).with_name("go-ci-scope.py"))
ci = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ci)


class ScopeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.graph = ci.load_graph()

    def pr(self, *paths, graph=None):
        with (
            patch.object(ci, "changed_paths", return_value=paths),
            patch.object(ci, "load_graph", return_value=self.graph if graph is None else graph),
        ):
            return ci.plan("pull_request")

    def assert_full(self, scope):
        self.assertEqual(scope.mode, "full")
        self.assertTrue(scope.outputs()["run_go"])
        self.assertEqual(scope.shard_count, 4)
        self.assertEqual(scope.outputs()["shards"], [0, 1, 2, 3])

    def test_scoped(self):
        cases = [
            (["tools/alpha-dag/dag.go", "tools/README.md"], ["alpha-dag"], False),
            (
                ["tools/alpha-dag/dag.go", "tools/index.json", "tools/README.md"],
                ["alpha-dag", "sublemma-t0"],
                True,
            ),
            (["tools/index.json"], ["sublemma-t0"], True),
            (["tools/farkas-cert/main.go"], ["farkas-cert", "sublemma-t0"], True),
            (["tools/tactic-mine/mine_test.go"], ["tactic-mine"], True),
            (["tools/arith-witness/main.go"], ["arith-witness", "sublemma-t0"], True),
            (
                ["tools/alpha-dag/a.go", "tools/proof-bench/b.go"],
                ["alpha-dag", "proof-bench"],
                False,
            ),
            (["proofs/arxiv-123.lean"], ["catalog-export"], False),
            (["lemmas/Sublemma/X.lean"], ["catalog-export"], False),
            (["tools/alpha-dag/testdata/nested/f.go"], ["alpha-dag"], False),
            (["tools/README.md"], [], False),
        ]
        for paths, names, lean in cases:
            with self.subTest(paths=paths):
                scope, graph = self.pr(*paths)
                self.assertEqual(scope.mode, "scoped")
                self.assertEqual(scope.shard_count, 1)
                self.assertEqual(scope.outputs()["shards"], [0])
                self.assertTrue(scope.outputs()["run_go"])
                shard = ci.shard_outputs(scope, graph, 0, 1)
                self.assertEqual(
                    shard["packages"], tuple(sorted([ci.INDEX] + ["./" + n for n in names]))
                )
                self.assertIs(shard["need_lean"], lean)

    def test_docs_only(self):
        with (
            patch.object(ci, "load_graph", side_effect=AssertionError),
            patch.object(
                ci,
                "changed_paths",
                return_value=["docs/ROADMAP.md", "README.md", "CONTRIBUTING.md"],
            ),
        ):
            scope, graph = ci.plan("pull_request")
        self.assertEqual(
            scope.outputs(),
            {
                "run_go": False,
                "mode": "skip",
                "reason": "non_go_only",
                "shard_count": 0,
                "shards": [],
            },
        )
        self.assertEqual(scope.packages, ())
        self.assertFalse(ci.packages_need_lean(ci.TOOLS, scope.packages, graph))

    def test_full_paths(self):
        for path in (
            "tools/internal/toolindex/x.go",
            "tools/testdata/x",
            "tools/go.mod",
            "tools/go.sum",
            "tools/other",
            "lean-toolchain",
            "lemmas/lean-toolchain",
            "lemmas",
            ".github/workflows/ci.yml",
            "tools/deleted/x.go",
            "tools/alpha-dag/deleted/x.go",
            "tools/unknown/file",
        ):
            with self.subTest(path=path):
                self.assert_full(self.pr("README.md", "tools/alpha-dag/a.go", path)[0])
        self.assert_full(self.pr("proofs/a", graph={ci.INDEX: set()})[0])
        self.assert_full(self.pr("tools/index.json", graph={})[0])
        self.assert_full(self.pr("tools/index.json", graph={ci.INDEX: set()})[0])
        self.assert_full(
            self.pr("tools/arith-witness/a.go", graph={ci.INDEX: set(), "./arith-witness": set()})[
                0
            ]
        )

    def test_non_pr(self):
        with patch.object(ci, "load_graph", return_value=self.graph):
            for event in ("push", "workflow_dispatch", "", "pull_request_target"):
                self.assert_full(ci.plan(event)[0])

    def test_git(self):
        output = b"A\0README.md\0D\0tools/foo/a.go\0"
        with patch("subprocess.check_output", side_effect=[b"base", b"head", output]) as run:
            self.assertEqual(ci.changed_paths(), ["README.md", "tools/foo/a.go"])
        self.assertEqual(
            [c.args[0] for c in run.call_args_list],
            [
                ["git", "rev-parse", "--verify", "--quiet", "HEAD^1"],
                ["git", "rev-parse", "--verify", "--quiet", "HEAD^2"],
                ["git", "diff", "--name-status", "-z", "--no-renames", "HEAD^1", "HEAD"],
            ],
        )

    def test_bad_git_fails_closed(self):
        error = subprocess.CalledProcessError(1, "git")
        cases = [[error], [b"x", error], [b"x", b"x", error]]
        for data in (b"", b"M\0", b"M\0README", b"R100\0a\0b\0", b"?\0a\0", b"A\0x\0extra\0"):
            cases.append([b"x", b"x", data])
        for path in (b"", b"/root", b"a/../b", b"a\0b", b"a\rb", b"a\nb", b"a\\b", b"\xff"):
            cases.append([b"x", b"x", b"M\0" + path + b"\0"])
        for case in cases:
            with (
                self.subTest(case=case),
                patch("subprocess.check_output", side_effect=case),
                patch.object(ci, "load_graph", return_value=self.graph),
            ):
                scope, _ = ci.plan("pull_request")
                self.assert_full(scope)
                self.assertEqual(scope.reason, "invalid_diff")

    def test_nested_packages(self):
        graph = {p: set() for p in (ci.INDEX, "./group/a", "./group/b", "./group/a/c")}
        scope, _ = self.pr("tools/group/README.md", graph=graph)
        self.assertEqual(set(scope.packages), set(graph))
        scope, _ = self.pr("tools/group/a/c/data/x", graph=graph)
        self.assertEqual(set(scope.packages), {ci.INDEX, "./group/a/c"})

    def test_import_closure(self):
        entries = []
        for name, key, dep in [
            ("internal/leancore", None, None),
            ("internal/toolindex", None, None),
            ("a", "Imports", "internal/leancore"),
            ("b", "TestImports", "a"),
            ("c", "XTestImports", "b"),
        ]:
            entry = {"Dir": str(ci.TOOLS / name), "ImportPath": ci.MODULE + "/" + name}
            if key:
                entry[key] = [ci.MODULE + "/" + dep]
            entries.append(json.dumps(entry))
        with patch("subprocess.check_output", return_value="\n".join(entries).encode()) as run:
            graph = ci.load_graph()
        self.assertEqual(run.call_args.args[0], ["go", "list", "-C", "tools", "-json", "./..."])
        for key, value in {
            "GO111MODULE": "on",
            "GOWORK": "off",
            "GOENV": "off",
            "GOFLAGS": "",
        }.items():
            self.assertEqual(run.call_args.kwargs["env"][key], value)
        self.assertEqual(
            ci.scoped_packages(["tools/a/x.go"], graph), ("./a", "./b", "./c", ci.INDEX)
        )
        self.assertTrue(ci.packages_need_lean(ci.TOOLS, ["./c"], graph))

    def test_transitive_lean_marker(self):
        # Package ./alpha-dag does not use Lean, but if it transitively imports
        # ./tactic-mine (which uses SUBLEMMA_LEAN_BIN without internal/leancore),
        # packages_need_lean must detect the transitive marker.
        synthetic = {
            "./alpha-dag": {"./tactic-mine"},
            "./tactic-mine": set(),
            "./proof-bench": set(),
        }
        self.assertTrue(ci.packages_need_lean(ci.TOOLS, ["./alpha-dag"], synthetic))
        self.assertFalse(ci.packages_need_lean(ci.TOOLS, ["./proof-bench"], synthetic))

    def test_bad_go_list(self):
        entry = {"Dir": str(ci.TOOLS / "a"), "ImportPath": ci.MODULE + "/a"}
        for result in [
            subprocess.CalledProcessError(1, "go"),
            b"",
            b"garbage",
            b"[]",
            b"{}",
            json.dumps(dict(entry, Imports="bad")).encode(),
            json.dumps(dict(entry, TestImports=[None])).encode(),
            json.dumps(dict(entry, XTestImports=[ci.MODULE + "/missing"])).encode(),
            json.dumps(entry).encode() * 2,
        ]:
            with (
                self.subTest(result=result),
                patch("subprocess.check_output", side_effect=[result]),
                patch.object(ci, "changed_paths", return_value=["tools/a/x.go"]),
            ):
                scope, graph = ci.plan("pull_request")
                self.assert_full(scope)
                for i in range(4):
                    shard = ci.shard_outputs(scope, graph, i, 4)
                    self.assertEqual(shard["packages"], ("./...",) if i == 0 else ())
                    self.assertEqual(shard["need_lean"], i == 0)

    def test_lpt(self):
        for packages in (self.graph, ["./a", "./b", "./c", "./d", "./e"], [], ["./a"]):
            for count in (1, 2, 4, 64):
                buckets = ci.partition_packages_lpt(packages, count)
                self.assertEqual(len(buckets), count)
                self.assertEqual(buckets, ci.partition_packages_lpt(reversed(packages), count))
                self.assertCountEqual([p for bucket in buckets for p in bucket], list(packages))
                for bucket in buckets:
                    self.assertEqual(tuple(sorted(bucket)), bucket)
        self.assertEqual(
            ci.partition_packages_lpt(["./alpha-dag", "./a", "./b", "./c"], 2),
            (("./alpha-dag", "./c"), ("./a", "./b")),
        )

    def test_live_four_shard_balance(self):
        buckets = ci.partition_packages_lpt(self.graph, 4)
        weights = ci.HEAVY_PACKAGE_WEIGHTS_S
        abundance = "./abundance-tree-cert"
        self.assertIn(abundance, buckets[0])
        self.assertGreater(weights[abundance], max(w for p, w in weights.items() if p != abundance))
        self.assertEqual(set(buckets[0]).intersection(weights), {abundance})
        loads = [sum(weights.get(p, ci.DEFAULT_PACKAGE_WEIGHT_S) for p in b) for b in buckets]
        self.assertLessEqual(max(loads) - min(loads), ci.DEFAULT_PACKAGE_WEIGHT_S, loads)

    def test_invalid_shards(self):
        for buckets in ([["a"]], [["a"], ["a"]], [[], []], [["a"], ["b"]], [["a", "a"], []]):
            with self.assertRaises(ci.ShardPlanError):
                ci.verify_shard_partition(["a"], buckets, 2)
        for index, count in ((-1, 4), (4, 4), (0, 0), (0, 65)):
            with self.assertRaises(ci.ShardPlanError):
                ci.shard_outputs(ci.Plan("full", "test"), {}, index, count)

    def test_live_lean_consumers(self):
        self.assertGreaterEqual(len(self.graph), 49)
        expected = {
            "./" + name
            for name in [
                "abundance-tree-cert",
                "arith-witness",
                "egraph-cert",
                "farkas-cert",
                "fourier-cert",
                "gf2-rabin-cert",
                "internal/leancore",
                "interval-horner-cert",
                "ldlt-sos-cert",
                "mincut-gh-cert",
                "ncsos-cert",
                "orbit-cert",
                "pell-cert",
                "prime-bound-cert",
                "residue-cert",
                "sublemma-t0",
                "tactic-mine",
            ]
        }
        non_lean_controls = {
            "./alpha-dag",
            "./bohr-layercake-cert",
            "./catalog-export",
            "./internal/toolindex",
            "./proof-bench",
        }
        actual = {p for p in self.graph if ci.packages_need_lean(ci.TOOLS, [p], self.graph)}
        self.assertTrue(expected.issubset(actual), f"missing expected lean consumers: {expected - actual}")
        self.assertTrue(
            non_lean_controls.isdisjoint(actual),
            f"unexpected lean classification: {non_lean_controls & actual}",
        )
        scope = ci.Plan("full", "test", tuple(self.graph))
        for i in range(4):
            shard = ci.shard_outputs(scope, self.graph, i, 4)
            self.assertEqual(shard["need_lean"], bool(actual.intersection(shard["packages"])))
        scope = ci.Plan("full", "test", ("./alpha-dag", "./tactic-mine"))
        self.assertFalse(ci.shard_outputs(scope, self.graph, 0, 2)["need_lean"])
        self.assertTrue(ci.shard_outputs(scope, self.graph, 1, 2)["need_lean"])

    def test_markers(self):
        for source in (
            b"SUBLEMMA_LEAN_BIN",
            b"SUBLEMMA_REQUIRE_LEAN_CORE",
            b'LookPath("lean")',
            b'exec.Command("lean", file)',
            b'exec.CommandContext(ctx,\n "lean", f)',
        ):
            self.assertRegex(source, ci.LEAN_MARKER)
        self.assertNotRegex(b'exec.Command("leaner")', ci.LEAN_MARKER)

    def test_cli(self):
        output = mock_open()
        with (
            patch.dict(os.environ, EVENT_NAME="push", GITHUB_OUTPUT="out"),
            patch("sys.argv", ["scope", "--plan", "--event-name", "pull_request"]),
            patch.object(ci, "changed_paths", return_value=["README.md"]),
            patch("builtins.open", output),
            patch("sys.stdout", new_callable=io.StringIO) as stdout,
        ):
            ci.main()
        written = "".join(c.args[0] for c in output().write.call_args_list)
        self.assertEqual(written, stdout.getvalue())
        self.assertEqual(
            written, "run_go=false\nmode=skip\nshard_count=0\nshards=[]\nreason=non_go_only\n"
        )
        for value in ("a\rb", "a\nb"):
            with self.assertRaises(ValueError):
                ci.emit({"reason": value})

    def test_coordinated_fallback(self):
        with (
            patch("sys.argv", ["scope", "--shard-index", "0", "--shard-count", "4"]),
            patch.dict(
                os.environ, PLAN_REASON="go_list_failed", EVENT_NAME="push", GITHUB_OUTPUT=""
            ),
            patch("sys.stdout", new_callable=io.StringIO) as stdout,
            patch.object(ci, "load_graph", side_effect=ValueError),
        ):
            ci.main()
            self.assertIn('packages=["./..."]\nneed_lean=true', stdout.getvalue())
            os.environ["PLAN_REASON"] = "non_pr"
            with self.assertRaises(ci.ShardPlanError):
                ci.main()
