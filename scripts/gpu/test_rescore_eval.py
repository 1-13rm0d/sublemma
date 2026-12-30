import importlib.util
import io
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch


spec = importlib.util.spec_from_file_location("rescore_eval", Path(__file__).with_name("rescore_eval.py"))
ev = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ev)


def arguments(*flags):
    return ev.build_parser().parse_args(["--model-name", "test", "--out-dir", ".", *flags])


class SliceSelectionTests(unittest.TestCase):
    def test_selected_inputs_runs_and_summaries(self):
        a = {"all": {"count": 60}}
        b = {"all": {"count": 100}, "canary_24": {"count": 24}}
        for flags, expected_a, expected_b in [
            ([], a, b),
            (["--skip-slice-a"], None, b),
            (["--skip-slice-b"], a, None),
        ]:
            with self.subTest(flags=flags), tempfile.TemporaryDirectory() as out:
                repairs = Path(out, "test.jsonl")
                manifest = Path(out, "manifest.json")
                # Leave skipped inputs absent so opening either one fails.
                if expected_a:
                    repairs.write_text("", encoding="utf-8")
                if expected_b:
                    manifest.write_text('{"tasks": []}', encoding="utf-8")
                argv = ["rescore_eval", "--model-name", "test", "--out-dir", out,
                        "--test-jsonl", str(repairs), "--manifest-v2", str(manifest), *flags]
                results = {"slice_a_repair_60": expected_a, "slice_b_bench_v2_100": expected_b}
                with (
                    patch("sys.argv", argv),
                    patch("sys.stdout", new_callable=io.StringIO) as stdout,
                    patch.object(ev, "run_slice", side_effect=lambda label, *args: results[label]) as run,
                ):
                    ev.main()
                self.assertEqual([call.args[0] for call in run.call_args_list],
                                 [label for label, result in results.items() if result])
                saved = Path(out, "combined_summary.json").read_text(encoding="utf-8")
                self.assertEqual(json.loads(saved), {
                    "model": "test", "slice_a": expected_a, "slice_b": expected_b,
                })
                printed = stdout.getvalue().split("=== COMBINED SUMMARY ===")[-1]
                self.assertEqual(json.loads(printed), {
                    "model": "test",
                    "slice_a_all": a["all"] if expected_a else None,
                    "slice_b_all": b["all"] if expected_b else None,
                    "slice_b_canary": b["canary_24"] if expected_b else None,
                })

    def test_cannot_skip_both(self):
        argv = ["rescore_eval", "--model-name", "test", "--out-dir", ".",
                "--skip-slice-a", "--skip-slice-b"]
        with (
            patch("sys.argv", argv),
            patch("sys.stderr", new_callable=io.StringIO) as stderr,
            patch.object(ev, "open", create=True) as opened,
            patch.object(ev, "run_slice") as run,
            self.assertRaises(SystemExit) as error,
        ):
            ev.main()
        self.assertEqual(error.exception.code, 2)
        self.assertIn("cannot skip both slices", stderr.getvalue())
        opened.assert_not_called()
        run.assert_not_called()


class DurationTests(unittest.TestCase):
    def test_valid(self):
        for value, seconds in [
            (4, 4), (0.25, .25), ("2.5", 2.5), ("250ms", .25), ("1m30s", 90),
            ("1h2m3.5s500ms", 3724), (".5m", 30), ("1.5h", 5400),
        ]:
            with self.subTest(value=value):
                self.assertAlmostEqual(ev.parse_duration_seconds(value), seconds)

    def test_invalid(self):
        for value in [None, True, "", " ", "1d", "1s2", "1m 3s", "1..2s", "1s!", "1e3",
                      -1, "-2s", "1m-2s", 0, "0s", "0m0s", "NaN", "Inf", float("nan"),
                      float("inf"), "9" * 400 + "h"]:
            with self.subTest(value=value), self.assertRaises(ValueError):
                ev.parse_duration_seconds(value)

    def test_budget(self):
        for flags, seconds in [
            ([], 810), (["--tier1-max-samples", "-1"], 90),
            (["--tier1-max-samples", "2", "--tier1-timeout", "1m30s",
              "--t0-budget", "10s", "--lean-timeout", "75s"], 265),
            (["--task-timeout", "3.5s"], 3.5),
        ]:
            with self.subTest(flags=flags):
                self.assertEqual(ev.derive_task_timeout_seconds(arguments(*flags)), seconds)
        for value in ["", "0", "-1", "NaN", "bad", "1000h"]:
            with self.subTest(value=value), self.assertRaises(ValueError):
                ev.derive_task_timeout_seconds(arguments("--task-timeout", value))

    def test_numeric_ladder_flags(self):
        args = arguments("--lean-timeout", "2", "--t0-budget", ".5", "--tier1-timeout", "30")
        self.assertEqual((args.lean_timeout, args.t0_budget, args.tier1_timeout), ("2s", ".5s", "30s"))
        self.assertEqual(ev.derive_task_timeout_seconds(args), 180.5)


class TaskTests(unittest.TestCase):
    def setUp(self):
        self.args = arguments("--task-timeout", "2m", "--workers", "1")
        self.item = dict(task_id="slow", statement="example : True", toolchain="v4.33.1")
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.directory = Path(directory.name)

    def test_expired_output(self):
        for stdout, stderr in [(None, None), ('{"ok":1}', "tail"), (b'{"ok":1}', b"x" * 500 + b"\xff")]:
            with self.subTest(stderr=stderr):
                exc = subprocess.TimeoutExpired("ladder", 120, output=stdout, stderr=stderr)
                with patch.object(subprocess, "run", side_effect=exc) as run:
                    res = ev.run_one_task(self.item, self.args, self.directory, False)
                self.assertEqual(run.call_args.kwargs["timeout"], 120)
                self.assertTrue(res["timed_out"])
                self.assertEqual(res["timeout_sec"], 120)
                self.assertIsNone(res["rc"])
                self.assertEqual(res["ladder"], {"ok": 1} if stdout else None)
                self.assertEqual(res["stderr"], "x" * 399 + "�" if isinstance(stderr, bytes) else stderr or "")
                self.assertEqual(res["breadcrumbs"], [])
                res["wall_ms"] = 123
                self.check_timeout(res, 1, 123)

    def check_timeout(self, res, shot, elapsed):
        attempts, meta = ev.extract_attempts(res, self.args)
        last = attempts[-1]
        self.assertEqual(last["shot_idx"], shot)
        self.assertEqual(last["wall_ms"], elapsed)
        self.assertEqual(last["error_class"], "timeout")
        for key in ("apply_ok", "check_ok", "certify_ok"):
            self.assertIs(last[key], False)
        self.assertEqual(meta["err_classes"]["timeout"], 1)
        self.assertNotIn("harness_error", meta["err_classes"])
        return attempts

    def test_partial(self):
        row = dict(record_type="turn", tier="tier1", turn=4, elapsed_ms=20, error_class="lean_error")

        def expire(cmd, **kwargs):
            path = Path(cmd[cmd.index("-breadcrumbs") + 1])
            path.write_bytes(json.dumps(row).encode() + b'\n{"error":"\xe2')
            raise subprocess.TimeoutExpired(cmd, kwargs["timeout"])

        with patch.object(subprocess, "run", side_effect=expire):
            res = ev.run_one_task(self.item, self.args, self.directory, False)
        self.assertEqual(res["breadcrumbs"], [row])
        attempts = self.check_timeout(dict(res, wall_ms=50), 5, 30)
        self.assertEqual([a["error_class"] for a in attempts], ["lean_error", "timeout"])
        self.check_timeout(dict(res, wall_ms=10), 5, 0)
        for tier in ["t0", "tier1"]:
            row = dict(row, tier=tier, solved=True, error_class="")
            attempts, meta = ev.extract_attempts(dict(res, breadcrumbs=[row]), self.args)
            self.assertTrue(meta["solved"])
            self.assertEqual(len(attempts), 1)
            self.assertNotIn("timeout", meta["err_classes"])

    def test_normal(self):
        with patch.object(subprocess, "run", return_value=subprocess.CompletedProcess([], 1, "", "failed")):
            res = ev.run_one_task(self.item, self.args, self.directory, False)
        self.assertFalse(res["timed_out"])
        self.assertEqual((res["timeout_sec"], res["rc"]), (120, 1))
        attempts, _ = ev.extract_attempts(res, self.args)
        self.assertEqual(attempts[0]["error_class"], "harness_error")

    def test_slice_continues(self):
        def ladder(cmd, **kwargs):
            if "slow" in cmd:
                raise subprocess.TimeoutExpired(cmd, kwargs["timeout"])
            path = Path(cmd[cmd.index("-breadcrumbs") + 1])
            path.write_text(json.dumps(dict(record_type="turn", tier="t0", solved=True)))
            return subprocess.CompletedProcess(cmd, 0, "{}", "")

        with patch.object(subprocess, "run", side_effect=ladder):
            ev.run_slice("B", [self.item, dict(self.item, task_id="fast")], self.args,
                         self.directory, False, None)
        summary = json.loads((self.directory / "summary.json").read_text())
        attempts = [json.loads(line) for line in (self.directory / "attempts.jsonl").read_text().splitlines()]
        self.assertEqual(len(attempts), 2)
        self.assertEqual({a["task_id"]: a.get("error_class") for a in attempts},
                         {"slow": "timeout", "fast": None})
        self.assertEqual(summary["error_classes"], {"timeout": 1})
        self.assertEqual(summary["solved_ids"], ["fast"])

    def test_turn_verdicts(self):
        good = {"forbidden_constants_ok": True}
        bad = {"forbidden_constants_ok": False}
        for tier in ("t0", "tier1"):
            for solved, error, row_flags, ladder, restricted, clean, passed in [
                (True, "", {}, {}, False, True, True),
                ("false", "lean_error", {}, {}, False, True, False),
                ("true", "", {}, {}, False, True, False),
                (1, "", {}, {}, False, True, False),
                (True, "lean_error", {}, {}, False, True, False),
                (True, "", {}, {}, True, False, False),
                (True, "", good, {}, True, True, True),
                (True, "", {}, good, True, True, True),
                (True, "", bad, good, False, False, False),
                (True, "", good, bad, True, False, False),
                (True, "", {"forbidden_constants_ok": 1}, {}, True, False, False),
            ]:
                row = dict(record_type="turn", tier=tier, solved=solved, error_class=error, **row_flags)
                item = dict(self.item, forbidden_constants=["Bad"] if restricted else [])
                with self.subTest(row=row, ladder=ladder, restricted=restricted):
                    res = dict(item=item, breadcrumbs=[row], ladder=ladder, wall_ms=1)
                    attempts, meta = ev.extract_attempts(res, self.args)
                    self.assertIs(meta["solved"], passed)
                    self.assertIs(attempts[0]["check_ok"], passed)
                    self.assertIs(attempts[0]["certify_ok"], passed)
                    self.assertIs(attempts[0]["forbidden_constants_ok"], clean)
                    metrics = ev.compute_slice_metrics([item], attempts, "", None, self.directory, tier)
                    self.assertEqual(metrics["pass@1"], float(passed))

    def test_fallback_constants(self):
        for timeout in (True, False):
            for ladder, clean in [({}, False), ({"forbidden_constants_ok": False}, False),
                                  ({"forbidden_constants_ok": True}, True)]:
                with self.subTest(timeout=timeout, ladder=ladder):
                    res = dict(item=dict(self.item, forbidden_constants=["Bad"]), breadcrumbs=[],
                               ladder=ladder, timed_out=timeout, wall_ms=1)
                    attempts, _ = ev.extract_attempts(res, self.args)
                    self.assertIs(attempts[0]["forbidden_constants_ok"], clean)
                    self.assertFalse(attempts[0]["certify_ok"])

    def test_outer_proof(self):
        for statement, suffix in [
            ("def x := 1\ntheorem demo : x = 1", " := by\n  sorry\n"),
            ("theorem «sorry» : True", " := by\n  sorry\n"),
            ("example : True := by -- sorry", "\n  sorry\n"),
            ("theorem sorry_free : True", " := by\n  sorry\n"),
            ("theorem demo (h : True := by trivial) : True", " := by\n  sorry\n"),
            ("theorem demo {x : Nat := 0} [h : C (by sorry)] : True", " := by\n  sorry\n"),
            ('example : "sorry := by" = "sorry := by"', " := by\n  sorry\n"),
            ("example : True /- /- sorry -/ := by -/", " := by\n  sorry\n"),
            ("example : True -- sorry := by", "\n  := by\n    sorry\n"),
            ("example : True :=", " by\n  sorry\n"),
            ("example : True := /- why -/ by", "\n  sorry\n"),
            ("example : True := by trivial", "\n"),
            ("example : True := True.intro", "\n"),
            ("example : True := sorry", "\n"),
        ]:
            with self.subTest(statement=statement):
                self.assertEqual(ev.build_stub_source({"statement": statement}), statement + suffix)
