"""CPU-only Wave 8 contracts using isolated executable CLI doubles."""

import json
import math
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import gittins_scheduler as gs


def row(key="a", length=0, cohort="repair", family="other"):
    return dict(task_id=key, header_prefix="x" * length, cohort=cohort, family=family)


POINT = dict(budget_b=1, solves_s=0, cost_wh=0.5)
DECISION = dict(gittins_stop_b=2, best_yield_b=1)
INVALID = [True, False, None, "1", math.nan, math.inf, -math.inf, -1]


class FeatureTests(unittest.TestCase):
    def test_calibration(self):
        for length, logit in [(399, 1.3), (400, .75), (900, .75), (901, .4),
                              (1500, .4), (1501, 0)]:
            self.assertEqual(gs.calibrated_prior(row(length=length)),
                             round(1 / (1 + math.exp(-logit)), 4))
        for family in ("sublemma", "oeis", "mo"):
            self.assertEqual(gs.calibrated_prior(row(family=family)), .832)
        for family in ("erdos", "opg", "formal-conjectures"):
            self.assertEqual(gs.calibrated_prior(row("a", 1501, "coldstart", family)), .0573)
        self.assertAlmostEqual(gs.estimate_goal_cost_wh(row(length=400)), .006)

    def test_bad_features(self):
        for bad in (None, [], {}, dict(row(), header_prefix=42)):
            for func in (gs.calibrated_prior, gs.estimate_goal_cost_wh):
                with self.assertRaises(ValueError):
                    func(bad)
        for bad in (dict(row(), cohort="unknown"), dict(row(), family=None),
                    dict(row(), family=""), {"header_prefix": "", "family": "mo"}):
            with self.assertRaises(ValueError):
                gs.calibrated_prior(bad)

    def test_alignment(self):
        marker = "\n-- [APC-ROOT-ALIGN:"
        self.assertEqual(gs.APC_ROOT_ALIGN_MARKER, marker)
        for prompt in ["∀ a : ℕ, a ≤ a", "⟨a, b⟩\n", marker] + ["x" * n for n in range(131)]:
            out = gs.format_apc_aligned_root_prefix(prompt)
            self.assertTrue(out.startswith(prompt))
            original, suffix = out.rsplit(marker, 1)
            self.assertEqual(original, prompt)
            self.assertRegex(suffix, r"^={0,63}\]\n\Z")
            self.assertEqual(len(out.encode()) % 64, 0)
            self.assertEqual(out, gs.format_apc_aligned_root_prefix(prompt))
        for block in (0, -1, True, 4.0, None):
            with self.assertRaises(ValueError):
                gs.format_apc_aligned_root_prefix("", block_bytes=block)
        with self.assertRaises(ValueError):
            gs.format_apc_aligned_root_prefix(b"x")

    def test_turns(self):
        first = gs.build_apc_turn_messages("sys", "∀", block_bytes=17)
        second = gs.build_apc_turn_messages("sys", "∀", diag_delta="abcd", block_bytes=17,
                                           max_delta_chars=3)
        self.assertEqual(first, second[:2])
        self.assertEqual(len(first[1]["content"].encode()) % 17, 0)
        self.assertEqual([m["role"] for m in second], ["system", "user", "assistant", "user"])
        self.assertEqual(second[2]["content"], "  sorry")
        self.assertEqual(second[3]["content"], "Diagnostic delta (fix only this error):\nabc")


class SchedulerTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def cli(self, code, name="mock"):
        path = self.root / name
        path.write_text(f"#!{sys.executable}\nimport json, sys, time\n" + code)
        path.chmod(0o700)
        return path

    def reply(self, obj):
        return self.cli(f"print({json.dumps(obj)!r})")

    def d2(self, *policies):
        return self.cli(f"""
assert sys.argv[1:] == ['d2']
spec = json.load(sys.stdin)
print(json.dumps(dict(results=[dict(policy=p, spec=spec) for p in {policies!r}])))
""", "d2")

    def test_batch(self):
        result = gs.run_escalation_d2_batch([0, .123456, 1],
                                            binary=self.d2("prove", "abstain", "prove"))
        self.assertEqual(result[0]["spec"], {
            "priors": ["0.0000", "0.1235", "1.0000"], "s": "0.65", "q": "0.30",
            "alpha_t": "0.02", "alpha_f": "0.05", "beta_t": "0.01", "m": "0.0001",
            "c": "0.0001", "c_pos": "0.015", "y_star": "25.0",
        })
        result = gs.run_escalation_d2_batch([.1], binary=self.d2("prove"),
                                            spec_overrides={"q": "0.40"})
        self.assertEqual(result[0]["spec"]["q"], "0.40")

    def test_bad_batch(self):
        for priors in [[], None] + [[p] for p in INVALID + [1.01]]:
            with self.subTest(priors=priors), self.assertRaises(ValueError):
                gs.run_escalation_d2_batch(priors, binary=self.root / "missing")
        for results in (None, {}, [], [{}, {}], [None], [{}], [{"policy": 1}],
                        [{"policy": ""}], [{"policy": "  "}]):
            with self.subTest(results=results), self.assertRaises(ValueError):
                gs.run_escalation_d2_batch([.1], binary=self.reply({"results": results}))

    def test_cli_errors(self):
        for call, data in [(gs.run_escalation_d2_batch, [.5]), (gs.run_proof_bench_stop, [POINT])]:
            missing = self.root / "missing"
            with self.assertRaises(FileNotFoundError):
                call(data, binary=missing)
            for timeout in INVALID + [0]:
                with self.assertRaises(ValueError):
                    call(data, binary=missing, timeout_s=timeout)
            binary = self.cli("pass")
            binary.chmod(0o600)
            with self.assertRaises(PermissionError):
                call(data, binary=binary)
            with self.assertRaises(subprocess.TimeoutExpired):
                call(data, binary=self.cli("time.sleep(5)"), timeout_s=.05)
            with self.assertRaises(subprocess.CalledProcessError):
                call(data, binary=self.cli("sys.exit(3)"))
            for output in ("not json", "[]", "{}", '{"x": NaN}'):
                with self.assertRaises(ValueError):
                    call(data, binary=self.cli(f"print({output!r})"))

    def test_stop(self):
        binary = self.cli(f"""
assert sys.argv[1:] == ['stop', '-in', '-']
print(json.dumps(dict({DECISION!r}, request=json.load(sys.stdin))))
""")
        for shadow in (None, .25):
            out = gs.run_proof_bench_stop([POINT], binary=binary, shadow_yield=shadow)
            expected = {"points": [POINT]}
            if shadow is not None:
                expected["shadow_yield"] = shadow
            self.assertEqual(out["request"], expected)
        for key in DECISION:
            for value in (True, 0, -1, 1.5, "1", None):
                bad = dict(DECISION)
                if value is None:
                    del bad[key]
                else:
                    bad[key] = value
                with self.assertRaises(ValueError):
                    gs.run_proof_bench_stop([POINT], binary=self.reply(bad))

    def test_bad_points(self):
        missing = self.root / "missing"
        cases = [
            [], None, [None], [{}], (POINT,), [POINT, POINT],
            [dict(POINT, budget_b=2), POINT],
            [POINT, dict(budget_b=2, solves_s=1, cost_wh=0.5)],
            [POINT, dict(budget_b=2, solves_s=1, cost_wh=0.4)],
            [dict(POINT, extra=1)],
        ]
        for key, extra in [("budget_b", [0, 1.0]), ("solves_s", [.5]), ("cost_wh", [0])]:
            cases.extend([[dict(POINT, **{key: v})] for v in INVALID + extra])
        for points in cases:
            with self.subTest(points=points), self.assertRaises(ValueError):
                gs.run_proof_bench_stop(points, binary=missing)
        for shadow in INVALID + [0]:
            if shadow is None:
                continue
            with self.assertRaises(ValueError):
                gs.run_proof_bench_stop([POINT], binary=missing, shadow_yield=shadow)
            with self.assertRaises(ValueError):
                gs.run_gittins_waves([row()], lambda *_: ([], .5),
                                     escalation_bin=missing, proof_bench_bin=missing,
                                     shadow_yield=shadow)

    def test_should_stop_validation_short_curve(self):
        missing = self.root / "missing"
        self.assertEqual(gs.should_stop_after_wave([], 1, proof_bench_bin=missing), (False, None))
        self.assertEqual(gs.should_stop_after_wave([POINT], 1, proof_bench_bin=missing), (False, None))
        for bad_call in (
            lambda: gs.should_stop_after_wave("x", 1, proof_bench_bin=missing),
            lambda: gs.should_stop_after_wave([], 0, proof_bench_bin=missing),
            lambda: gs.should_stop_after_wave([], True, proof_bench_bin=missing),
            lambda: gs.should_stop_after_wave([], 1, proof_bench_bin=missing, shadow_yield=0),
            lambda: gs.should_stop_after_wave([], 1, proof_bench_bin=missing, shadow_yield=-1),
            lambda: gs.should_stop_after_wave([], 1, proof_bench_bin=missing, timeout_s=0),
            lambda: gs.should_stop_after_wave([dict(POINT, extra=1)], 1, proof_bench_bin=missing),
        ):
            with self.assertRaises(ValueError):
                bad_call()

    def test_plan(self):
        rows = [row("b"), row("drop"), row("a"), row("c", 399, family="mo"), row("d", 0, "coldstart")]
        plan = gs.plan_gittins_schedule(rows, escalation_bin=self.d2(
            "prove", "abstain", "prove", "prove", "prove"))
        self.assertEqual(plan["active_rows"], [rows[i] for i in (2, 0, 3, 4)])
        self.assertEqual(plan["abstained_count"], 1)
        self.assertEqual(plan["priors"], list(map(gs.calibrated_prior, rows)))
        self.assertEqual(plan["d2_results"][1]["policy"], "abstain")
        self.assertGreaterEqual(plan["d2_ms"], 0)

    def test_waves(self):
        for stop_b in (1, 2, 3):
            calls = []

            def evaluate(idx, remaining):
                calls.append((idx, [r["task_id"] for r in remaining]))
                return (["a"] if idx == 0 else []), .5

            out = gs.run_gittins_waves([row(), row("b"), row("c")], evaluate,
                                       escalation_bin=self.d2("prove", "prove", "abstain"),
                                       proof_bench_bin=self.reply(dict(DECISION, gittins_stop_b=stop_b)))
            count = max(2, stop_b)
            self.assertEqual(calls, [(0, ["a", "b"]), (1, ["b"]), (2, ["b"])][:count])
            self.assertEqual(out["solved_ids"], ["a"])
            self.assertEqual(out["budget_points"], [
                dict(budget_b=i, solves_s=1, cost_wh=.5 * i) for i in range(1, count + 1)])

    def test_completion_and_invalid_callbacks(self):
        for policy in ("abstain", "prove"):
            out = gs.run_gittins_waves([row()], lambda *_: (["a"], .2),
                                       escalation_bin=self.d2(policy), proof_bench_bin=self.root / "missing")
            self.assertEqual(out["solved_ids"], [] if policy == "abstain" else ["a"])
            self.assertIsNone(out["stop_decision"])
        for result in [(["unknown"], .2), ([], math.inf), ([], True), ([], 0)]:
            with self.assertRaises(ValueError):
                gs.run_gittins_waves([row()], lambda *_: result, escalation_bin=self.d2("prove"),
                                     proof_bench_bin=self.root / "missing")


if __name__ == "__main__":
    unittest.main()
