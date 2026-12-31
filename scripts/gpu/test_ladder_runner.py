"""Exercise the real scheduler with offline oracle, solver and CLI doubles."""

from dataclasses import asdict, replace
import json
import subprocess
import unittest
from unittest.mock import Mock, call, patch

if __package__:
    from . import ladder_runner as ladder
else:
    import ladder_runner as ladder


def goal(key, cohort="repair"):
    return ladder.Goal(key, "example : True", cohort, "mo")


def goals(*keys):
    return tuple(map(goal, keys))


class LadderTests(unittest.TestCase):
    def setUp(self):
        self.health = self.mock_method(ladder.preflight, "run_oracle_preflight")
        self.health.return_value = {"vllm": {"ok": True}, "lean_worker": {"ok": True, "ready": True}}
        self.plan = self.mock_method(ladder.gittins_scheduler, "run_escalation_d2_batch")
        self.plan.side_effect = lambda priors, **kw: [{"policy": "try"} for _ in priors]
        self.stop = self.mock_method(ladder.gittins_scheduler, "run_proof_bench_stop")
        self.stop.return_value = {"gittins_stop_b": 2}
        self.solvers = ladder.Solvers(Mock(return_value=[]), Mock(return_value=[]),
                                      Mock(return_value=([], .1)), Mock(return_value={}))

    def mock_method(self, module, name):
        context = patch.object(module, name)
        self.addCleanup(context.stop)
        return context.start()

    def run_batch(self, batch, closers=("simp", "omega"), **kwargs):
        return ladder.run_ladder(batch, self.solvers, closers=closers, **kwargs)

    def test_waterfall_and_single_pooled_descent(self):
        escalate = Mock(return_value=["q"])
        self.solvers = s = replace(self.solvers, escalate_r3=escalate)
        s.tier0.side_effect = [["a"], ["p1"]]
        s.saved_state.side_effect = [["b"], ["p2"]]
        s.arm_c0.return_value = (["c"], .5)
        s.sketch.return_value = {"p": goals("p1", "p2"), "q": goals("q1"), "r": ()}
        batch = goals("a", "b", "c", "p", "q", "r", "u")
        result = self.run_batch(batch, max_waves=1)
        self.assertEqual(result.certified,
                         {"a": "R0", "b": "R0.5", "c": "R1", "p": "R2", "q": "R3"})
        self.assertEqual(result.unsolved, ("r", "u"))
        self.assertEqual(result.subgoal_certified, {"p1": "R0", "p2": "R0.5"})
        self.assertEqual(s.tier0.call_args_list, [call(batch), call(goals("p1", "p2", "q1"))])
        closers = ("simp", "omega")
        self.assertEqual(s.saved_state.call_args_list,
                         [call(batch[1:], closers), call(goals("p2", "q1"), closers)])
        s.arm_c0.assert_called_once_with(0, batch[2:])
        s.sketch.assert_called_once_with(batch[3:])
        escalate.assert_called_once_with(batch[4:])
        self.health.assert_called_once()
        self.assertEqual([x["budget_points"][0]["cost_wh"] for x in result.schedules], [.5])

    def test_stop_at_first_certified_rung(self):
        for index, rung in enumerate(("R0", "R0.5", "R1", "R2", "R3")):
            with self.subTest(rung=rung):
                callbacks = [Mock(return_value=[]) for _ in range(5)]
                callbacks[2].return_value = ([], .1)
                callbacks[3].return_value = {}
                callbacks[index].return_value = {
                    2: (["a"], .1), 3: ladder.CertifiedR2(["a"])
                }.get(index, ["a"])
                self.solvers = ladder.Solvers(*callbacks)
                result = self.run_batch(goals("a"), max_waves=1)
                self.assertEqual(result.certified, {"a": rung})
                self.assertFalse(result.unsolved)
                for i, callback in enumerate(callbacks):
                    self.assertEqual(callback.call_count, int(i <= index))

    def test_invalid_r3_ids(self):
        self.solvers.tier0.return_value = ["done"]
        for bad in (["done"], ["unknown"], ["a", "a"], ["a", None], "a", {"a": True}, None):
            self.solvers = replace(self.solvers, escalate_r3=Mock(return_value=bad))
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                self.run_batch(goals("done", "a"), max_waves=1)

    def test_order_abstain_and_stop(self):
        self.plan.side_effect = None
        self.plan.return_value = [{"policy": p} for p in ("try", "abstain", "try")]
        cold = goal("cold", "coldstart")
        self.solvers.arm_c0.side_effect = [(["hot"], .1), ([], .2)]
        result = self.run_batch((cold, goal("skip"), goal("hot")))
        self.assertEqual(self.solvers.arm_c0.call_args_list,
                         [call(0, (goal("hot"), cold)), call(1, (cold,))])
        self.stop.assert_called_once()
        self.assertEqual(result.schedules[0]["abstained_count"], 1)
        self.solvers.sketch.assert_called_once_with((cold, goal("skip")))
        self.assertEqual(result.unsolved, ("cold", "skip"))

    def test_empty_and_cheap_success(self):
        self.assertEqual(self.run_batch(()).unsolved, ())
        self.solvers.tier0.assert_not_called()
        self.solvers.tier0.return_value = ["a"]
        self.assertEqual(self.run_batch(goals("a")).certified, {"a": "R0"})
        self.solvers.saved_state.assert_not_called()
        self.solvers.saved_state.return_value = ["b"]
        self.assertFalse(self.run_batch(goals("a", "b")).unsolved)
        for callback in (self.health, self.plan, self.solvers.arm_c0, self.solvers.sketch):
            callback.assert_not_called()

    def test_preflight_failure(self):
        for bad in (False, {}, {"vllm": {"ok": True}, "lean_worker": {"ok": True}},
                    ladder.preflight.PreflightError("down")):
            self.health.side_effect = [bad]
            with self.assertRaises(ladder.preflight.PreflightError):
                self.run_batch(goals("a"), vllm_url="v", lean_worker_url="l")
            self.health.assert_called_with("v", "l")
        self.plan.assert_not_called()
        self.solvers.arm_c0.assert_not_called()
        self.solvers.sketch.assert_not_called()

    def test_open_leaf_never_reenters_r1(self):
        self.solvers.sketch.return_value = {"a": goals("b")}
        result = self.run_batch(goals("a"), max_waves=1)
        self.assertEqual(result.unsolved, ("a",))
        self.health.assert_called_once()
        self.solvers.arm_c0.assert_called_once_with(0, goals("a"))
        self.plan.assert_called_once()

    def test_invalid_inputs_before_solver(self):
        for batch in (goals("a", "a"), goals(""), goals(" "), goals(None), (goal("a", "bad"),)):
            with self.subTest(batch=batch), self.assertRaises(ValueError):
                self.run_batch(batch)
        for bad in (0, -1, True, 1.5, float("inf"), None):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                self.run_batch(goals("a"), max_waves=bad)
        for bad in ("field_simp", "FIELD_SIMP", " field_simp ", "first | field_simp",
                    "field_simp [x]", "", None):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                self.run_batch(goals("a"), closers=["simp", bad])
        self.solvers.tier0.assert_not_called()

    def test_abstention_can_close_by_cheap_descent(self):
        self.solvers = replace(self.solvers, escalate_r3=Mock())
        self.plan.side_effect = None
        self.plan.return_value = [{"policy": "abstain"}]
        self.solvers.sketch.return_value = {"a": goals("child")}
        self.solvers.tier0.side_effect = [[], ["child"]]
        result = self.run_batch(goals("a"))
        self.assertEqual(result.certified, {"a": "R2"})
        self.solvers.arm_c0.assert_not_called()
        self.health.assert_called_once()
        self.solvers.saved_state.assert_called_once()
        self.solvers.escalate_r3.assert_not_called()

    def test_partial_sketch_stays_open(self):
        self.solvers.sketch.return_value = {"a": goals("x", "y")}
        self.solvers.tier0.side_effect = [[], ["x"]]
        result = self.run_batch(goals("a"), max_waves=1)
        self.assertEqual(result.unsolved, ("a",))
        self.assertEqual(result.subgoal_certified, {"x": "R0"})
        self.solvers.sketch.assert_called_once()

    def test_invalid_cost(self):
        for bad in (0, -1, 10**400, True, "1", float("nan"), float("inf"), None):
            self.solvers.arm_c0.return_value = (["a"], bad)
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                self.run_batch(goals("a"))
        self.solvers.sketch.assert_not_called()

    def test_out_of_batch_solves(self):
        for solver in (self.solvers.tier0, self.solvers.saved_state, self.solvers.arm_c0):
            for bad in (["x"], ["a", "a"], "a", None):
                solver.side_effect = [(bad, .1) if solver is self.solvers.arm_c0 else bad]
                with self.subTest(bad=bad), self.assertRaises(ValueError):
                    self.run_batch(goals("a"))
            solver.side_effect = None
        self.solvers.tier0.return_value = ["a"]
        self.solvers.saved_state.return_value = ["a"]
        with self.assertRaises(ValueError):
            self.run_batch(goals("a", "b"))

    def test_invalid_certified_r2_ids(self):
        self.solvers.tier0.return_value = ["b"]
        for bad in (["b"], ["unknown"], ["a", "a"], "a", None, {"a": True}):
            self.solvers.sketch.return_value = ladder.CertifiedR2(bad)
            with self.subTest(ids=bad), self.assertRaises(ValueError):
                self.run_batch(goals("a", "b"))

    def test_invalid_sketch_never_descends(self):
        for sketches in (None, {"unknown": goals("x")}, {"a": goals("a")},
                         {"a": goals(" ")}, {"a": goals("x"), "b": goals("x")},
                         {"a": [ladder.Goal("x", "", "repair", "mo")]}, {"a": ["bad"]}, {"a": None}):
            self.solvers.sketch.return_value = sketches
            with self.subTest(sketches=sketches), self.assertRaises(ValueError):
                self.run_batch(goals("a", "b"), max_waves=1)
            self.solvers.tier0.assert_called_once_with(goals("a", "b"))
            self.solvers.tier0.reset_mock()

    def test_direct_cli_candidates(self):
        rows = [{"task_id": "p", "verdict": "proof", "candidate": "trivial"},
                {"task_id": "d", "verdict": "disproof", "candidate": "h"}]
        runner = Mock(return_value=subprocess.CompletedProcess([], 0, json.dumps(rows)))
        certify = Mock(side_effect=[{"ok": True, "axioms": ["propext"]},
                                    {"ok": True, "axioms": (), "verdict": "disproof"}])
        adapter = ladder.make_headless_cli_r2_adapter(runner=runner, certify=certify, timeout_s=3)
        self.solvers = replace(self.solvers, sketch=adapter, escalate_r3=Mock(return_value=[]))
        self.solvers.tier0.return_value = ["done"]
        batch = goals("done", "p", "d", "open")
        result = self.run_batch(batch, max_waves=1)
        self.assertEqual(result.certified, {"done": "R0", "p": "R2", "d": "R2"})
        self.assertEqual(result.unsolved, ("open",))
        self.solvers.tier0.assert_called_once_with(batch)
        self.solvers.saved_state.assert_called_once()
        self.solvers.escalate_r3.assert_called_once_with(goals("open"))
        prompt = runner.call_args.kwargs["input"]
        self.assertEqual(json.loads(prompt)["goals"], [asdict(g) for g in batch[1:]])
        runner.assert_called_once_with(("codex", "exec", "-s", "workspace-write"),
                                       input=prompt, text=True, capture_output=True,
                                       timeout=3, check=False)
        self.assertEqual(certify.call_args_list, [call(goal("p"), "proof", "trivial"),
                                                  call(goal("d"), "disproof", "h")])


class HeadlessTests(unittest.TestCase):
    def setUp(self):
        self.runner = Mock()
        self.certify = Mock()
        self.adapter = ladder.make_headless_cli_r2_adapter(runner=self.runner, certify=self.certify)
        self.row = {"task_id": "a", "verdict": "proof", "candidate": "trivial"}

    def test_bad_configuration(self):
        for bad in (None, "fn"):
            with self.subTest(certify=bad), self.assertRaises(ValueError):
                ladder.make_headless_cli_r2_adapter(certify=bad)
        for bad in (None, 123):
            with self.subTest(runner=bad), self.assertRaises(ValueError):
                ladder.make_headless_cli_r2_adapter(certify=self.certify, runner=bad)
        for bad in (None, (), "codex", ("",), ("codex", "  "), ("codex", 1),
                    ("codex", "--full-auto"), ("codex", "--full-auto=true")):
            with self.subTest(command=bad), self.assertRaises(ValueError):
                ladder.make_headless_cli_r2_adapter(command=bad, certify=self.certify)
        for bad in (0, -1, True, "1", None, float("nan"), float("inf"), 10**400):
            with self.subTest(timeout=bad), self.assertRaises(ValueError):
                ladder.make_headless_cli_r2_adapter(timeout_s=bad, certify=self.certify)

    def test_empty_batch(self):
        self.assertEqual(self.adapter(()), ladder.CertifiedR2(()))
        self.runner.assert_not_called()
        self.certify.assert_not_called()

    def test_cli_abstention(self):
        self.runner.return_value = subprocess.CompletedProcess([], 0, "[]")
        self.assertEqual(self.adapter(goals("a")), ladder.CertifiedR2(()))
        self.certify.assert_not_called()

    def test_execution_failure(self):
        for bad in (OSError(), subprocess.TimeoutExpired("codex", 1), None, object(),
                    Mock(spec=["returncode"], returncode=0),
                    subprocess.CompletedProcess([], False, json.dumps([self.row])),
                    subprocess.CompletedProcess([], None, json.dumps([self.row])),
                    subprocess.CompletedProcess([], 1, json.dumps([self.row]))):
            self.runner.side_effect = [bad]
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                self.adapter(goals("a"))
        self.certify.assert_not_called()

    def test_nonstandard_json_constants(self):
        for token in ("NaN", "Infinity", "-Infinity"):
            self.runner.return_value = subprocess.CompletedProcess([], 0, f"[{token}]")
            with self.subTest(token=token), self.assertRaisesRegex(ValueError, "invalid headless CLI JSON"):
                self.adapter(goals("a"))
        self.certify.assert_not_called()

    def test_bad_stdout(self):
        valid = json.dumps([self.row])
        for bad in (None, "", "bad", "{}", "null", "[1e999]",
                    valid + " " * (1 << 20), '[{"task_id":"b","task_id":"a",'
                    '"candidate":"t","verdict":"proof"}]', json.dumps([self.row, self.row]),
                    json.dumps([self.row, dict(self.row, task_id="other")]),
                    json.dumps([dict(self.row, ok=True)]), json.dumps([dict(self.row, verdict="")]),
                    json.dumps([dict(self.row, candidate=" ")]), '[{"task_id":"a"}]'):
            self.runner.return_value = subprocess.CompletedProcess([], 0, bad)
            with self.subTest(stdout=str(bad)[:80]), self.assertRaises(ValueError):
                self.adapter(goals("a"))
        self.certify.assert_not_called()

    def test_strict_certification(self):
        for axioms in ([], ("Classical.choice",), ["propext", "Quot.sound"]):
            self.assertTrue(ladder.validate_certify_result({"ok": True, "axioms": axioms}))
        invalid = [None, [], {}, {"ok": True}, {"axioms": []},
                   {"ok": True, "axioms": [], "verdict": None}]
        invalid.extend({"ok": value, "axioms": []} for value in (False, 1, "true"))
        invalid.extend({"ok": True, "axioms": value} for value in (
            None, "propext", {}, [""], [None], [{}], ["sorryAx"], ["Lean.ofReduceBool"],
            ["propext", "custom"]))
        self.runner.return_value = subprocess.CompletedProcess([], 0, json.dumps([self.row]))
        for bad in invalid:
            with self.subTest(response=bad):
                self.assertFalse(ladder.validate_certify_result(bad))
                self.certify.return_value = bad
                with self.assertRaises(ValueError):
                    self.adapter(goals("a"))
        self.certify.return_value = {"ok": True, "axioms": [], "verdict": "disproof"}
        with self.assertRaises(ValueError):
            self.adapter(goals("a"))
