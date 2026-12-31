"""Exercise the real scheduler with offline oracle, solver and CLI doubles."""

import unittest
from unittest.mock import Mock, call, patch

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
        s = self.solvers
        s.tier0.side_effect = [["a"], ["p1"]]
        s.saved_state.side_effect = [["b"], ["p2"]]
        s.arm_c0.side_effect = [(["c"], .5), (["p3"], .2)]
        s.sketch.return_value = {"p": goals("p1", "p2", "p3"), "q": goals("q1"), "r": ()}
        result = self.run_batch(goals("a", "b", "c", "p", "q", "r", "u"), max_waves=1)
        self.assertEqual(result.certified, {"a": "R0", "b": "R0.5", "c": "R1", "p": "R2"})
        self.assertEqual(result.unsolved, ("q", "r", "u"))
        self.assertEqual(result.subgoal_certified, {"p1": "R0", "p2": "R0.5", "p3": "R1"})
        self.assertEqual(s.tier0.call_args_list[1], call(goals("p1", "p2", "p3", "q1")))
        self.assertEqual(s.saved_state.call_args_list[0],
                         call(goals("b", "c", "p", "q", "r", "u"), ("simp", "omega")))
        self.assertEqual(s.arm_c0.call_args_list, [call(0, goals("c", "p", "q", "r", "u")),
                                                  call(0, goals("p3", "q1"))])
        s.sketch.assert_called_once_with(goals("p", "q", "r", "u"))
        self.assertEqual(self.health.call_count, 2)
        self.assertEqual([x["budget_points"][0]["cost_wh"] for x in result.schedules], [.5, .2])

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

    def test_descent_preflight_failure(self):
        self.health.side_effect = [self.health.return_value, ladder.preflight.PreflightError("down")]
        self.solvers.sketch.return_value = {"a": goals("b")}
        with self.assertRaises(ladder.preflight.PreflightError):
            self.run_batch(goals("a"), max_waves=1)
        self.solvers.arm_c0.assert_called_once_with(0, goals("a"))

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
        self.plan.side_effect = None
        self.plan.return_value = [{"policy": "abstain"}]
        self.solvers.sketch.return_value = {"a": goals("child")}
        self.solvers.tier0.side_effect = [[], ["child"]]
        result = self.run_batch(goals("a"))
        self.assertEqual(result.certified, {"a": "R2"})
        self.solvers.arm_c0.assert_not_called()
        self.health.assert_called_once()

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

    def test_invalid_sketch_never_descends(self):
        for sketches in (None, {"unknown": goals("x")}, {"a": goals("a")},
                         {"a": goals(" ")}, {"a": goals("x"), "b": goals("x")},
                         {"a": [ladder.Goal("x", "", "repair", "mo")]}, {"a": ["bad"]}, {"a": None}):
            self.solvers.sketch.return_value = sketches
            with self.subTest(sketches=sketches), self.assertRaises(ValueError):
                self.run_batch(goals("a", "b"), max_waves=1)
            self.solvers.tier0.assert_called_once_with(goals("a", "b"))
            self.solvers.tier0.reset_mock()
