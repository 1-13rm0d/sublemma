"""Batched proof ladder. Adapters return only certified solves and checked sketches."""

from collections.abc import Callable, Collection, Mapping, Sequence
from dataclasses import asdict, dataclass
import re
import sys

if __package__:
    from . import gittins_scheduler, preflight
else:
    import gittins_scheduler
    import preflight


@dataclass(frozen=True)
class Goal:
    task_id: str
    header_prefix: str
    cohort: str
    family: str


Batch = tuple[Goal, ...]
Solved = Collection[str]


@dataclass(frozen=True)
class Solvers:
    tier0: Callable[[Batch], Solved]
    saved_state: Callable[[Batch, tuple[str, ...]], Solved]
    arm_c0: Callable[[int, Batch], tuple[Solved, float]]
    # Only submit checked decompositions. Omit parents with no valid sketch.
    sketch: Callable[[Batch], Mapping[str, Sequence[Goal]]]


@dataclass(frozen=True)
class Result:
    certified: dict[str, str]
    unsolved: tuple[str, ...]
    subgoal_certified: dict[str, str]
    schedules: tuple[dict, ...]


def _index(goals, reserved=()):
    indexed = {}
    for goal in goals:
        if (not isinstance(goal, Goal) or not isinstance(goal.task_id, str)
                or not goal.task_id.strip() or goal.task_id in indexed or goal.task_id in reserved):
            raise ValueError("expected unique nonempty task IDs")
        if not isinstance(goal.header_prefix, str) or not goal.header_prefix.strip():
            raise ValueError("expected a nonempty goal header")
        gittins_scheduler.calibrated_prior(asdict(goal))
        indexed[goal.task_id] = goal
    return indexed


def _checked_ids(ids, pending):
    if (not isinstance(ids, Collection) or isinstance(ids, (str, bytes, Mapping))
            or any(not isinstance(key, str) or key not in pending for key in ids)
            or len(set(ids)) != len(ids)):
        raise ValueError("expected unique solved IDs from the current batch")
    return tuple(ids)


def run_ladder(goals: Sequence[Goal], solvers: Solvers, *, closers: Sequence[str],
               max_waves: int = 4, vllm_url: str = "http://127.0.0.1:8081",
               lean_worker_url: str = "http://127.0.0.1:18787") -> Result:
    """Run one root batch and at most one pooled descent, each with its own R1 cap."""
    if type(max_waves) is not int or max_waves < 1:
        raise ValueError("max_waves must be a positive integer")
    if (not isinstance(closers, (list, tuple)) or not closers
            or any(not isinstance(c, str) or not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", c)
                   or c.casefold() == "field_simp" for c in closers)):
        raise ValueError("expected simple R0.5 closer names excluding field_simp")
    closers = tuple(closers)
    roots = _index(goals)
    schedules = []

    def descend(batch):
        pending = batch.copy()
        certified = {}

        def record(ids, rung):
            for key in _checked_ids(ids, pending):
                certified[key] = rung
                del pending[key]

        if pending:
            record(solvers.tier0(tuple(pending.values())), "R0")
        if pending:
            record(solvers.saved_state(tuple(pending.values()), closers), "R0.5")
        if pending:
            health = preflight.run_oracle_preflight(vllm_url, lean_worker_url)
            if (not isinstance(health, dict)
                    or any(not isinstance(health.get(name), dict)
                           or health[name].get("ok") is not True for name in ("vllm", "lean_worker"))
                    or health["lean_worker"].get("ready") is not True):
                raise preflight.PreflightError("oracle preflight failed")

            def evaluate(index, rows):
                wave = tuple(pending[row["task_id"]] for row in rows)
                ids, wh = solvers.arm_c0(index, wave)
                if type(wh) not in (int, float) or not 0 < wh <= sys.float_info.max:
                    raise ValueError("expected finite positive wave cost in Wh")
                return _checked_ids(ids, {goal.task_id for goal in wave}), wh

            schedule = gittins_scheduler.run_gittins_waves(
                [asdict(goal) for goal in pending.values()], evaluate, max_waves=max_waves)
            record(schedule["solved_ids"], "R1")
            schedules.append(schedule)
        return certified, pending

    certified, remaining = descend(roots)
    subgoal_certified = {}
    if remaining:
        sketches = solvers.sketch(tuple(remaining.values()))
        if not isinstance(sketches, Mapping) or not sketches.keys() <= remaining.keys():
            raise ValueError("expected sketches for remaining parents only")
        children = {}
        for parent, sketch in sketches.items():
            if not isinstance(sketch, (tuple, list)):
                raise ValueError("expected a sequence of subgoals")
            if sketch:
                children[parent] = tuple(sketch)
        if children:
            pooled = _index((goal for group in children.values() for goal in group), roots)
            subgoal_certified, _ = descend(pooled)
            for parent, group in children.items():
                if all(goal.task_id in subgoal_certified for goal in group):
                    certified[parent] = "R2"

    return Result(certified, tuple(key for key in roots if key not in certified),
                  subgoal_certified, tuple(schedules))
