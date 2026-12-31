"""Batched proof ladder. Adapters return only certified solves and checked sketches."""

from collections.abc import Callable, Collection, Mapping, Sequence
from dataclasses import asdict, dataclass
import json
import math
import re
import subprocess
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


STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
_MAX_STDOUT_BYTES = 1 << 20

R1_COT_MIN_MAX_TOKENS = 2048
R1_SMOKE_MAX_TRUNCATION_RATE = 0.5
R1_SMOKE_MIN_APC_HIT_RATE = 0.5
R1_SMOKE_MIN_RESULTS = 2
R1_SMOKE_MAX_RESULTS = 4


@dataclass(frozen=True)
class R1BurstConfig:
    max_tokens: int = R1_COT_MIN_MAX_TOKENS
    apc_root_prefix: bool = True
    allow_short_completion: bool = False
    prefill_by: bool = False
    block_bytes: int = 64


@dataclass(frozen=True)
class CertifiedR2:
    ids: Solved


@dataclass(frozen=True)
class Solvers:
    tier0: Callable[[Batch], Solved]
    saved_state: Callable[[Batch, tuple[str, ...]], Solved]
    arm_c0: Callable[[int, Batch], tuple[Solved, float]]
    # Only submit checked decompositions. Omit parents with no valid sketch.
    sketch: Callable[[Batch], Mapping[str, Sequence[Goal]] | CertifiedR2]
    escalate_r3: Callable[[Batch], Solved] | None = None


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


def validate_certify_result(payload) -> bool:
    """Accept only a successful /certify response with standard axioms."""
    if not isinstance(payload, dict) or payload.get("ok") is not True:
        return False
    axioms = payload.get("axioms")
    return (isinstance(axioms, (list, tuple))
            and all(isinstance(a, str) and a in STANDARD_AXIOMS for a in axioms)
            and payload.get("verdict", "proof") in ("proof", "disproof"))


def _unique_object(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate JSON key")
    return obj


def _reject_constant(token):
    raise ValueError(f"invalid JSON constant {token!r}")


def make_headless_cli_r2_adapter(*, certify: Callable[[Goal, str, str], dict],
                                 command=("codex", "exec", "-s", "workspace-write"),
                                 timeout_s=120, runner=subprocess.run):
    """Verify direct candidates via certify(goal, verdict, candidate). Errors abort the batch."""
    if not callable(certify) or not callable(runner):
        raise ValueError("expected callable certify and runner")
    if (not isinstance(command, (tuple, list)) or not command
            or any(not isinstance(t, str) or not t.strip() or "--full-auto" in t
                   or "\x00" in t for t in command)):
        raise ValueError("expected nonempty command tokens without --full-auto")
    command = tuple(command)
    if type(timeout_s) not in (int, float) or not 0 < timeout_s <= sys.float_info.max:
        raise ValueError("expected finite positive timeout_s")

    def sketch(batch: Batch) -> CertifiedR2:
        pending = _index(batch)
        if not pending:
            return CertifiedR2(())
        prompt = json.dumps({
            "instructions": "Return only a JSON array of objects with task_id, verdict "
                            "(proof or disproof) and candidate (Lean term). Omit unsolved goals.",
            "goals": [asdict(goal) for goal in batch],
        })
        try:
            result = runner(command, input=prompt, text=True, capture_output=True,
                            timeout=timeout_s, check=False)
        except (subprocess.TimeoutExpired, OSError, UnicodeError, OverflowError) as exc:
            raise ValueError("headless CLI execution failed") from exc
        returncode = getattr(result, "returncode", None)
        if type(returncode) is not int or returncode != 0:
            raise ValueError(f"headless CLI exited with status {returncode!r}")
        stdout = getattr(result, "stdout", None)
        if (not isinstance(stdout, str) or len(stdout) > _MAX_STDOUT_BYTES
                or len(stdout.encode("utf-8")) > _MAX_STDOUT_BYTES):
            raise ValueError("invalid or oversized headless CLI output")
        try:
            rows = json.loads(stdout, object_pairs_hook=_unique_object, parse_constant=_reject_constant)
        except (ValueError, RecursionError) as exc:
            raise ValueError("invalid headless CLI JSON") from exc
        if not isinstance(rows, list) or any(
                not isinstance(row, dict) or row.keys() != {"task_id", "verdict", "candidate"}
                or row["verdict"] not in ("proof", "disproof")
                or not isinstance(row["candidate"], str) or not row["candidate"].strip()
                for row in rows):
            raise ValueError("invalid headless CLI candidates")
        ids = _checked_ids([row["task_id"] for row in rows], pending)
        for row in rows:
            goal = pending[row["task_id"]]
            verdict = row["verdict"]
            response = certify(goal, verdict, row["candidate"])
            if (not validate_certify_result(response)
                    or response.get("verdict", verdict) != verdict):
                raise ValueError(f"/certify rejected {goal.task_id}")
        return CertifiedR2(ids)

    return sketch


def validate_r1_burst_config(config: R1BurstConfig) -> R1BurstConfig:
    """Enforce CoT max_tokens floor and 16-tok block-aligned APC root prefix for R1 Arm C0."""
    if not isinstance(config, R1BurstConfig):
        raise ValueError("expected R1BurstConfig")
    for name in ("apc_root_prefix", "allow_short_completion", "prefill_by"):
        if type(getattr(config, name)) is not bool:
            raise ValueError(f"{name} must be a bool")
    for name in ("max_tokens", "block_bytes"):
        value = getattr(config, name)
        if type(value) is not int or value < 1:
            raise ValueError(f"{name} must be a positive integer")
    if not config.apc_root_prefix:
        raise ValueError(
            "R1 Arm C0 requires a 16-tok block-aligned APC root prefix "
            "(format_apc_aligned_root_prefix)"
        )
    if (config.max_tokens < R1_COT_MIN_MAX_TOKENS
            and not (config.allow_short_completion or config.prefill_by)):
        raise ValueError(
            f"R1 Arm C0 Goedel-Prover-V2-8B CoT requires max_tokens >= {R1_COT_MIN_MAX_TOKENS} "
            "unless allow_short_completion=True or prefill_by=True"
        )
    return config


def format_r1_root_prefix(prompt: str, *, config: R1BurstConfig | None = None) -> str:
    """Apply 16-tok block-aligned APC root prefix for R1 Arm C0."""
    cfg = validate_r1_burst_config(R1BurstConfig() if config is None else config)
    return gittins_scheduler.format_apc_aligned_root_prefix(prompt, block_bytes=cfg.block_bytes)


def check_r1_burst_smoke(
    results: Sequence[Mapping[str, object]],
    *,
    apc_hit_rate: float,
    max_truncation_rate: float = R1_SMOKE_MAX_TRUNCATION_RATE,
    min_apc_hit_rate: float = R1_SMOKE_MIN_APC_HIT_RATE,
    min_results: int = R1_SMOKE_MIN_RESULTS,
    max_results: int = R1_SMOKE_MAX_RESULTS,
) -> dict[str, object]:
    """Fail closed if the first 2-4 decoded R1 smoke results truncate or lose APC."""
    for name, value in (("min_results", min_results), ("max_results", max_results)):
        if type(value) is not int or value < 1:
            raise ValueError(f"{name} must be a positive integer")
    if min_results > max_results:
        raise ValueError("min_results must be <= max_results")
    if (not isinstance(results, Sequence) or isinstance(results, (str, bytes))
            or not min_results <= len(results) <= max_results):
        raise ValueError(f"expected {min_results}-{max_results} R1 smoke results")

    def _unit_float(val, label):
        if type(val) not in (int, float):
            raise ValueError(f"{label} must be a finite number in [0, 1]")
        try:
            fval = float(val)
        except OverflowError as exc:
            raise ValueError(f"{label} must be a finite number in [0, 1]") from exc
        if not math.isfinite(fval) or not 0.0 <= fval <= 1.0:
            raise ValueError(f"{label} must be a finite number in [0, 1]")
        return fval

    apc_rate = _unit_float(apc_hit_rate, "apc_hit_rate")
    trunc_limit = _unit_float(max_truncation_rate, "max_truncation_rate")
    apc_limit = _unit_float(min_apc_hit_rate, "min_apc_hit_rate")

    truncated = 0
    for row in results:
        if not isinstance(row, Mapping):
            raise ValueError("expected mapping entries in R1 smoke results")
        reason = row.get("finish_reason")
        if not isinstance(reason, str) or not reason.strip():
            raise ValueError("R1 smoke result missing nonempty finish_reason")
        if reason.strip() == "length":
            truncated += 1

    truncation_rate = truncated / len(results)
    if truncation_rate > trunc_limit:
        raise ValueError(
            f"R1 smoke abort: finish_reason=='length' rate {truncation_rate:.3f} "
            f"> {trunc_limit:.3f} ({truncated}/{len(results)})"
        )
    if apc_rate < apc_limit:
        raise ValueError(
            f"R1 smoke abort: apc_hit_rate {apc_rate:.3f} < {apc_limit:.3f}"
        )
    return {
        "ok": True,
        "count": len(results),
        "truncated": truncated,
        "truncation_rate": truncation_rate,
        "apc_hit_rate": apc_rate,
    }


def run_ladder(goals: Sequence[Goal], solvers: Solvers, *, closers: Sequence[str],
               max_waves: int = 4, vllm_url: str = "http://127.0.0.1:8081",
               lean_worker_url: str = "http://127.0.0.1:18787",
               r1_config: R1BurstConfig | None = None) -> Result:
    """Run R1 only on roots. Pool checked sketch leaves for one cheap descent."""
    validate_r1_burst_config(R1BurstConfig() if r1_config is None else r1_config)
    if type(max_waves) is not int or max_waves < 1:
        raise ValueError("max_waves must be a positive integer")
    if (not isinstance(closers, (list, tuple)) or not closers
            or any(not isinstance(c, str) or not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", c)
                   or c.casefold() == "field_simp" for c in closers)):
        raise ValueError("expected simple R0.5 closer names excluding field_simp")
    closers = tuple(closers)
    roots = _index(goals)
    schedules = []

    def record(pending, certified, ids, rung):
        for key in _checked_ids(ids, pending):
            certified[key] = rung
            del pending[key]

    def cheap_pass(batch):
        pending = batch.copy()
        certified = {}
        if pending:
            record(pending, certified, solvers.tier0(tuple(pending.values())), "R0")
        if pending:
            ids = solvers.saved_state(tuple(pending.values()), closers)
            record(pending, certified, ids, "R0.5")
        return certified, pending

    certified, remaining = cheap_pass(roots)
    if remaining:
        health = preflight.run_oracle_preflight(vllm_url, lean_worker_url)
        if (not isinstance(health, dict)
                or any(not isinstance(health.get(name), dict)
                       or health[name].get("ok") is not True for name in ("vllm", "lean_worker"))
                or health["lean_worker"].get("ready") is not True):
            raise preflight.PreflightError("oracle preflight failed")

        def evaluate(index, rows):
            wave = tuple(remaining[row["task_id"]] for row in rows)
            ids, wh = solvers.arm_c0(index, wave)
            if type(wh) not in (int, float) or not 0 < wh <= sys.float_info.max:
                raise ValueError("expected finite positive wave cost in Wh")
            return _checked_ids(ids, {goal.task_id for goal in wave}), wh

        schedule = gittins_scheduler.run_gittins_waves(
            [asdict(goal) for goal in remaining.values()], evaluate, max_waves=max_waves)
        record(remaining, certified, schedule["solved_ids"], "R1")
        schedules.append(schedule)
    subgoal_certified = {}
    if remaining:
        sketches = solvers.sketch(tuple(remaining.values()))
        if isinstance(sketches, CertifiedR2):
            record(remaining, certified, sketches.ids, "R2")
            sketches = {}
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
            subgoal_certified, _ = cheap_pass(pooled)
            for parent, group in children.items():
                if all(goal.task_id in subgoal_certified for goal in group):
                    record(remaining, certified, (parent,), "R2")

    if remaining and solvers.escalate_r3 is not None:
        ids = solvers.escalate_r3(tuple(remaining.values()))
        record(remaining, certified, ids, "R3")

    return Result(certified, tuple(remaining),
                  subgoal_certified, tuple(schedules))
