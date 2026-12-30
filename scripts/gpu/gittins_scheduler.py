"""Wave 8 pre-decode scheduling and immutable APC chat prefixes (Python 3.10+)."""

import json
import math
from pathlib import Path
import subprocess
import time


_BIN = Path.home() / ".local/bin"
ESCALATION_SCHED = _BIN / "escalation-sched"
PROOF_BENCH = _BIN / "proof-bench"
_D2 = {
    "s": "0.65", "q": "0.30", "alpha_t": "0.02", "alpha_f": "0.05",
    "beta_t": "0.01", "m": "0.0001", "c": "0.0001", "c_pos": "0.015",
    "y_star": "25.0",
}
APC_ROOT_ALIGN_MARKER = "\n-- [APC-ROOT-ALIGN:"


def _field(row, key):
    if not isinstance(row, dict) or not isinstance(row.get(key), str):
        raise ValueError(f"expected a row with string {key}")
    return row[key]


def calibrated_prior(row: dict) -> float:
    """Wave 8 W2-T4a structural solve probability."""
    cohort = _field(row, "cohort")
    family = _field(row, "family")
    if cohort not in ("repair", "coldstart") or not family.strip():
        raise ValueError("expected repair or coldstart and a nonempty family")
    z = 0.75 if cohort == "repair" else -1.65
    length = len(_field(row, "header_prefix"))
    if length < 400:
        z += 0.55
    elif length > 1500:
        z -= 0.75
    elif length > 900:
        z -= 0.35
    if family in ("sublemma", "oeis", "mo"):
        z += 0.30
    elif family in ("erdos", "opg", "formal-conjectures"):
        z -= 0.40
    return round(min(max(1 / (1 + math.exp(-z)), 0.02), 0.95), 4)


def estimate_goal_cost_wh(row: dict) -> float:
    return 0.004 + 0.000005 * len(_field(row, "header_prefix"))


def _number(value, name, *, allow_zero=False):
    if (type(value) not in (int, float) or not math.isfinite(value)
            or value < 0 or (value == 0 and not allow_zero)):
        raise ValueError(f"invalid {name}")
    return value


def _positive_int(value, name):
    if type(value) is not int or value < 1:
        raise ValueError(f"expected positive integer {name}")


def _invalid_constant(token):
    raise ValueError(f"invalid JSON constant {token}")


def _call(argv, payload, timeout_s):
    """Propagate OS, timeout and exit errors. Reject malformed responses."""
    _number(timeout_s, "timeout_s")
    proc = subprocess.run(argv, input=json.dumps(payload, allow_nan=False),
                          encoding="utf-8", capture_output=True, check=True, timeout=timeout_s)
    response = json.loads(proc.stdout, parse_constant=_invalid_constant)
    if not isinstance(response, dict):
        raise ValueError(f"{argv[0]} returned a non-object")
    return response


def run_escalation_d2_batch(priors, *, binary=ESCALATION_SCHED,
                            spec_overrides=None, timeout_s=30.0) -> list[dict]:
    if not isinstance(priors, (list, tuple)) or not priors:
        raise ValueError("expected nonempty priors")
    spec = _D2.copy()
    if spec_overrides is not None:
        if not isinstance(spec_overrides, dict) or "priors" in spec_overrides:
            raise ValueError("expected D2 options without priors")
        spec.update(spec_overrides)
    for p in priors:
        if _number(p, "prior", allow_zero=True) > 1:
            raise ValueError("prior exceeds one")
    spec["priors"] = [f"{p:.4f}" for p in priors]
    results = _call([binary, "d2"], spec, timeout_s).get("results")
    if not isinstance(results, list) or len(results) != len(priors):
        raise ValueError("expected one D2 result per prior")
    for result in results:
        if not _field(result, "policy").strip():
            raise ValueError("empty D2 policy")
    return results


_POINT_KEYS = frozenset({"budget_b", "solves_s", "cost_wh"})


def _validate_points(points) -> list[dict]:
    if not isinstance(points, list) or not points:
        raise ValueError("expected nonempty list of points")
    previous_budget = 0
    previous_cost = 0.0
    sanitized = []
    for point in points:
        if not isinstance(point, dict) or set(point) != _POINT_KEYS:
            raise ValueError("expected point with exact keys budget_b, solves_s, cost_wh")
        budget, solves = point["budget_b"], point["solves_s"]
        if type(budget) is not int or budget <= previous_budget:
            raise ValueError("budget_b must be positive and strictly increasing")
        if type(solves) is not int or solves < 0:
            raise ValueError("expected nonnegative integer solves_s")
        cost = _number(point["cost_wh"], "cost_wh")
        if cost <= previous_cost:
            raise ValueError("cost_wh must be positive and strictly increasing")
        previous_budget = budget
        previous_cost = cost
        sanitized.append({"budget_b": budget, "solves_s": solves, "cost_wh": cost})
    return sanitized


def run_proof_bench_stop(points, *, binary=PROOF_BENCH, shadow_yield=None,
                         timeout_s=30.0) -> dict:
    payload = {"points": _validate_points(points)}
    if shadow_yield is not None:
        _number(shadow_yield, "shadow_yield")
        payload["shadow_yield"] = shadow_yield
    decision = _call([binary, "stop", "-in", "-"], payload, timeout_s)
    for key in ("gittins_stop_b", "best_yield_b"):
        _positive_int(decision.get(key), key)
    return decision


def plan_gittins_schedule(rows, *, escalation_bin=ESCALATION_SCHED, d2_spec=None,
                          timeout_s=30.0):
    """Keep priors and policies in input order. Only active_rows is ranked."""
    rows = list(rows)
    priors = [calibrated_prior(row) for row in rows]
    start = time.monotonic()
    results = run_escalation_d2_batch(priors, binary=escalation_bin,
                                      spec_overrides=d2_spec, timeout_s=timeout_s)
    elapsed = (time.monotonic() - start) * 1000
    active = [i for i, result in enumerate(results) if result["policy"] != "abstain"]
    active.sort(key=lambda i: (-priors[i] / estimate_goal_cost_wh(rows[i]),
                               _field(rows[i], "task_id") if "task_id" in rows[i] else "", i))
    return dict(active_rows=[rows[i] for i in active], abstained_count=len(rows) - len(active),
                priors=priors, d2_results=results, d2_ms=elapsed)


def should_stop_after_wave(budget_points, current_wave_b, *, proof_bench_bin=PROOF_BENCH,
                           shadow_yield=None, timeout_s=30.0) -> tuple[bool, dict | None]:
    if not isinstance(budget_points, list):
        raise ValueError("expected list of budget_points")
    _positive_int(current_wave_b, "current_wave_b")
    _number(timeout_s, "timeout_s")
    if shadow_yield is not None:
        _number(shadow_yield, "shadow_yield")
    if not budget_points:
        return False, None
    sanitized = _validate_points(budget_points)
    if len(sanitized) < 2:
        return False, None
    decision = run_proof_bench_stop(sanitized, binary=proof_bench_bin,
                                    shadow_yield=shadow_yield, timeout_s=timeout_s)
    return decision["gittins_stop_b"] <= current_wave_b, decision


def run_gittins_waves(rows, evaluate_wave, *, max_waves=4, escalation_bin=ESCALATION_SCHED,
                      proof_bench_bin=PROOF_BENCH, d2_spec=None, shadow_yield=None,
                      timeout_s=30.0):
    """evaluate_wave(zero_based_index, remaining_rows) returns (newly_solved_ids, wave_wh)."""
    _positive_int(max_waves, "max_waves")
    if shadow_yield is not None:
        _number(shadow_yield, "shadow_yield")
    plan = plan_gittins_schedule(rows, escalation_bin=escalation_bin,
                                 d2_spec=d2_spec, timeout_s=timeout_s)
    active = plan["active_rows"]
    pending = {_field(row, "task_id") for row in active}
    if len(pending) != len(active) or any(not key.strip() for key in pending):
        raise ValueError("active task IDs must be unique and nonempty")
    points = []
    solved = set()
    total = 0.0
    decision = None
    for idx in range(max_waves):
        if not pending:
            break
        remaining = [row for row in active if row["task_id"] in pending]
        ids, wh = evaluate_wave(idx, remaining)
        if isinstance(ids, (str, bytes, dict)):
            raise ValueError("expected a collection of solved IDs")
        new = set(ids)
        if not new <= pending:
            raise ValueError("solved ID outside remaining queue")
        pending -= new
        solved.update(new)
        total = _number(total + _number(wh, "wave_wh"), "cumulative Wh")
        points.append(dict(budget_b=idx + 1, solves_s=len(solved), cost_wh=total))
        stop, decision = should_stop_after_wave(points, idx + 1, proof_bench_bin=proof_bench_bin,
                                                shadow_yield=shadow_yield, timeout_s=timeout_s)
        if stop:
            break
    return dict(plan, solved_ids=sorted(solved), budget_points=points, stop_decision=decision)


def format_apc_aligned_root_prefix(prompt: str, *, block_bytes: int = 64) -> str:
    """Align UTF-8 bytes as a proxy for 16 tokens per block."""
    if not isinstance(prompt, str):
        raise ValueError("expected string prompt")
    _positive_int(block_bytes, "block_bytes")
    prefix = prompt + APC_ROOT_ALIGN_MARKER
    pad = -(len(prefix.encode("utf-8")) + 2) % block_bytes
    return prefix + "=" * pad + "]\n"


def build_apc_turn_messages(system_prompt: str, root_prompt: str, *, diag_delta: str | None = None,
                            failed_body: str = "  sorry", block_bytes: int = 64,
                            max_delta_chars: int = 240) -> list[dict[str, str]]:
    if not isinstance(system_prompt, str) or not isinstance(failed_body, str):
        raise ValueError("expected string system prompt and failed body")
    _positive_int(max_delta_chars, "max_delta_chars")
    root = format_apc_aligned_root_prefix(root_prompt, block_bytes=block_bytes)
    messages = [{"role": "system", "content": system_prompt}, {"role": "user", "content": root}]
    if diag_delta is not None:
        if not isinstance(diag_delta, str):
            raise ValueError("expected string diagnostic")
        messages.extend([
            {"role": "assistant", "content": failed_body},
            {"role": "user", "content": "Diagnostic delta (fix only this error):\n"
             + diag_delta[:max_delta_chars]},
        ])
    return messages
