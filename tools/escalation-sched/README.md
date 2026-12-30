# escalation-sched

Run from `tools/` with Go 1.24 or later. Each command writes one JSON result
to stdout and reports errors on stderr with nonzero status.

```text
go run ./escalation-sched d2 [--in FILE]
go run ./escalation-sched weitzman [--in FILE]
go run ./escalation-sched ucb [-in FILE]
go run ./escalation-sched simulate [--in FILE]
go run ./escalation-sched luby [--in FILE]
go run ./escalation-sched luby (--step I | --steps N) [--unit U] [--budget B]
```

JSON input defaults to stdin (`--in -`). Use either flags for schedule
parameters or one JSON document, up to 16 MiB. Keys are case sensitive.
Unknown or duplicate keys, nulls and trailing data fail. Except in `ucb`, rational fields
accept JSON numbers or quoted signed base-ten integers, fractions with
positive integer denominators, and decimals with optional exponent.
Examples include `"3/4"`, `"-5"`, `0.25` and `"1e-3"`. Use digits on both
sides of a decimal point, at most four exponent digits and at most 1024
characters per rational. Rational results are reduced strings, including
integers. Counts and indices are JSON integers (signed 64-bit).
Each distribution must be nonempty with strictly positive rational
probabilities summing exactly to one. Repeated values are allowed and
their masses add, with separate entries counted toward simulation limits.

## Independent arms

```sh
go run ./escalation-sched simulate <<'JSON'
{
  "outside_option": 0,
  "arms": [
    {"id":"A","cost":1,"outcomes":[{"value":10,"prob":"1/2"},{"value":0,"prob":0.5}]},
    {"id":"B","cost":1,"outcomes":[{"value":5,"prob":1}]}
  ],
  "order": ["B","A"]
}
JSON
```

Use the same object without `order` for `weitzman`. Supply one or more arms
with unique nonblank string IDs, strictly positive costs and rational
outcome values. The optional outside option defaults to zero.

For each arm the scheduler sorts its m atoms descending and accumulates
tail mass P and first moment M. The candidate z = (M − cost)/P is valid
once the next value is at most z. This takes O(m log m) comparisons and
arithmetic operations. Positive cost gives a unique solution below the
maximum. The solver checks E[max(V − z, 0)] = cost exactly.

Both modes report `reservation_values`, `outside_option`, `order` (descending
z, then ascending ID), `skipped` (z ≤ outside option), and `stop_rule`.
Start with the outside option and retain the best realized value. Stop
when no eligible arms remain or the best reaches the highest remaining z.
The `capped_value` is E[max(outside option, maxᵢ min(Vᵢ,zᵢ))], computed
from the product of the capped cumulative distributions.

`simulate` enumerates outcome branches until stopping, subtracts each cost
on opening and checks `expected_utility` against `capped_value`. It allows
up to 256 eligible arms and 100000 joint outcomes. Optional `order` must
list each eligible ID once and may include skipped IDs once, which are
ignored. It uses the same stopping rule across all remaining arms. Above,
the optimal utility is 6 and `custom_utility` is 11/2.

## Universal restarts

```sh
go run ./escalation-sched luby --steps 7 --unit 1/3 --budget 4/3
echo '{"step":1024,"unit":"1/2"}' | go run ./escalation-sched luby
echo '{"steps":7,"runtime_dist":[{"steps":3,"prob":1}]}' | go run ./escalation-sched luby
echo '{"runtime_dist":[{"steps":1,"prob":"1/2"},{"steps":1000,"prob":"1/2"}],"cutoff":1000}' | go run ./escalation-sched simulate
```

For `luby`, supply exactly one of `step` (positive index) or `steps`
(prefix length 1–100000). Optional `unit` defaults to 1 and must be positive.
Optional nonnegative `budget` includes only complete terms whose cumulative
cost from index 1 fits, even for single-index queries. Each item in `terms`
contains `step`, unscaled `t`, `duration` = unit × t and `cumulative`.
Block k consists of two copies of block k−1 followed by 2^(k−1), starting
with an empty block 0. Its total is k × 2^(k−1) for k ≥ 1. The first example
returns durations 1/3, 1/3, 2/3.

Optional `runtime_dist` adds `analysis` to the JSON schedule. Alternatively
`simulate` takes just `runtime_dist` and optional positive integer `cutoff`,
returning the analysis directly. Runtime atoms have integer `steps` in
1–100000 and rational `prob`. Analysis uses independent fresh runs in
unscaled steps, over the full schedule regardless of display limits.

For cutoff c, `fixed_expected` is E[min(T,c)] / Pr(T ≤ c), or the string
`"infinity"` for zero success probability. Minimizing over support points
gives `l_star` and the smallest `optimal_cutoff` (the default comparison).
The last example has fixed expectation 1001/2 versus an optimum of 2.
For `luby_expected`, concatenating blocks adds the second expected cost
weighted by the first failure probability and multiplies failure
probabilities. The first cutoff covering the support guarantees success.
The bounds `bound_40` and `bound_192` are 40 L (log₂ L + 7) and
192 L (log₂ L + 5) for L = l_star. Powers of two give rational strings.
Other L give exact symbolic strings such as `120 * (log2(3) + 7)`.

## Cost-aware UCB routing

Run `ucb -in FILE` or `ucb --in FILE`. Omit the flag or use `-in -` for stdin.
The command replays a chronological history and proposes one action.

```sh
go run ./escalation-sched ucb <<'JSON'
{
  "budget_wh":"100",
  "arms":[
    {"id":"expensive","execution_wh":"9","verification_wh":"1"},
    {"id":"cheap","execution_wh":"1/2","verification_wh":"1/2"}
  ],
  "history":[{"id":"expensive","reward":"3/4"},{"id":"cheap","reward":"1/2"}]
}
JSON
```

All fields shown are required. Every rational must be a JSON string using
the grammar above. Supply at least two arms with unique IDs matching
`^[a-z][a-z0-9_]*$`. Each cost component must be nonnegative, their sum
cᵢ must be positive, and the budget must cover one pull of each arm.
Start with `"history":[]`. Append the selected ID and observed reward in
[0, 1] after each pull. Replay rejects any deviation from the proposed
sequence, including a pull the budget could not cover.

Pull each arm once in array order. Then at t = 1 + completed pulls, use
the largest index aᵢ + √(2 ln(t) / dᵢ), where aᵢ is the sample mean reward
divided by cᵢ and dᵢ is the pull count times cᵢ². For equal dᵢ, compare aᵢ
exactly and break ties in array order. Otherwise, enclose the logarithm
using power-of-two range reduction and a rational series with a geometric
tail bound. Round square roots outward on a binary grid. Double precision
from 64 through 4096 fractional bits until the winner strictly separates
from competitors with different dᵢ. Unresolved comparisons fail without
an action.

The example returns `{"action":"pull","id":"cheap","cost_wh":"1","remaining_wh":"89"}`.
The balance is measured before purchase. If the proposed cost exceeds it,
return `"stop"` with the same fields, even when a cheaper arm fits.

In the Frontier #9 example, keep both rewards constant. After initialization
every pull goes to the cheap arm. The final counts are (1, 90) with 0 Wh left.
Against the all-cheap reward of 50, loss is 50 − (3/4 + 90 × 1/2) = 17/4.
Cost-blind UCB1 pulls (9, 6), leaves 4 Wh unused and loses 161/4.

## D2 proof and refutation policies

```sh
go run ./escalation-sched d2 --in - <<'JSON'
{"p":"2/5","s":1,"q":"1/2","v_pos":10,"v_neg":0,"c_pos":5,"m":2,"b":0}
JSON
```

Here abstaining earns 0, proving earns −1 and refuting then proving earns
−3/2. The command compares all five policies, including abstention.

Supply a truth prior `p` or a nonempty `priors` array, plus completeness
`s` and refuter detection probability `q`. All probabilities lie in [0,1].
Supply both nonnegative rewards `v_pos`, `v_neg` or a positive Dinkelbach
yield `y_star` to set both rewards to its reciprocal. Supply `c_pos` for
both prover costs or both `c_pos_t` and `c_pos_f`. Screening cost `m`
and certification cost `c` default to zero. All costs are nonnegative.

Proof success S, detection D and false alarm A are order invariant.
D is disjoint from S and A. Conditional alarm rates `alpha_t` and
`alpha_f` default to zero and `alpha_f + q <= 1`. Set either a constant
unconditional `b` for the probability of A and proof failure, or its
truth-conditional counterpart `beta_t` in `[max(0, alpha_t-s), min(alpha_t, 1-s)]`.
Omitting both is allowed only when alpha_t is zero, giving beta_t zero.
Every requested prior must satisfy the exact Fréchet bounds below.

```text
d = (1-p) q
a = p alpha_t + (1-p) alpha_f
b = p beta_t + (1-p) alpha_f     (unless supplied directly)
p max(0, alpha_t-s) + (1-p) alpha_f <= b <= p min(alpha_t, 1-s) + (1-p) alpha_f

abstain            0
prove              P = p (s v_pos - c_pos_t) - (1-p) c_pos_f
refute             R = d v_neg - m - c (d+a)
refute_then_prove  R + P + d c_pos_f
prove_then_refute  P + d v_neg - (1-p s) m - c (d+b)
```

The command scales endpoint utilities to one integer denominator once per
input. Each result contains `p`, all five `utilities`, the first maximizing
`policy` in the order above and `tied_policies` listing every maximizer
(including a sole winner). Batch input returns a `results` array in input order.
