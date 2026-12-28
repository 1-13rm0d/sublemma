# escalation-sched

Run from `tools/` with Go 1.24 or later. Each command writes one JSON result
to stdout and reports errors on stderr with nonzero status.

```text
go run ./escalation-sched weitzman [--in FILE]
go run ./escalation-sched simulate [--in FILE]
go run ./escalation-sched luby [--in FILE]
go run ./escalation-sched luby (--step I | --steps N) [--unit U] [--budget B]
```

JSON input defaults to stdin (`--in -`). Use either flags for schedule
parameters or one JSON document, up to 16 MiB. Keys are case sensitive.
Unknown or duplicate keys, nulls and trailing data fail. Rational fields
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
