# witness-harvester

Run from `tools/`. Each invocation reads one JSON object from stdin or
`-in path` (64 KiB, depth 8). Errors exit nonzero. No subprocess or server
is needed. Lean payloads are for separate replay.

## Disprove

```sh
echo '{"goal":"∀ (x y : Int), 0 ≤ y → 0 ≤ y + x"}' | go run ./witness-harvester disprove
```

Use a proposition with an optional single universal binder of up to three
distinct variables (lowercase letter with optional digit). Use Nat or ℕ
(grid 0…8), Int or ℤ (−6…8). Ground arithmetic defaults to Nat. The Unicode
aliases require the usual Mathlib notation for replay. Express assumptions
with →. Supported syntax includes spaces, parentheses, decimal numerals,
True, False, ¬ ∧ ∨ →, = ≠ < ≤ > ≥, + - * and Nat % ^. Nat subtraction
saturates at zero. Int supports unary minus and requires a variable in
binary subtraction to avoid ambiguous constant types. Expressions are
limited to 4096 bytes, 256 tokens and depth 32. Evaluated magnitudes
must be at most 10⁹ and exponents at most 64.

`refuted` includes the assignment and Lean example. A grid miss gives
`no_counterexample` and says nothing about points outside the grid.

## Strengthen

```sh
echo '{"family":"transition_sys","init":[0,0],"step_x":"x + 1","step_y":"y + x","safe":"0 ≤ y","candidates":["0 ≤ y ∧ 0 ≤ x"]}' | go run ./witness-harvester cegar-strengthen
```

Supply an integer state [x,y] and two simultaneous affine updates. Use
conjunctions of affine comparisons for safety and candidates. At most 16
candidates and 16 inequalities per predicate (equality counts twice).
Coefficients and constants through normalization must fit ±10000.
Omit candidates to try family-specific guards in order. The following
examples show how to encode each family in the shared state format.

| family | init | step_x | step_y | safe | interpretation |
|---|---|---|---|---|---|
| transition_sys | [0,0] | x + 1 | y + x | y ≥ 0 | running total |
| tail_sum | [2,0] | 2 * x - 2 | y + 1 | x > 0 | gap below 1 after y terms of 1/2 + 1/4 + … scaled by 2^(y+1) |
| accumulator | [0,1] | y - 1 | x + 1 | x = 0 | alternating offsets |
| paired_rec | [0,1] | y | x + y | x ≥ 0 | consecutive Fibonacci values |
| prod_bound | [2,1] | x + y | y + 1 | x ≥ 2 | coupled lower bound |

The spec defines the mathematical model. Translate sums, accumulators
and coupled sequences into these coordinates before calling. The tool
does not parse Lean declarations or establish equivalence to the source
recursion.

An unsafe initial state or first three successors gives `unsafe`.
A grid miss in [−6,8]² gives `no_counterexample`. Otherwise the output
includes the failing step and reachable trace. A candidate must exclude
the witness, hold throughout the trace, imply safety and be preserved by
the step. The last two checks use exact nonnegative combinations of at
most two inequalities per conclusion. This sufficient test may miss valid
integer invariants. A miss gives `not_strengthened`. A hit gives
`strengthened` with a Lean predicate, suggested tactic and replay examples for the linear
obligations after unfolding the step.
