# Chunked-Certificate Heartbeat Cap and 2-Level Hierarchical Band Stitching

## Mathematical shape

Verifying a large finite disjunction or universal quantification over a grid,
interval partition, or range of arithmetic witnesses
$$\forall z \in \mathcal{G},\; P(z)$$
in Lean 4 where each cell or sub-interval $z$ is discharged by a finite
executable checker (such as an interval box-splitting tree `BoxTree`, a scaled
integer Horner evaluator, or a prime-block sieve certificate), and naive flat
compilation hits two distinct kernel/elaborator walls:

1. **Per-declaration `isDefEq` heartbeat wall:** A single declaration packing
   too many sub-cells or box-tree leaves triggers the default `200,000`-heartbeat
   `isDefEq` / reduction timeout in the Lean elaborator.
2. **Flat-import resolution wall:** Stitching hundreds of leaf certificate
   modules into a single top-level file (`> 300` direct imports) stalls
   environment / `.olean` import resolution past typical `300s` verification
   timeouts.

## Non-origin consumer families

- Multidimensional dyadic interval-arithmetic enclosures (e.g., Quantum Max-Cut
  scalar-inequality certificates over 3D parameter grids)
- Explicit analytic number theory range verifications split into prime or
  residue blocks (e.g., Weak Goldbach / Richstein-style range checks, Chebyshev
  $\theta(x)$ block stitches)
- Large finite combinatorial case-splits where each leaf is certified by
  `decide +kernel` over integer/rational tables

## Method overview

### 1. Per-declaration heartbeat cap + automated timeout-straggler bisection

Keep every leaf certificate declaration strictly below an empirical complexity
budget so each leaf verifies in a fraction of a second with default heartbeats:

- **Leaf budget:** Cap each leaf declaration at **`≤ 900` X-parts** (grid cells
  / witness clauses) and **`≤ 130` `BoxTree` leaves** (or the equivalent
  AST-node ceiling for your checker).
- **Automated straggler bisection:** If any leaf module approaches or exceeds
  the heartbeat budget, automatically bisect its domain `[lo, hi)` at the
  midpoint `mid = (lo + hi) / 2` into two child leaf modules and emit a tiny
  parent stitch lemma (`~0.5s`) that joins them using a generic split
  combinator (such as `Sublemma.Data.IntervalBoxSplit.exists_splitQ` /
  `exists_splitR` / `exists_splitH`). Repeat recursively until every leaf
  clears the heartbeat cap cleanly with zero `maxHeartbeats` inflation.

### 2. 2-level hierarchical band stitching

Never import hundreds of leaf modules directly into the final theorem file.
Instead, organize imports into a balanced 2-level tree:

- **Level 1 (sub-bands):** Group leaf modules into contiguous sub-bands of
  **`≤ 80–160` imports per sub-band** (each sub-band proves the universal
  statement over its sub-range by a shallow `if`/`omega` dispatch table over
  the imported leaves).
- **Level 2 (top-level band stitch):** The top-level theorem imports only the
  **`12–19` sub-band modules** (well below the flat-import resolution wall) and
  dispatches on the coarse band index.

Because each sub-band exports a compact opaque theorem signature whose proof
term is never unfolded by the top-level file, import resolution and final
elaboration stay fast (`< 30s`) even when the underlying proof covers tens of
thousands of certified boxes.

### 3. Integer-Horner fast path (`pointTest = test` bridge)

When leaves evaluate a transcendental or rational lower/upper bound on a grid,
replace symbolic real-arithmetic replay inside each leaf with a `decide`-verifiable
fixed-point integer Horner evaluator (`Sublemma.Analysis.IntegerHorner.hornerLo`
/ `hornerHi`), and prove a single definitional equivalence bridge
(`guarded_test_eq_of_eval_eq`) once in the shared core module.

## Exact-verification invariants

- **Zero `sorry`, zero `native_decide`, standard axioms only:** Every leaf,
  sub-band, and top-level stitch must pass `#print axioms` with only
  `[propext, Classical.choice, Quot.sound]`.
- **Disjoint & exhaustive domain coverage:** Verify in the generator that the
  union of leaf intervals `[lo_k, hi_k)` exactly tiles the target domain with no
  gaps, and that every leaf's statement matches the exact signature expected by
  its parent sub-band.
- **Per-leaf heartbeat & wall-time logging:** Record leaf count, max leaves per
  declaration (`≤ 130`), max imports per sub-band (`≤ 160`), and top-level
  import count (`≤ 20`) during generation; fail closed if any straggler exceeds
  the cap instead of raising `maxHeartbeats`.
- **Negative control:** Mutate one leaf boundary by `±1` (leaving a 1-cell gap)
  and confirm the parent sub-band `omega` dispatch fails to elaborate.
