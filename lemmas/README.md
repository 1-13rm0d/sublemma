# Sublemma

Reusable Lean 4 lemmas built on Mathlib. From this directory, run
`lake exe cache get` and `lake build` with the pinned v4.35.0-rc2 toolchain.

Import the whole library with `import Sublemma`, or choose one module.

- `import Sublemma.Algebra.FlatBaseChange` provides `flat_baseChange_tor_iso`,
  `flat_baseChange_isFiniteLength_tensor_iff`, `annihilator_baseChange` and
  `supportDim_le_of_flat_local` in `Sublemma.Algebra`. The finite-length result
  assumes a flat local map whose extended maximal ideal is the maximal ideal.
- `import Sublemma.Algebra.OrthogonalDet` provides `orthogonal_det_scaled_ne_one`
  in `Sublemma.Algebra.OrthogonalDet`: over any commutative ring `R` and finite
  index type `n`, an orthogonal matrix (`Mᵀ * M = 1`) cannot satisfy `c * det M = 1`
  whenever `c² ≠ 1`.
- `import Sublemma.Algebra.PermCenter` provides `perm_eq_one_of_comm_swap` and
  `perm_eq_one_of_comm_all` in `Sublemma.Algebra.PermCenter`: the center of
  `Equiv.Perm α` is trivial for any type `α` with at least three distinct elements.
- `import Sublemma.Algebra.QuadraticSOS` provides `mvPoly_quad_nonneg_of_ldlt`,
  `mvPoly_schur_split_univariate_quad` and `mvPoly_schur_nonneg_of_ldlt` in
  `Sublemma.Algebra.QuadraticSOS` for certifying weighted sums of squares
  and splitting off a univariate remainder by completing the square.
- `import Sublemma.Analysis.FloorBounds` provides `floor_mul_rat_bounds` in
  `Sublemma.Analysis.FloorBounds`, giving tight linear inequalities between `⌊x⌋`
  and `⌊x * (p / q)⌋` for every positive rational `p / q` and real `x`.
- `import Sublemma.Analysis.IntegerHorner` provides `floorDiv`, `ceilDiv`,
  `hornerLo`, `hornerHi`, `hornerLo_sound`, `hornerHi_sound`, `gridPoint`,
  and `guarded_test_eq_of_eval_eq` in `Sublemma.Analysis.IntegerHorner` for
  bridging `decide`-verifiable fixed-point integer Horner evaluation to real
  enclosures.
- `import Sublemma.Analysis.LinearProjection` provides `proj` and `lift` in
  `Sublemma.Analysis.LinearProjection` for dropping or appending a final coordinate
  in real or complex Euclidean space. The projection is additive and 1-Lipschitz,
  and appending zero gives a norm-preserving right inverse.
- `import Sublemma.Analysis.LogBounds` provides `checkLogUB` and
  `log_nat_le_scaled` in `Sublemma.Analysis.LogBounds`. For positive `S`,
  a successful integer check proves `S * Real.log m ≤ c`.
- `import Sublemma.Analysis.PoissonKernel` provides `poissonKernel`,
  `poissonKernel_eq_div`, `poissonKernel_nonneg`, `poissonKernel_circle_eq_zero`,
  `poissonKernel_le_harnack`, `poissonKernel_le_two_div`, and
  `poissonKernel_ge_harnack` in `Sublemma.Analysis.PoissonKernel` for closed-form
  and sharp two-sided Harnack bounds on the complex unit disk.
- `import Sublemma.Combinatorics.BooleanSensitivity` provides `flip`, `flipBlock`,
  `weight`, `localSens`, `sens`, `valSens`, `localBlockSens`, `blockSens`,
  `localFbs`, `localFC`, `FC`, `localCert`, together with
  `flip_reversal_iff`, `sharedWireEquiv`, `minimal_on_point_sensitivity_wall`,
  `cyclic_localFbs_zero`, `localFC_compose_le`, `blockSens_iterCompose_le_prodFC`,
  and `localCert_le_block_decomposition` in
  `Sublemma.Combinatorics.BooleanSensitivity`.
- `import Sublemma.Combinatorics.ConicTDI` provides rational support reduction
  (`conic_caratheodory_rat`), finite lattice generation by flooring
  (`gordan_hilbert_basis_zonotope`), and `tdi_of_active_cone_hilbert_basis`
  in `Sublemma.ConicTDI`. The last theorem extends a representation by tight
  rows of an integral objective maximized at a feasible point to an integral
  dual of equal value. `integral_rhs_of_integral_faces` requires every row to
  attain its RHS and every nonempty exposed face to contain a lattice point.
- `import Sublemma.Combinatorics.GraphDecomposition` provides `saturate` and
  `restrictDecomposition` in `Sublemma.Combinatorics`. Extend a finite graph
  until vertices below a degree bound form a clique, or restrict an edge
  partition into bounded-degree forests along an injective graph map.
- `import Sublemma.Combinatorics.OrientedGraph` provides `OrientedGraph` in
  `Sublemma.Combinatorics`, with `OrientedGraph.edgeCount`,
  `OrientedGraph.alpha`, `OrientedGraph.avgOutDeg`,
  `OrientedGraph.turan_conservation_nat`, and
  `OrientedGraph.turan_conservation_real` for exact Turán conservation on
  finite oriented graphs.
- `import Sublemma.Combinatorics.Peeling` provides `colourByPeeling` and
  `simpleGraph_colourByPeeling` in `Sublemma.Combinatorics`. To colour a finite
  set with `k > 0` colours, it suffices to colour its nonempty subsets of
  minimum internal degree at least `k`.
- `import Sublemma.Combinatorics.ScherkKemperman` provides
  `card_mul_ge_of_unique_one` and `card_mul_ge_of_unique_rep` in
  `Sublemma.Combinatorics.ScherkKemperman`: for finite subsets `A, B` of any group
  `G`, if some element has a unique representation in `A * B`, then
  `|A| + |B| ≤ |A * B| + 1`.
- `import Sublemma.Combinatorics.CutSubmodularity` provides `CapGraph`,
  `cut_submodular_posimodular`, `minCut_uncross_of_disjoint`,
  `minCut_uncross_components`, `contraction_exact` and `gomory_hu_witness_transfer`
  in `Sublemma.Combinatorics`. Contracted cuts are represented by preimages
  containing or avoiding each component in full.
- `import Sublemma.Combinatorics.GraphCounting` provides `cnt`, `cnt_iso` and
  `cnt_sum` in `Sublemma.Combinatorics.GraphCounting` for finite colour types
  and weights in a commutative semiring. The same namespace contains `pOK`,
  `pOK_cons`, `pOK_rev`, `ok_path` and `ok_cyc` for consecutive constraints
  on Mathlib paths and cycles.
- `import Sublemma.Data.IntervalBoxSplit` provides `IntInterval`, `BoxTree`,
  `checkBoxTree`, `exists_splitQ`, `exists_splitR`, `exists_splitH`,
  `checkBoxTree_sound`, and `checkBoxTree_pointwise` in
  `Sublemma.Data.IntervalBoxSplit` for generic 3-axis dyadic integer-interval
  box-splitting certificates.
- `import Sublemma.Data.PopCount` provides `pop64` and `popNat` in
  `Sublemma.Data.PopCount`. Combine `popNat_eq_popCount` with `popCount_eq_card`
  to count the set bit positions in the lowest `64 * k` bits of a natural number.
- `import Sublemma.Data.SparseGridWindow` provides `inWindow`, `active`, `core`,
  `mem_core_active`, `active_bounds`, `mem_core_bounds`, and
  `mem_filter_window_bounds` in `Sublemma.Data.SparseGridWindow` for pure
  `Init`/`Nat`/`List` sliding-window sparse-grid index bounds.
- `import Sublemma.NumberTheory.IntervalSemigroup` provides `mem_mul_interval`
  and `mem_of_ge_frobenius` in `Sublemma.NumberTheory.IntervalSemigroup` for
  interval-generated additive submonoids of `ℕ` and their Frobenius thresholds.

The following modules export their names in `Sublemma.NumberTheory`.

- `import Sublemma.NumberTheory.SmoothNumbers` provides `IsSmooth` (prime factors
  at most a real cutoff), `isSmooth_mono`, `exists_bigPrime_dvd` and `card_bad_le`,
  a union bound for non-smooth values in a bounded finite family.
- `import Sublemma.NumberTheory.CoveringSystems` provides `divisor_of_mem`,
  `representative` and `lift_cover` for passing from representatives modulo
  a positive integer to residue classes modulo its divisors.
- `import Sublemma.NumberTheory.Arithmetic` provides `prime_pow_dvd_mul_of_coprime`
  and `pow_dvd_split` for prime powers dividing coprime/consecutive products,
  `not_isPrimePow_of_two_prime_dvd` and `not_isPrimePow_of_prime_dvd_not_sq_dvd`
  for `¬ IsPrimePow` obstructions, and `ereal_lt_of_le_nat` for bounding an
  extended natural in `EReal`.
- `import Sublemma.NumberTheory.OddPerfectSignedRepunit` provides `repunit5`,
  `altRepunit5`, and `oddPerfect_exp9_signed_repunit_three_primeFactors` for the
  elementary signed `ℓ = 5` branch of exponent-nine odd perfect numbers.

For example, count proper three-colourings of a finite graph with unit weights.

```lean
import Sublemma

open Sublemma.Combinatorics.GraphCounting

noncomputable def threeColourings {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  cnt G (fun a b : Fin 3 => a ≠ b) (fun _ => 1)
```
