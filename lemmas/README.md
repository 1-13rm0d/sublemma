# Sublemma

Reusable Lean 4 lemmas built on Mathlib. From this directory, run
`lake exe cache get` and `lake build` with the pinned v4.35.0-rc2 toolchain.

Import the whole library with `import Sublemma`, or choose one module.

- `import Sublemma.Algebra.FlatBaseChange` provides `flat_baseChange_tor_iso`,
  `flat_baseChange_isFiniteLength_tensor_iff`, `annihilator_baseChange` and
  `supportDim_le_of_flat_local` in `Sublemma.Algebra`. The finite-length result
  assumes a flat local map whose extended maximal ideal is the maximal ideal.
- `import Sublemma.Analysis.LinearProjection` provides `proj` and `lift` in
  `Sublemma.Analysis.LinearProjection` for dropping or appending a final coordinate
  in real or complex Euclidean space. The projection is additive and 1-Lipschitz,
  and appending zero gives a norm-preserving right inverse.
- `import Sublemma.Analysis.LogBounds` provides `checkLogUB` and
  `log_nat_le_scaled` in `Sublemma.Analysis.LogBounds`. For positive `S`,
  a successful integer check proves `S * Real.log m ≤ c`.
- `import Sublemma.Combinatorics.BooleanSensitivity` provides `flip`, `flipBlock`,
  `weight`, `localSens`, `sens`, `valSens`, `localBlockSens`, `blockSens`,
  `localFbs`, `localFC`, `FC`, `localCert`, together with
  `flip_reversal_iff`, `sharedWireEquiv`, `minimal_on_point_sensitivity_wall`,
  `cyclic_localFbs_zero`, `localFC_compose_le`, `blockSens_iterCompose_le_prodFC`,
  and `localCert_le_block_decomposition` in
  `Sublemma.Combinatorics.BooleanSensitivity`.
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
- `import Sublemma.Combinatorics.GraphCounting` provides `cnt`, `cnt_iso` and
  `cnt_sum` in `Sublemma.Combinatorics.GraphCounting` for finite colour types
  and weights in a commutative semiring. The same namespace contains `pOK`,
  `pOK_cons`, `pOK_rev`, `ok_path` and `ok_cyc` for consecutive constraints
  on Mathlib paths and cycles.
- `import Sublemma.Data.PopCount` provides `pop64` and `popNat` in
  `Sublemma.Data.PopCount`. Combine `popNat_eq_popCount` with `popCount_eq_card`
  to count the set bit positions in the lowest `64 * k` bits of a natural number.

The following modules export their names in `Sublemma.NumberTheory`.

- `import Sublemma.NumberTheory.SmoothNumbers` provides `IsSmooth` (prime factors
  at most a real cutoff), `isSmooth_mono`, `exists_bigPrime_dvd` and `card_bad_le`,
  a union bound for non-smooth values in a bounded finite family.
- `import Sublemma.NumberTheory.CoveringSystems` provides `divisor_of_mem`,
  `representative` and `lift_cover` for passing from representatives modulo
  a positive integer to residue classes modulo its divisors.
- `import Sublemma.NumberTheory.Arithmetic` provides `pow_dvd_split` for prime
  powers dividing consecutive factors and `ereal_lt_of_le_nat` for bounding
  an extended natural in `EReal`.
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
