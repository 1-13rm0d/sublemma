# Sublemma

Reusable Lean 4 lemmas built on Mathlib. From this directory, run
`lake exe cache get` and `lake build` with the pinned v4.35.0-rc2 toolchain.

Import the whole library with `import Sublemma`, or choose one module.

- `import Sublemma.Combinatorics.Peeling` provides `colourByPeeling` and
  `simpleGraph_colourByPeeling` in `Sublemma.Combinatorics`. To colour a finite
  set with `k > 0` colours, it suffices to colour its nonempty subsets of
  minimum internal degree at least `k`.
- `import Sublemma.Combinatorics.GraphCounting` provides `cnt`, `cnt_iso` and
  `cnt_sum` in `Sublemma.Combinatorics.GraphCounting` for finite colour types
  and weights in a commutative semiring. The same namespace contains `pOK`,
  `pOK_cons`, `pOK_rev`, `ok_path` and `ok_cyc` for consecutive constraints
  on Mathlib paths and cycles.

For example, count proper three-colourings of a finite graph with unit weights.

```lean
import Sublemma

open Sublemma.Combinatorics.GraphCounting

noncomputable def threeColourings {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  cnt G (fun a b : Fin 3 => a ≠ b) (fun _ => 1)
```
