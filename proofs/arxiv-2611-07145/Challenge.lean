module

public import Mathlib

/-!
# Smith's longest-cycle intersection conjecture for split graphs

Source: https://arxiv.org/abs/2611.07145 (Smith's conjecture restricted to split graphs)

For every finite simple split graph `G` with `k ≥ 2`, `|V| > k`, and minimum degree at
least `k` (in particular every finite simple `k`-connected split graph with `k ≥ 2`),
any two longest simple cycles share at least `k` vertices.
-/

@[expose] public section

namespace Sublemma.Arxiv261107145

/-- Smith's longest-cycle intersection conjecture for finite simple split graphs with
minimum degree at least `k ≥ 2` and `|V| > k`. -/
theorem main {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (hk : 2 ≤ k) (hV : k < Fintype.card V)
    (hdeg : ∀ v : V, k ≤ (Finset.univ.filter (G.Adj v)).card)
    (K I : Finset V) (hKI : Disjoint K I) (hpart : K ∪ I = Finset.univ)
    (hK : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v)
    (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)
    (C D : List V)
    (hC_len : 3 ≤ C.length) (hC_nodup : C.Nodup)
    (hC_adj : ∀ (i : ℕ) (hi : i < C.length),
      G.Adj C[i] (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))))
    (hC_max : ∀ L : List V, 3 ≤ L.length → L.Nodup →
      (∀ (i : ℕ) (hi : i < L.length),
        G.Adj L[i] (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)))) →
      L.length ≤ C.length)
    (hD_len : 3 ≤ D.length) (hD_nodup : D.Nodup)
    (hD_adj : ∀ (i : ℕ) (hi : i < D.length),
      G.Adj D[i] (D[(i + 1) % D.length]'(Nat.mod_lt _ (by omega))))
    (hD_max : ∀ L : List V, 3 ≤ L.length → L.Nodup →
      (∀ (i : ℕ) (hi : i < L.length),
        G.Adj L[i] (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)))) →
      L.length ≤ D.length) :
    k ≤ (C.toFinset ∩ D.toFinset).card := by sorry

end Sublemma.Arxiv261107145
