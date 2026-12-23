module

public import Mathlib

/-!
# Smith's longest-cycle intersection conjecture for split graphs

Source: https://arxiv.org/abs/2611.07145 (Smith's conjecture restricted to split graphs).

For every finite simple split graph `G` with `k ≥ 2`, `|V| > k`, and minimum degree at least `k`
(in particular every finite simple `k`-connected split graph with `k ≥ 2`), any two longest simple
cycles share at least `k` vertices.
-/

@[expose] public section

namespace Sublemma.Arxiv261107145

open Finset

private def IsSimpleCycle {V : Type*} (G : SimpleGraph V) (C : List V) : Prop :=
  3 ≤ C.length ∧ C.Nodup ∧
    ∀ (i : ℕ) (hi : i < C.length),
      G.Adj C[i] (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))

private def IsLongestCycle {V : Type*} (G : SimpleGraph V) (C : List V) : Prop :=
  IsSimpleCycle G C ∧ ∀ L : List V, IsSimpleCycle G L → L.length ≤ C.length

private lemma getElem_insert_aux {V : Type*} (C : List V) (i : ℕ) (hi : i < C.length) (q : V) :
    (C.take (i + 1) ++ q :: C.drop (i + 1)).length = C.length + 1 := by
  simp [List.length_take, List.length_drop]
  omega

private lemma cycle_insert {V : Type*} (G : SimpleGraph V) (C : List V)
    (hC : IsSimpleCycle G C) (q : V) (hq : q ∉ C)
    (i : ℕ) (hi : i < C.length)
    (h1 : G.Adj C[i] q)
    (h2 : G.Adj q (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))) :
    ∃ L : List V, IsSimpleCycle G L ∧ L.length = C.length + 1 := by
  rcases hC with ⟨hlen, hnodup, hadj⟩
  let L : List V := C.take (i + 1) ++ q :: C.drop (i + 1)
  have hLlen : L.length = C.length + 1 := getElem_insert_aux C i hi q
  have hLnodup : L.Nodup := by
    rw [List.nodup_append]
    refine ⟨hnodup.sublist (List.take_sublist _ _), ?_, ?_⟩
    · rw [List.nodup_cons]
      refine ⟨fun h => hq (List.mem_of_mem_drop h), hnodup.sublist (List.drop_sublist _ _)⟩
    · intro x hx y hy hxy
      subst hxy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hq (List.mem_of_mem_take hx)
      · have hcat : (C.take (i + 1) ++ C.drop (i + 1)).Nodup := by simpa using hnodup
        exact (List.nodup_append.mp hcat).2.2 x hx x hy' rfl
  have hget : ∀ (j : ℕ) (hj : j < L.length),
      L[j] = if hlt : j < i + 1 then C[j]'(by omega)
             else if heq : j = i + 1 then q
             else C[j - 1]'(by omega) := by
    intro j hj
    dsimp only [L]
    have htlen : (C.take (i + 1)).length = i + 1 := by simp [List.length_take]; omega
    by_cases hlt : j < i + 1
    · rw [dif_pos hlt, List.getElem_append_left (by omega), List.getElem_take]
    · rw [dif_neg hlt, List.getElem_append_right (by omega)]
      by_cases heq : j = i + 1
      · rw [dif_pos heq]
        have hidx : j - (C.take (i + 1)).length = 0 := by omega
        have h1' : (q :: C.drop (i + 1))[j - (C.take (i + 1)).length]'(by
            simp only [List.length_cons, List.length_drop, htlen]; omega) =
            (q :: C.drop (i + 1))[0] := by
          congr 1
        simpa using h1'
      · rw [dif_neg heq]
        have hpos : j - (C.take (i + 1)).length = (j - (i + 1) - 1) + 1 := by omega
        have h1' : (q :: C.drop (i + 1))[j - (C.take (i + 1)).length]'(by
            simp only [List.length_cons, List.length_drop, htlen]; omega) =
            (C.drop (i + 1))[j - (i + 1) - 1]'(by simp [List.length_drop]; omega) := by
          trans (q :: C.drop (i + 1))[(j - (i + 1) - 1) + 1]'(by simp [List.length_drop]; omega)
          · congr 1
          · rfl
        rw [h1', List.getElem_drop]
        congr 1
        omega
  refine ⟨L, ⟨by omega, hLnodup, ?_⟩, hLlen⟩
  intro j hj
  have hj' : j < C.length + 1 := by omega
  have hnext_lt : (j + 1) % L.length < L.length := Nat.mod_lt _ (by omega)
  rw [hget j hj, hget ((j + 1) % L.length) hnext_lt]
  by_cases hj1 : j < i
  · have hmod : (j + 1) % L.length = j + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [dif_pos (show j < i + 1 by omega), hmod, dif_pos (show j + 1 < i + 1 by omega)]
    have hmodC : (j + 1) % C.length = j + 1 := Nat.mod_eq_of_lt (by omega)
    simpa [hmodC] using hadj j (by omega)
  · by_cases hj2 : j = i
    · subst hj2
      have hmod : (j + 1) % L.length = j + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [dif_pos (show j < j + 1 by omega), hmod, dif_neg (show ¬ j + 1 < j + 1 by omega),
        dif_pos rfl]
      exact h1
    · by_cases hj3 : j = i + 1
      · subst hj3
        simp only [dif_neg (show ¬ i + 1 < i + 1 by omega), dif_pos rfl]
        by_cases hilast : i + 1 < C.length
        · have hmod : (i + 1 + 1) % L.length = i + 2 := Nat.mod_eq_of_lt (by omega)
          simp only [hmod, dif_neg (show ¬ i + 2 < i + 1 by omega),
            dif_neg (show i + 2 ≠ i + 1 by omega)]
          have hmodC : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt hilast
          simpa [hmodC] using h2
        · have hi_eq : i + 1 = C.length := by omega
          have hmod : (i + 1 + 1) % L.length = 0 := by
            rw [show i + 1 + 1 = L.length by omega, Nat.mod_self]
          simp only [hmod, dif_pos (show 0 < i + 1 by omega)]
          have hmodC : (i + 1) % C.length = 0 := by rw [hi_eq, Nat.mod_self]
          simpa [hmodC] using h2
      · have hjgt : i + 1 < j := by omega
        simp only [dif_neg (show ¬ j < i + 1 by omega), dif_neg (show j ≠ i + 1 by omega)]
        by_cases hjlast : j + 1 < L.length
        · have hmod : (j + 1) % L.length = j + 1 := Nat.mod_eq_of_lt hjlast
          simp only [hmod, dif_neg (show ¬ j + 1 < i + 1 by omega),
            dif_neg (show j + 1 ≠ i + 1 by omega)]
          have hmodC : (j - 1 + 1) % C.length = j := by
            rw [show j - 1 + 1 = j by omega]
            exact Nat.mod_eq_of_lt (by omega)
          have := hadj (j - 1) (by omega)
          simpa [hmodC] using this
        · have hjeq : j + 1 = L.length := by omega
          have hmod : (j + 1) % L.length = 0 := by rw [hjeq, Nat.mod_self]
          simp only [hmod, dif_pos (show 0 < i + 1 by omega)]
          have hmodC : (j - 1 + 1) % C.length = 0 := by
            rw [show j - 1 + 1 = C.length by omega, Nat.mod_self]
          have := hadj (j - 1) (by omega)
          simpa [hmodC] using this

private lemma cycle_replace {V : Type*} (G : SimpleGraph V) (C : List V)
    (hC : IsSimpleCycle G C) (q r : V) (hq : q ∉ C) (hr : r ∉ C) (hqr : q ≠ r)
    (i : ℕ) (hi : i < C.length)
    (h1 : G.Adj (C[(i + C.length - 1) % C.length]'(Nat.mod_lt _ (by omega))) q)
    (h2 : G.Adj q r)
    (h3 : G.Adj r (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))) :
    ∃ L : List V, IsSimpleCycle G L ∧ L.length = C.length + 1 := by
  rcases hC with ⟨hlen, hnodup, hadj⟩
  let L : List V := C.take i ++ q :: r :: C.drop (i + 1)
  have hLlen : L.length = C.length + 1 := by
    simp only [L, List.length_append, List.length_take, List.length_cons, List.length_drop]
    omega
  have hLnodup : L.Nodup := by
    rw [List.nodup_append]
    refine ⟨hnodup.sublist (List.take_sublist _ _), ?_, ?_⟩
    · rw [List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, hnodup.sublist (List.drop_sublist _ _)⟩
      · intro h
        rcases List.mem_cons.mp h with rfl | h'
        · exact hqr rfl
        · exact hq (List.mem_of_mem_drop h')
      · exact fun h => hr (List.mem_of_mem_drop h)
    · intro x hx y hy hxy
      subst hxy
      rcases List.mem_cons.mp hy with rfl | hy1
      · exact hq (List.mem_of_mem_take hx)
      · rcases List.mem_cons.mp hy1 with rfl | hy2
        · exact hr (List.mem_of_mem_take hx)
        · have hsub : (C.take i ++ C.drop (i + 1)).Nodup := by
            have hcat : (C.take i ++ C.drop i).Nodup := by simpa using hnodup
            have hsub2 : List.Sublist (C.drop (i + 1)) (C.drop i) := by
              rw [← List.drop_drop, List.drop_one]
              exact List.tail_sublist _
            exact hcat.sublist (List.Sublist.append (List.Sublist.refl _) hsub2)
          exact (List.nodup_append.mp hsub).2.2 x hx x hy2 rfl
  have hget : ∀ (j : ℕ) (hj : j < L.length),
      L[j] = if hlt : j < i then C[j]'(by omega)
             else if heq1 : j = i then q
             else if heq2 : j = i + 1 then r
             else C[j - 1]'(by omega) := by
    intro j hj
    dsimp only [L]
    have htlen : (C.take i).length = i := by simp [List.length_take]; omega
    by_cases hlt : j < i
    · rw [dif_pos hlt, List.getElem_append_left (by omega), List.getElem_take]
    · rw [dif_neg hlt, List.getElem_append_right (by omega)]
      by_cases heq1 : j = i
      · rw [dif_pos heq1]
        have h0 : j - (C.take i).length = 0 := by omega
        trans (q :: r :: C.drop (i + 1))[0]
        · congr 1
        · rfl
      · rw [dif_neg heq1]
        by_cases heq2 : j = i + 1
        · rw [dif_pos heq2]
          have h1 : j - (C.take i).length = 1 := by omega
          trans (q :: r :: C.drop (i + 1))[1]
          · congr 1
          · rfl
        · rw [dif_neg heq2]
          have hge2 : j - (C.take i).length = (j - i - 2) + 2 := by omega
          have h1' : (q :: r :: C.drop (i + 1))[j - (C.take i).length]'(by
              simp only [List.length_cons, List.length_drop, htlen]; omega) =
              (C.drop (i + 1))[j - i - 2]'(by simp [List.length_drop]; omega) := by
            trans (q :: r :: C.drop (i + 1))[(j - i - 2) + 2]'(by simp [List.length_drop]; omega)
            · congr 1
            · rfl
          rw [h1', List.getElem_drop]
          congr 1
          omega
  refine ⟨L, ⟨by omega, hLnodup, ?_⟩, hLlen⟩
  intro j hj
  have hnext_lt : (j + 1) % L.length < L.length := Nat.mod_lt _ (by omega)
  rw [hget j hj, hget ((j + 1) % L.length) hnext_lt]
  by_cases hj1 : j + 1 < i
  · have hmod : (j + 1) % L.length = j + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [dif_pos (show j < i by omega), hmod, dif_pos hj1]
    have hmodC : (j + 1) % C.length = j + 1 := Nat.mod_eq_of_lt (by omega)
    simpa [hmodC] using hadj j (by omega)
  · by_cases hj2 : j + 1 = i
    · have hmod : (j + 1) % L.length = i := by rw [hj2]; exact Nat.mod_eq_of_lt (by omega)
      simp only [dif_pos (show j < i by omega), hmod, dif_neg (show ¬ i < i by omega),
        dif_pos rfl]
      have hprev : (i + C.length - 1) % C.length = j := by
        rw [show i + C.length - 1 = j + C.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      simpa [hprev] using h1
    · by_cases hj3 : j = i
      · subst hj3
        have hmod : (j + 1) % L.length = j + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [dif_neg (show ¬ j < j by omega), dif_pos rfl, hmod,
          dif_neg (show ¬ j + 1 < j by omega), dif_neg (show j + 1 ≠ j by omega), dif_pos rfl]
        exact h2
      · by_cases hj4 : j = i + 1
        · subst hj4
          simp only [dif_neg (show ¬ i + 1 < i by omega), dif_neg (show i + 1 ≠ i by omega),
            dif_pos rfl]
          by_cases hilast : i + 1 < C.length
          · have hmod : (i + 1 + 1) % L.length = i + 2 := Nat.mod_eq_of_lt (by omega)
            simp only [hmod, dif_neg (show ¬ i + 2 < i by omega),
              dif_neg (show i + 2 ≠ i by omega), dif_neg (show i + 2 ≠ i + 1 by omega)]
            have hmodC : (i + 1) % C.length = i + 1 := Nat.mod_eq_of_lt hilast
            simpa [hmodC] using h3
          · have hi_eq : i + 1 = C.length := by omega
            have hmod : (i + 1 + 1) % L.length = 0 := by
              rw [show i + 1 + 1 = L.length by omega, Nat.mod_self]
            simp only [hmod, dif_pos (show 0 < i by omega)]
            have hmodC : (i + 1) % C.length = 0 := by rw [hi_eq, Nat.mod_self]
            simpa [hmodC] using h3
        · have hjgt : i + 1 < j := by omega
          simp only [dif_neg (show ¬ j < i by omega), dif_neg (show j ≠ i by omega),
            dif_neg (show j ≠ i + 1 by omega)]
          by_cases hjlast : j + 1 < L.length
          · have hmod : (j + 1) % L.length = j + 1 := Nat.mod_eq_of_lt hjlast
            simp only [hmod, dif_neg (show ¬ j + 1 < i by omega),
              dif_neg (show j + 1 ≠ i by omega), dif_neg (show j + 1 ≠ i + 1 by omega)]
            have hmodC : (j - 1 + 1) % C.length = j := by
              rw [show j - 1 + 1 = j by omega]
              exact Nat.mod_eq_of_lt (by omega)
            have := hadj (j - 1) (by omega)
            simpa [hmodC] using this
          · have hjeq : j + 1 = L.length := by omega
            have hmod : (j + 1) % L.length = 0 := by rw [hjeq, Nat.mod_self]
            by_cases hi0 : i = 0
            · subst hi0
              simp only [hmod, dif_neg (show ¬ 0 < 0 by omega), ↓reduceDIte]
              have h1' : G.Adj (C[C.length - 1]'(by omega)) q := by
                simpa [zero_add, Nat.mod_eq_of_lt (show C.length - 1 < C.length by omega)] using h1
              convert h1' using 2
              omega
            · simp only [hmod, dif_pos (show 0 < i by omega)]
              have hmodC : (j - 1 + 1) % C.length = 0 := by
                rw [show j - 1 + 1 = C.length by omega, Nat.mod_self]
              have := hadj (j - 1) (by omega)
              simpa [hmodC] using this

private lemma mem_K_of_not_mem_I {V : Type*} [Fintype V] [DecidableEq V]
    {K I : Finset V} (hpart : K ∪ I = Finset.univ) {v : V} (hv : v ∉ I) : v ∈ K := by
  have : v ∈ K ∪ I := by rw [hpart]; exact Finset.mem_univ v
  exact (Finset.mem_union.mp this).resolve_right hv

private lemma mem_I_of_not_mem_K {V : Type*} [Fintype V] [DecidableEq V]
    {K I : Finset V} (hpart : K ∪ I = Finset.univ) {v : V} (hv : v ∉ K) : v ∈ I := by
  have : v ∈ K ∪ I := by rw [hpart]; exact Finset.mem_univ v
  exact (Finset.mem_union.mp this).resolve_left hv

private lemma cycle_next_in_K {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {K I : Finset V} (hpart : K ∪ I = Finset.univ)
    (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)
    {C : List V} (hC : IsSimpleCycle G C) {i : ℕ} (hi : i < C.length)
    (hCi : C[i] ∈ I) :
    C[(i + 1) % C.length]'(Nat.mod_lt _ (by have := hC.1; omega)) ∈ K := by
  apply mem_K_of_not_mem_I hpart
  intro hnextI
  exact hI _ hCi _ hnextI (hC.2.2 i hi)

private lemma cycle_prev_in_K {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {K I : Finset V} (hpart : K ∪ I = Finset.univ)
    (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)
    {C : List V} (hC : IsSimpleCycle G C) {i : ℕ} (hi : i < C.length)
    (hCi : C[i] ∈ I) :
    C[(i + C.length - 1) % C.length]'(Nat.mod_lt _ (by have := hC.1; omega)) ∈ K := by
  have hlen := hC.1
  let p := (i + C.length - 1) % C.length
  have hp : p < C.length := Nat.mod_lt _ (by omega)
  have hp1 : (p + 1) % C.length = i := by
    dsimp only [p]
    by_cases hi0 : i = 0
    · subst hi0
      have h0 : (0 + C.length - 1) % C.length = C.length - 1 := by
        rw [zero_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [h0, show C.length - 1 + 1 = C.length by omega, Nat.mod_self]
    · have : (i + C.length - 1) % C.length = i - 1 := by
        rw [show i + C.length - 1 = (i - 1) + C.length by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [this, show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi]
  apply mem_K_of_not_mem_I hpart
  intro hpI
  have hadj := hC.2.2 p hp
  rw [show C[(p + 1) % C.length]'(Nat.mod_lt _ (by omega)) = C[i] by simp [hp1]] at hadj
  exact hI _ hpI _ hCi hadj

private lemma cycle_card_K_ge_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {K I : Finset V} (hpart : K ∪ I = Finset.univ)
    (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)
    {C : List V} (hC : IsSimpleCycle G C) :
    2 ≤ (C.toFinset ∩ K).card := by
  have hlen := hC.1
  have hnodup := hC.2.1
  by_cases hall : ∀ i (hi : i < C.length), C[i] ∈ K
  · have hsub : C.toFinset ⊆ C.toFinset ∩ K := by
      intro x hx
      rw [Finset.mem_inter]
      refine ⟨hx, ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
      exact hall i hi
    have hcard : C.toFinset.card = C.length := List.toFinset_card_of_nodup hnodup
    have := Finset.card_le_card hsub
    omega
  · push_neg at hall
    rcases hall with ⟨i, hi, hiK⟩
    have hiI : C[i] ∈ I := mem_I_of_not_mem_K hpart hiK
    let p := (i + C.length - 1) % C.length
    let q := (i + 1) % C.length
    have hp : p < C.length := Nat.mod_lt _ (by omega)
    have hq : q < C.length := Nat.mod_lt _ (by omega)
    have hpK : C[p] ∈ K := cycle_prev_in_K hpart hI hC hi hiI
    have hqK : C[q] ∈ K := cycle_next_in_K hpart hI hC hi hiI
    have hpq_idx : p ≠ q := by
      dsimp only [p, q]
      by_cases hi0 : i = 0
      · subst hi0
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      · by_cases hil : i + 1 = C.length
        · rw [show i + C.length - 1 = (i - 1) + C.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega), hil, Nat.mod_self]
          omega
        · rw [show i + C.length - 1 = (i - 1) + C.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
    have hne : C[p] ≠ C[q] := fun h => hpq_idx ((List.Nodup.getElem_inj_iff hnodup).mp h)
    have hsub : ({C[p], C[q]} : Finset V) ⊆ C.toFinset ∩ K := by
      intro x hx
      rw [Finset.mem_inter]
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ⟨List.mem_toFinset.mpr (List.getElem_mem hp), hpK⟩
      · rw [Finset.mem_singleton.mp hx']
        exact ⟨List.mem_toFinset.mpr (List.getElem_mem hq), hqK⟩
    calc 2 = ({C[p], C[q]} : Finset V).card := (Finset.card_pair hne).symm
      _ ≤ (C.toFinset ∩ K).card := Finset.card_le_card hsub

private lemma longest_cycle_no_consec_K_of_omit {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {K : Finset V}
    (hK : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v)
    {C : List V} (hC : IsLongestCycle G C)
    {q : V} (hqK : q ∈ K) (hqC : q ∉ C)
    (i : ℕ) (hi : i < C.length)
    (hCi : C[i] ∈ K) :
    C[(i + 1) % C.length]'(Nat.mod_lt _ (by have := hC.1.1; omega)) ∉ K := by
  intro hnextK
  have hlen := hC.1.1
  have h1 : G.Adj C[i] q := hK _ hCi _ hqK (fun h => hqC (h ▸ List.getElem_mem hi))
  have h2 : G.Adj q (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))) :=
    hK _ hqK _ hnextK (fun h => hqC (h.symm ▸ List.getElem_mem (Nat.mod_lt _ (by omega))))
  obtain ⟨L, hL, hLlen⟩ := cycle_insert G C hC.1 q hqC i hi h1 h2
  have := hC.2 L hL
  omega

private lemma longest_cycle_omits_at_most_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {K I : Finset V} (hpart : K ∪ I = Finset.univ)
    (hK : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v)
    (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)
    {C : List V} (hC : IsLongestCycle G C)
    {q r : V} (hqK : q ∈ K) (hrK : r ∈ K) (hqC : q ∉ C) (hrC : r ∉ C) : q = r := by
  by_contra hqr
  have hlen := hC.1.1
  have hexI : ∃ (i : ℕ) (hi : i < C.length), C[i] ∈ I := by
    by_contra hall
    push_neg at hall
    have h0 : C[0]'(by omega) ∈ K := mem_K_of_not_mem_I hpart (hall 0 (by omega))
    have h1 : C[(0 + 1) % C.length]'(Nat.mod_lt _ (by omega)) ∈ K :=
      mem_K_of_not_mem_I hpart (hall ((0 + 1) % C.length) (Nat.mod_lt _ (by omega)))
    exact longest_cycle_no_consec_K_of_omit hK hC hqK hqC 0 (by omega) h0 h1
  rcases hexI with ⟨i, hi, hiI⟩
  have hpK : C[(i + C.length - 1) % C.length]'(Nat.mod_lt _ (by omega)) ∈ K :=
    cycle_prev_in_K hpart hI hC.1 hi hiI
  have hnK : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) ∈ K :=
    cycle_next_in_K hpart hI hC.1 hi hiI
  have h1 : G.Adj (C[(i + C.length - 1) % C.length]'(Nat.mod_lt _ (by omega))) q :=
    hK _ hpK _ hqK (fun h => hqC (h ▸ List.getElem_mem (Nat.mod_lt _ (by omega))))
  have h2 : G.Adj q r := hK _ hqK _ hrK hqr
  have h3 : G.Adj r (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))) :=
    hK _ hrK _ hnK (fun h => hrC (h.symm ▸ List.getElem_mem (Nat.mod_lt _ (by omega))))
  obtain ⟨L, hL, hLlen⟩ := cycle_replace G C hC.1 q r hqC hrC hqr i hi h1 h2 h3
  have := hC.2 L hL
  omega

private lemma longest_cycle_card_K_ge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {K I : Finset V} (hpart : K ∪ I = Finset.univ)
    (hK : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v)
    (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)
    {C : List V} (hC : IsLongestCycle G C) :
    K.card - 1 ≤ (C.toFinset ∩ K).card := by
  have hsub : (K \ C.toFinset).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro q hq r hr
    rw [Finset.mem_sdiff, List.mem_toFinset] at hq hr
    exact longest_cycle_omits_at_most_one hpart hK hI hC hq.1 hr.1 hq.2 hr.2
  have hsum : (C.toFinset ∩ K).card + (K \ C.toFinset).card = K.card := by
    rw [Finset.inter_comm]
    exact Finset.card_inter_add_card_sdiff K C.toFinset
  omega

private lemma longest_cycle_omitting_props {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {K I : Finset V} (hKI : Disjoint K I) (hpart : K ∪ I = Finset.univ)
    (hK : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v)
    (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v)
    {C : List V} (hC : IsLongestCycle G C)
    {q : V} (hqK : q ∈ K) (hqC : q ∉ C) :
    C.length = 2 * (K.card - 1) ∧
    (C.toFinset ∩ I).card = K.card - 1 ∧
    ∀ x ∈ C.toFinset ∩ I, ¬ G.Adj q x := by
  have hlen := hC.1.1
  have hnodup := hC.1.2.1
  have hKcard : (C.toFinset ∩ K).card = K.card - 1 := by
    have hge := longest_cycle_card_K_ge hpart hK hI hC
    have hlt : (C.toFinset ∩ K).card < K.card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.inter_subset_right, fun heq => hqC ?_⟩
      have hqmem : q ∈ C.toFinset ∩ K := by rw [heq]; exact hqK
      exact List.mem_toFinset.mp (Finset.mem_inter.mp hqmem).1
    omega
  -- Partition indices into K-indices and I-indices; next-index maps each into the other bijectively
  let idxK : Finset (Fin C.length) := Finset.univ.filter (fun i => C[i.val] ∈ K)
  let idxI : Finset (Fin C.length) := Finset.univ.filter (fun i => C[i.val] ∈ I)
  have hnext_inj : Function.Injective (fun i : Fin C.length =>
      (⟨(i.val + 1) % C.length, Nat.mod_lt _ (by omega)⟩ : Fin C.length)) := by
    intro a b hab
    have hval : (a.val + 1) % C.length = (b.val + 1) % C.length := congrArg Fin.val hab
    ext
    by_cases ha : a.val + 1 < C.length <;> by_cases hb : b.val + 1 < C.length
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval; omega
    · have hbe : b.val + 1 = C.length := by omega
      rw [Nat.mod_eq_of_lt ha, hbe, Nat.mod_self] at hval; omega
    · have hae : a.val + 1 = C.length := by omega
      rw [hae, Nat.mod_self, Nat.mod_eq_of_lt hb] at hval; omega
    · omega
  have hle1 : idxK.card ≤ idxI.card := by
    let f : Fin C.length → Fin C.length := fun i => ⟨(i.val + 1) % C.length, Nat.mod_lt _ (by omega)⟩
    have hsub : idxK.image f ⊆ idxI := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      exact mem_I_of_not_mem_K hpart (longest_cycle_no_consec_K_of_omit hK hC hqK hqC i.val i.isLt hi.2)
    calc idxK.card = (idxK.image f).card := (Finset.card_image_of_injective _ hnext_inj).symm
      _ ≤ idxI.card := Finset.card_le_card hsub
  have hle2 : idxI.card ≤ idxK.card := by
    let f : Fin C.length → Fin C.length := fun i => ⟨(i.val + 1) % C.length, Nat.mod_lt _ (by omega)⟩
    have hsub : idxI.image f ⊆ idxK := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      exact cycle_next_in_K hpart hI hC.1 i.isLt hi.2
    calc idxI.card = (idxI.image f).card := (Finset.card_image_of_injective _ hnext_inj).symm
      _ ≤ idxK.card := Finset.card_le_card hsub
  have hKI_eq : idxK.card = idxI.card := le_antisymm hle1 hle2
  have hdisj_idx : Disjoint idxK idxI := by
    rw [Finset.disjoint_left]
    intro i hiK hiI
    rw [Finset.mem_filter] at hiK hiI
    exact Finset.disjoint_left.mp hKI hiK.2 hiI.2
  have hunion_idx : idxK ∪ idxI = Finset.univ := by
    ext i
    simp only [idxK, idxI, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have : C[i.val] ∈ K ∪ I := by rw [hpart]; exact Finset.mem_univ _
    exact Finset.mem_union.mp this
  have hidx_sum : idxK.card + idxI.card = C.length := by
    rw [← Finset.card_union_of_disjoint hdisj_idx, hunion_idx, Finset.card_univ, Fintype.card_fin]
  -- Bijection between idxK and C.toFinset ∩ K (and idxI and C.toFinset ∩ I)
  have hget_inj : Function.Injective (fun i : Fin C.length => C[i.val]) := by
    intro a b hab
    ext
    exact (List.Nodup.getElem_inj_iff hnodup).mp hab
  have hidxK_card : idxK.card = (C.toFinset ∩ K).card := by
    have himg : idxK.image (fun i : Fin C.length => C[i.val]) = C.toFinset ∩ K := by
      ext x
      simp only [idxK, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
        List.mem_toFinset]
      constructor
      · rintro ⟨i, hiK, rfl⟩
        exact ⟨List.getElem_mem i.isLt, hiK⟩
      · rintro ⟨hxC, hxK⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxC
        exact ⟨⟨i, hi⟩, hxK, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ hget_inj]
  have hidxI_card : idxI.card = (C.toFinset ∩ I).card := by
    have himg : idxI.image (fun i : Fin C.length => C[i.val]) = C.toFinset ∩ I := by
      ext x
      simp only [idxI, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
        List.mem_toFinset]
      constructor
      · rintro ⟨i, hiI, rfl⟩
        exact ⟨List.getElem_mem i.isLt, hiI⟩
      · rintro ⟨hxC, hxI⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxC
        exact ⟨⟨i, hi⟩, hxI, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ hget_inj]
  refine ⟨by omega, by omega, ?_⟩
  intro x hx hqx
  rw [Finset.mem_inter, List.mem_toFinset] at hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx.1
  have hnextK := cycle_next_in_K hpart hI hC.1 hi hx.2
  have h2 : G.Adj q (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))) :=
    hK _ hqK _ hnextK (fun h => hqC (h.symm ▸ List.getElem_mem (Nat.mod_lt _ (by omega))))
  obtain ⟨L, hL, hLlen⟩ := cycle_insert G C hC.1 q hqC i hi hqx.symm h2
  have := hC.2 L hL
  omega

private lemma inter_list_build {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (K I : Finset V) (hKI : Disjoint K I)
    (hK : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v)
    (q v1 d : V) (hqK : q ∈ K) (hv1K : v1 ∈ K) (hqv1 : q ≠ v1)
    (hdI : d ∈ I) (hdq : G.Adj q d) (hdv1 : G.Adj d v1)
    (restK indC : List V)
    (hlen_eq : restK.length = indC.length)
    (hpos : 1 ≤ restK.length)
    (hrestK_nodup : restK.Nodup)
    (hrestK_mem : ∀ w ∈ restK, w ∈ K ∧ w ≠ q ∧ w ≠ v1)
    (hindC_nodup : indC.Nodup)
    (hindC_mem : ∀ x ∈ indC, x ∈ I ∧ x ≠ d ∧ ∀ w ∈ K, w ≠ q → G.Adj x w) :
    ∃ L : List V, IsSimpleCycle G L ∧ L.length = 3 + 2 * restK.length := by
  let m := restK.length
  let pairs : List V := (List.zipWith (fun x w => [x, w]) indC restK).flatten
  have hpairs_len : pairs.length = 2 * m := by
    have haux : ∀ (xs ws : List V), xs.length = ws.length →
        ((List.zipWith (fun x w => [x, w]) xs ws).flatten).length = 2 * ws.length := by
      intro xs
      induction xs with
      | nil => intro ws hw; cases ws with | nil => simp | cons _ _ => simp at hw
      | cons x xs ih =>
        intro ws hw
        cases ws with
        | nil => simp at hw
        | cons w ws =>
          simp only [List.zipWith_cons_cons, List.flatten_cons, List.length_append, List.length_cons,
            List.length_nil]
          have := ih ws (by simpa using hw)
          omega
    exact haux indC restK hlen_eq.symm
  have hpairs_get : ∀ (t : ℕ) (ht : t < 2 * m),
      pairs[t]'(by omega) =
        if t % 2 = 0 then indC[t / 2]'(by omega) else restK[t / 2]'(by omega) := by
    have haux : ∀ (xs ws : List V) (heq : xs.length = ws.length) (t : ℕ) (ht : t < 2 * ws.length),
        ((List.zipWith (fun x w => [x, w]) xs ws).flatten)[t]'(by
          have : ((List.zipWith (fun x w => [x, w]) xs ws).flatten).length = 2 * ws.length := by
            clear ht; induction xs generalizing ws with
            | nil => cases ws <;> simp_all
            | cons x xs ih => cases ws with | nil => simp at heq | cons w ws =>
              simp only [List.zipWith_cons_cons, List.flatten_cons, List.length_append, List.length_cons,
                List.length_nil]; have := ih ws (by simpa using heq); omega
          omega) =
        if t % 2 = 0 then xs[t / 2]'(by omega) else ws[t / 2]'(by omega) := by
      intro xs
      induction xs with
      | nil =>
        intro ws heq t ht
        cases ws with
        | nil => simp at ht
        | cons _ _ => simp at heq
      | cons x xs ih =>
        intro ws heq t ht
        cases ws with
        | nil => simp at heq
        | cons w ws =>
          simp only [List.zipWith_cons_cons, List.flatten_cons, List.cons_append, List.nil_append]
          match t with
          | 0 => simp
          | 1 => simp
          | t' + 2 =>
            have hrec := ih ws (by simpa using heq) t' (by simp at ht; omega)
            simp only [List.getElem_cons_succ]
            rw [hrec]
            have hmod : (t' + 2) % 2 = t' % 2 := by omega
            have hdiv : (t' + 2) / 2 = t' / 2 + 1 := by omega
            simp [hmod, hdiv]
    exact haux indC restK hlen_eq.symm
  let L : List V := q :: d :: v1 :: pairs
  have hLlen : L.length = 3 + 2 * m := by
    simp only [L, List.length_cons, hpairs_len]; omega
  have hLget : ∀ (j : ℕ) (hj : j < L.length),
      L[j] = if j = 0 then q
             else if j = 1 then d
             else if j = 2 then v1
             else if (j - 3) % 2 = 0 then indC[(j - 3) / 2]'(by omega)
             else restK[(j - 3) / 2]'(by omega) := by
    intro j hj
    match j with
    | 0 => simp [L]
    | 1 => simp [L]
    | 2 => simp [L]
    | t + 3 =>
      simp only [L, List.getElem_cons_succ, show t + 3 ≠ 0 by omega, show t + 3 ≠ 1 by omega,
        show t + 3 ≠ 2 by omega, ↓reduceIte, show t + 3 - 3 = t by omega]
      exact hpairs_get t (by omega)
  have hLnodup : L.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    have ha := a.isLt
    have hb := b.isLt
    have ha' := hLget a.val ha
    have hb' := hLget b.val hb
    change L[a.val] = L[b.val] at hab
    rw [ha', hb'] at hab
    -- Every element at index 0, 2, or (j ≥ 3, (j-3)%2 = 1) is in K; index 1 or (j ≥ 3, (j-3)%2 = 0) is in I
    have hmem_case : ∀ (j : ℕ) (hj : j < L.length),
        (j = 0 ∨ j = 2 ∨ (3 ≤ j ∧ (j - 3) % 2 = 1)) → L[j] ∈ K := by
      intro j hj hc
      rw [hLget j hj]
      rcases hc with rfl | rfl | ⟨h3, hodd⟩
      · simp [hqK]
      · simp [hv1K]
      · simp [show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
          show (j - 3) % 2 ≠ 0 by omega]
        exact (hrestK_mem _ (List.getElem_mem (by omega))).1
    have hmem_I : ∀ (j : ℕ) (hj : j < L.length),
        (j = 1 ∨ (3 ≤ j ∧ (j - 3) % 2 = 0)) → L[j] ∈ I := by
      intro j hj hc
      rw [hLget j hj]
      rcases hc with rfl | ⟨h3, hev⟩
      · simp [hdI]
      · simp [show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega, hev]
        exact (hindC_mem _ (List.getElem_mem (by omega))).1
    ext
    by_cases haK : a.val = 0 ∨ a.val = 2 ∨ (3 ≤ a.val ∧ (a.val - 3) % 2 = 1)
    · have hbK : b.val = 0 ∨ b.val = 2 ∨ (3 ≤ b.val ∧ (b.val - 3) % 2 = 1) := by
        by_contra hbI
        have hbI' : b.val = 1 ∨ (3 ≤ b.val ∧ (b.val - 3) % 2 = 0) := by omega
        have h1 := hmem_case a.val ha haK
        have h2 := hmem_I b.val hb hbI'
        rw [← ha', ← hb'] at hab
        rw [hab] at h1
        exact Finset.disjoint_left.mp hKI h1 h2
      rcases haK with ha0 | ha2 | ⟨ha3, haodd⟩ <;> rcases hbK with hb0 | hb2 | ⟨hb3, hbodd⟩
      · omega
      · simp [ha0, hb2] at hab; exact absurd hab hqv1
      · simp [ha0, show b.val ≠ 0 by omega, show b.val ≠ 1 by omega, show b.val ≠ 2 by omega,
          show (b.val - 3) % 2 ≠ 0 by omega] at hab
        exact absurd hab.symm (hrestK_mem _ (List.getElem_mem (by omega))).2.1
      · simp [ha2, hb0] at hab; exact absurd hab.symm hqv1
      · omega
      · simp [ha2, show b.val ≠ 0 by omega, show b.val ≠ 1 by omega, show b.val ≠ 2 by omega,
          show (b.val - 3) % 2 ≠ 0 by omega] at hab
        exact absurd hab.symm (hrestK_mem _ (List.getElem_mem (by omega))).2.2
      · simp [hb0, show a.val ≠ 0 by omega, show a.val ≠ 1 by omega, show a.val ≠ 2 by omega,
          show (a.val - 3) % 2 ≠ 0 by omega] at hab
        exact absurd hab (hrestK_mem _ (List.getElem_mem (by omega))).2.1
      · simp [hb2, show a.val ≠ 0 by omega, show a.val ≠ 1 by omega, show a.val ≠ 2 by omega,
          show (a.val - 3) % 2 ≠ 0 by omega] at hab
        exact absurd hab (hrestK_mem _ (List.getElem_mem (by omega))).2.2
      · simp [show a.val ≠ 0 by omega, show a.val ≠ 1 by omega, show a.val ≠ 2 by omega,
          show (a.val - 3) % 2 ≠ 0 by omega, show b.val ≠ 0 by omega, show b.val ≠ 1 by omega,
          show b.val ≠ 2 by omega, show (b.val - 3) % 2 ≠ 0 by omega] at hab
        have hdiv := (List.Nodup.getElem_inj_iff hrestK_nodup).mp hab
        omega
    · have haI : a.val = 1 ∨ (3 ≤ a.val ∧ (a.val - 3) % 2 = 0) := by omega
      have hbI : b.val = 1 ∨ (3 ≤ b.val ∧ (b.val - 3) % 2 = 0) := by
        by_contra hbK
        have hbK' : b.val = 0 ∨ b.val = 2 ∨ (3 ≤ b.val ∧ (b.val - 3) % 2 = 1) := by omega
        have h1 := hmem_I a.val ha haI
        have h2 := hmem_case b.val hb hbK'
        rw [← ha', ← hb'] at hab
        rw [hab] at h1
        exact Finset.disjoint_left.mp hKI h2 h1
      rcases haI with ha1 | ⟨ha3, haev⟩ <;> rcases hbI with hb1 | ⟨hb3, hbev⟩
      · omega
      · simp [ha1, show b.val ≠ 0 by omega, show b.val ≠ 1 by omega, show b.val ≠ 2 by omega,
          hbev] at hab
        exact absurd hab.symm (hindC_mem _ (List.getElem_mem (by omega))).2.1
      · simp [hb1, show a.val ≠ 0 by omega, show a.val ≠ 1 by omega, show a.val ≠ 2 by omega,
          haev] at hab
        exact absurd hab (hindC_mem _ (List.getElem_mem (by omega))).2.1
      · simp [show a.val ≠ 0 by omega, show a.val ≠ 1 by omega, show a.val ≠ 2 by omega, haev,
          show b.val ≠ 0 by omega, show b.val ≠ 1 by omega, show b.val ≠ 2 by omega, hbev] at hab
        have hdiv := (List.Nodup.getElem_inj_iff hindC_nodup).mp hab
        omega
  refine ⟨L, ⟨by omega, hLnodup, ?_⟩, hLlen⟩
  intro j hj
  have hnext_lt : (j + 1) % L.length < L.length := Nat.mod_lt _ (by omega)
  rw [hLget j hj, hLget ((j + 1) % L.length) hnext_lt]
  by_cases hj0 : j = 0
  · subst hj0
    have hmod : 1 % L.length = 1 := Nat.mod_eq_of_lt (by omega)
    simpa [hmod] using hdq
  · by_cases hj1 : j = 1
    · subst hj1
      have hmod : 2 % L.length = 2 := Nat.mod_eq_of_lt (by omega)
      simpa [hmod] using hdv1
    · by_cases hj2 : j = 2
      · subst hj2
        have hmod : 3 % L.length = 3 := Nat.mod_eq_of_lt (by omega)
        simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, hmod,
          show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega,
          show (3 - 3) % 2 = 0 by omega]
        exact ((hindC_mem _ (List.getElem_mem (by omega))).2.2 v1 hv1K hqv1.symm).symm
      · have hj3 : 3 ≤ j := by omega
        by_cases hjlast : j + 1 = L.length
        · have hmod : (j + 1) % L.length = 0 := by rw [hjlast, Nat.mod_self]
          have hodd : (j - 3) % 2 = 1 := by omega
          simp only [hj0, hj1, hj2, show (j - 3) % 2 ≠ 0 by omega, ↓reduceIte, hmod]
          have hmem := hrestK_mem restK[(j - 3) / 2] (List.getElem_mem (by omega))
          exact hK _ hmem.1 _ hqK hmem.2.1
        · have hmod : (j + 1) % L.length = j + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hj0, hj1, hj2, hmod, show j + 1 ≠ 0 by omega, show j + 1 ≠ 1 by omega,
            show j + 1 ≠ 2 by omega, ↓reduceIte]
          by_cases hev : (j - 3) % 2 = 0
          · simp only [hev, ↓reduceIte, show (j + 1 - 3) % 2 ≠ 0 by omega]
            have hwm := hrestK_mem restK[(j + 1 - 3) / 2] (List.getElem_mem (by omega))
            exact (hindC_mem indC[(j - 3) / 2] (List.getElem_mem (by omega))).2.2 _ hwm.1 hwm.2.1
          · have hnext_ev : (j + 1 - 3) % 2 = 0 := by omega
            simp only [hev, ↓reduceIte, hnext_ev]
            have hwm := hrestK_mem restK[(j - 3) / 2] (List.getElem_mem (by omega))
            exact ((hindC_mem indC[(j + 1 - 3) / 2] (List.getElem_mem (by omega))).2.2 _ hwm.1 hwm.2.1).symm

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
    k ≤ (C.toFinset ∩ D.toFinset).card := by
  have hC : IsLongestCycle G C := ⟨⟨hC_len, hC_nodup, hC_adj⟩, fun L hL => hC_max L hL.1 hL.2.1 hL.2.2⟩
  have hD : IsLongestCycle G D := ⟨⟨hD_len, hD_nodup, hD_adj⟩, fun L hL => hD_max L hL.1 hL.2.1 hL.2.2⟩
  have hCD_len : C.length = D.length := le_antisymm (hD.2 C hC.1) (hC.2 D hD.1)
  -- Case 1: I is empty (G is complete on K = univ)
  by_cases hIempty : I = ∅
  · have hKuniv : K = Finset.univ := by rw [hIempty, Finset.union_empty] at hpart; exact hpart
    have hKcard : K.card = Fintype.card V := by rw [hKuniv, Finset.card_univ]
    let U : List V := Finset.univ.toList
    have hUlen : U.length = Fintype.card V := by simp [U]
    have hUnodup : U.Nodup := Finset.nodup_toList _
    have hUcyc : IsSimpleCycle G U := by
      refine ⟨by omega, hUnodup, ?_⟩
      intro i hi
      apply hK _ (by rw [hKuniv]; exact Finset.mem_univ _) _ (by rw [hKuniv]; exact Finset.mem_univ _)
      intro heq
      have hinj := (List.Nodup.getElem_inj_iff hUnodup).mp heq
      have hlt : 1 < U.length := by omega
      by_cases hil : i + 1 < U.length
      · rw [Nat.mod_eq_of_lt hil] at hinj; omega
      · rw [show i + 1 = U.length by omega, Nat.mod_self] at hinj; omega
    have hClen_eq : C.length = Fintype.card V :=
      le_antisymm (by rw [← List.toFinset_card_of_nodup hC_nodup]; exact Finset.card_le_univ _)
        (by have := hC.2 U hUcyc; omega)
    have hDlen_eq : D.length = Fintype.card V := by omega
    have hCuniv : C.toFinset = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hC_nodup, hClen_eq])
    have hDuniv : D.toFinset = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hD_nodup, hDlen_eq])
    rw [hCuniv, hDuniv, Finset.inter_univ, Finset.card_univ]
    omega
  -- Case 2: I is nonempty, so k ≤ K.card
  obtain ⟨v0, hv0I⟩ := Finset.nonempty_iff_ne_empty.mpr hIempty
  have hka : k ≤ K.card := by
    have hsub : Finset.univ.filter (G.Adj v0) ⊆ K := by
      intro w hw
      rw [Finset.mem_filter] at hw
      apply mem_K_of_not_mem_I hpart
      intro hwI
      exact hI v0 hv0I w hwI hw.2
    exact le_trans (hdeg v0) (Finset.card_le_card hsub)
  -- Subcase 2a: K.card = 2 (then k = 2, every cycle contains all of K)
  by_cases ha2 : K.card = 2
  · have hCK : K ⊆ C.toFinset := by
      have h1 := cycle_card_K_ge_two hpart hI hC.1
      have heq : C.toFinset ∩ K = K :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact fun x hx => (Finset.mem_inter.mp (heq ▸ hx)).1
    have hDK : K ⊆ D.toFinset := by
      have h1 := cycle_card_K_ge_two hpart hI hD.1
      have heq : D.toFinset ∩ K = K :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      exact fun x hx => (Finset.mem_inter.mp (heq ▸ hx)).1
    have hsub : K ⊆ C.toFinset ∩ D.toFinset := Finset.subset_inter hCK hDK
    have := Finset.card_le_card hsub
    omega
  -- Subcase 2b: K.card ≥ 3
  have ha3 : 3 ≤ K.card := by omega
  -- If K ⊆ C and K ⊆ D, done; more generally, check if C or D omits a vertex of K
  by_cases hCall : K ⊆ C.toFinset
  · have hDge := longest_cycle_card_K_ge hpart hK hI hD
    have hsub : D.toFinset ∩ K ⊆ C.toFinset ∩ D.toFinset := by
      intro x hx
      rw [Finset.mem_inter] at hx ⊢
      exact ⟨hCall hx.2, hx.1⟩
    by_cases hDall : K ⊆ D.toFinset
    · have := Finset.card_le_card (Finset.subset_inter hCall hDall)
      omega
    · -- D omits some r ∈ K
      obtain ⟨r, hrK, hrD⟩ := Finset.not_subset.mp hDall
      have hrD' : r ∉ D := fun h => hrD (List.mem_toFinset.mpr h)
      obtain ⟨hDlen2, hDIcard, hDno⟩ := longest_cycle_omitting_props hKI hpart hK hI hD hrK hrD'
      by_cases hka_eq : k = K.card
      · obtain ⟨x, hxDI⟩ := Finset.card_pos.mp (by omega : 0 < (D.toFinset ∩ I).card)
        have hxI : x ∈ I := (Finset.mem_inter.mp hxDI).2
        have hsubN : Finset.univ.filter (G.Adj x) ⊆ K.erase r := by
          intro w hw
          rw [Finset.mem_filter] at hw
          rw [Finset.mem_erase]
          refine ⟨fun hwr => hDno x hxDI (hwr ▸ hw.2).symm, ?_⟩
          exact mem_K_of_not_mem_I hpart (fun hwI => hI x hxI w hwI hw.2)
        have hcardN := Finset.card_le_card hsubN
        have herase : (K.erase r).card = K.card - 1 := Finset.card_erase_of_mem hrK
        have := hdeg x
        omega
      · have := Finset.card_le_card hsub
        omega
  · -- C omits some q ∈ K
    obtain ⟨q, hqK, hqC⟩ := Finset.not_subset.mp hCall
    have hqC' : q ∉ C := fun h => hqC (List.mem_toFinset.mpr h)
    obtain ⟨hClen2, hCIcard, hCno⟩ := longest_cycle_omitting_props hKI hpart hK hI hC hqK hqC'
    -- First rule out k = K.card
    by_cases hka_eq : k = K.card
    · obtain ⟨x, hxCI⟩ := Finset.card_pos.mp (by omega : 0 < (C.toFinset ∩ I).card)
      have hxI : x ∈ I := (Finset.mem_inter.mp hxCI).2
      have hsubN : Finset.univ.filter (G.Adj x) ⊆ K.erase q := by
        intro w hw
        rw [Finset.mem_filter] at hw
        rw [Finset.mem_erase]
        refine ⟨fun hwq => hCno x hxCI (hwq ▸ hw.2).symm, ?_⟩
        exact mem_K_of_not_mem_I hpart (fun hwI => hI x hxI w hwI hw.2)
      have hcardN := Finset.card_le_card hsubN
      have herase : (K.erase q).card = K.card - 1 := Finset.card_erase_of_mem hqK
      have := hdeg x
      omega
    -- Now k ≤ K.card - 1
    by_cases hkle : k ≤ K.card - 2
    · -- C and D each contain at least K.card - 1 vertices of K, so they share at least K.card - 2
      have hCge := longest_cycle_card_K_ge hpart hK hI hC
      have hDge := longest_cycle_card_K_ge hpart hK hI hD
      have hunion : ((C.toFinset ∩ K) ∪ (D.toFinset ∩ K)).card ≤ K.card :=
        Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
      have hinter := Finset.card_union_add_card_inter (C.toFinset ∩ K) (D.toFinset ∩ K)
      have hsub : (C.toFinset ∩ K) ∩ (D.toFinset ∩ K) ⊆ C.toFinset ∩ D.toFinset := by
        intro x hx
        rw [Finset.mem_inter, Finset.mem_inter, Finset.mem_inter] at hx
        exact Finset.mem_inter.mpr ⟨hx.1.1, hx.2.1⟩
      have := Finset.card_le_card hsub
      omega
    -- Remaining case: k = K.card - 1
    have hkeq : k = K.card - 1 := by omega
    by_cases hDall : K ⊆ D.toFinset
    · have hCge := longest_cycle_card_K_ge hpart hK hI hC
      have hsub : C.toFinset ∩ K ⊆ C.toFinset ∩ D.toFinset := by
        intro x hx
        rw [Finset.mem_inter] at hx ⊢
        exact ⟨hx.1, hDall hx.2⟩
      have := Finset.card_le_card hsub
      omega
    · obtain ⟨r, hrK, hrD⟩ := Finset.not_subset.mp hDall
      have hrD' : r ∉ D := fun h => hrD (List.mem_toFinset.mpr h)
      by_cases hqr : q = r
      · -- C and D omit the same vertex q, so both contain K.erase q
        subst hqr
        have hCeq : K.erase q ⊆ C.toFinset := by
          intro w hw
          rw [Finset.mem_erase] at hw
          by_contra hwC
          have hwC' : w ∉ C := fun h => hwC (List.mem_toFinset.mpr h)
          exact hw.1 (longest_cycle_omits_at_most_one hpart hK hI hC hw.2 hqK hwC' hqC')
        have hDeq : K.erase q ⊆ D.toFinset := by
          intro w hw
          rw [Finset.mem_erase] at hw
          by_contra hwD
          have hwD' : w ∉ D := fun h => hwD (List.mem_toFinset.mpr h)
          exact hw.1 (longest_cycle_omits_at_most_one hpart hK hI hD hw.2 hqK hwD' hrD')
        have hsub : K.erase q ⊆ C.toFinset ∩ D.toFinset := Finset.subset_inter hCeq hDeq
        have := Finset.card_le_card hsub
        have herase := Finset.card_erase_of_mem hqK
        omega
      · -- Distinct omissions: C omits q, D omits r ≠ q; construct cycle of length 2*K.card - 1
        obtain ⟨hDlen2, hDIcard, hDno⟩ := longest_cycle_omitting_props hKI hpart hK hI hD hrK hrD'
        have hCadj_all : ∀ x ∈ C.toFinset ∩ I, ∀ w ∈ K, w ≠ q → G.Adj x w := by
          intro x hxCI w hwK hwq
          have hxI : x ∈ I := (Finset.mem_inter.mp hxCI).2
          have hsubN : Finset.univ.filter (G.Adj x) ⊆ K.erase q := by
            intro u hu
            rw [Finset.mem_filter] at hu
            rw [Finset.mem_erase]
            refine ⟨fun huq => hCno x hxCI (huq ▸ hu.2).symm, ?_⟩
            exact mem_K_of_not_mem_I hpart (fun huI => hI x hxI u huI hu.2)
          have hcardN := hdeg x
          have herase := Finset.card_erase_of_mem hqK
          have heqN : Finset.univ.filter (G.Adj x) = K.erase q :=
            Finset.eq_of_subset_of_card_le hsubN (by omega)
          have : w ∈ Finset.univ.filter (G.Adj x) := by
            rw [heqN, Finset.mem_erase]; exact ⟨hwq, hwK⟩
          exact (Finset.mem_filter.mp this).2
        have hDadj_all : ∀ y ∈ D.toFinset ∩ I, ∀ w ∈ K, w ≠ r → G.Adj y w := by
          intro y hyDI w hwK hwr
          have hyI : y ∈ I := (Finset.mem_inter.mp hyDI).2
          have hsubN : Finset.univ.filter (G.Adj y) ⊆ K.erase r := by
            intro u hu
            rw [Finset.mem_filter] at hu
            rw [Finset.mem_erase]
            refine ⟨fun hur => hDno y hyDI (hur ▸ hu.2).symm, ?_⟩
            exact mem_K_of_not_mem_I hpart (fun huI => hI y hyI u huI hu.2)
          have hcardN := hdeg y
          have herase := Finset.card_erase_of_mem hrK
          have heqN : Finset.univ.filter (G.Adj y) = K.erase r :=
            Finset.eq_of_subset_of_card_le hsubN (by omega)
          have : w ∈ Finset.univ.filter (G.Adj y) := by
            rw [heqN, Finset.mem_erase]; exact ⟨hwr, hwK⟩
          exact (Finset.mem_filter.mp this).2
        obtain ⟨d, hdDI⟩ := Finset.card_pos.mp (by omega : 0 < (D.toFinset ∩ I).card)
        have hdI : d ∈ I := (Finset.mem_inter.mp hdDI).2
        have hdq : G.Adj q d := (hDadj_all d hdDI q hqK hqr).symm
        have hd_not_CI : d ∉ C.toFinset ∩ I := fun hdCI => hCno d hdCI hdq
        have hKqr_pos : 0 < ((K.erase q).erase r).card := by
          have h1 := Finset.card_erase_of_mem hqK
          have hr_in : r ∈ K.erase q := Finset.mem_erase.mpr ⟨Ne.symm hqr, hrK⟩
          have h2 := Finset.card_erase_of_mem hr_in
          omega
        obtain ⟨v1, hv1mem⟩ := Finset.card_pos.mp hKqr_pos
        rw [Finset.mem_erase, Finset.mem_erase] at hv1mem
        rcases hv1mem with ⟨hv1r, hv1q, hv1K⟩
        have hdv1 : G.Adj d v1 := hDadj_all d hdDI v1 hv1K hv1r
        let restK : List V := ((K.erase q).erase v1).toList
        let indC : List V := ((C.toFinset ∩ I).toList).take (K.card - 2)
        have hrestK_len : restK.length = K.card - 2 := by
          have h1 := Finset.card_erase_of_mem hqK
          have hv1_in : v1 ∈ K.erase q := Finset.mem_erase.mpr ⟨hv1q, hv1K⟩
          have h2 := Finset.card_erase_of_mem hv1_in
          simp only [restK, Finset.length_toList]
          omega
        have hindC_len : indC.length = K.card - 2 := by
          simp only [indC, List.length_take, Finset.length_toList]
          omega
        obtain ⟨L, hL, hLlen⟩ := inter_list_build G K I hKI hK q v1 d hqK hv1K (Ne.symm hv1q)
          hdI hdq hdv1 restK indC (by omega) (by omega) (Finset.nodup_toList _)
          (fun w hw => by
            have := Finset.mem_toList.mp hw
            rw [Finset.mem_erase, Finset.mem_erase] at this
            exact ⟨this.2.2, this.2.1, this.1⟩)
          ((Finset.nodup_toList _).sublist (List.take_sublist _ _))
          (fun x hx => by
            have hxCI : x ∈ C.toFinset ∩ I := Finset.mem_toList.mp (List.mem_of_mem_take hx)
            exact ⟨(Finset.mem_inter.mp hxCI).2, fun hxd => hd_not_CI (hxd ▸ hxCI),
              hCadj_all x hxCI⟩)
        have hle := hC.2 L hL
        omega

end Sublemma.Arxiv261107145
