module

public import Mathlib

/-!
# Bajnok–Beatty Conjecture 1.6 (arXiv:2406.04045)

Source: https://arxiv.org/abs/2406.04045 (Conjecture 1.6).

For every integer `s ≥ 3`, the maximum order of a finite noncyclic abelian group with an
`s`-spanning 2-element set is `2 s^2` if `2 s + 1` is prime, and `2 s^2 + 2 s - (p^2 - 1) / 2`
otherwise, where `p` is the smallest prime divisor of `2 s + 1`.
-/

@[expose] public section

namespace Sublemma.Arxiv240604045

open Finset

private noncomputable def L1Ball (s : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(s : ℤ)) (s : ℤ) ×ˢ Finset.Icc (-(s : ℤ)) (s : ℤ)).filter
    (fun x => x.1.natAbs + x.2.natAbs ≤ s)

private lemma mem_L1Ball {s : ℕ} {x : ℤ × ℤ} :
    x ∈ L1Ball s ↔ x.1.natAbs + x.2.natAbs ≤ s := by
  simp only [L1Ball, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, h⟩ <;> omega

private lemma card_nsmul_eq_zero_le_mul {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (a b : ℕ) :
    (Finset.univ.filter (fun g : G => (a * b) • g = 0)).card ≤
      (Finset.univ.filter (fun g : G => a • g = 0)).card *
      (Finset.univ.filter (fun g : G => b • g = 0)).card := by
  let Sab := Finset.univ.filter (fun g : G => (a * b) • g = 0)
  let Sa := Finset.univ.filter (fun g : G => a • g = 0)
  let Sb := Finset.univ.filter (fun g : G => b • g = 0)
  have hmap : ∀ g ∈ Sab, a • g ∈ Sb := by
    intro g hg
    rw [Finset.mem_filter] at hg ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← mul_nsmul, hg.2]
  have hfib : ∀ y ∈ Sb, (Sab.filter (fun g => a • g = y)).card ≤ Sa.card := by
    intro y _
    by_cases hempty : (Sab.filter (fun g => a • g = y)).Nonempty
    · obtain ⟨g0, hg0⟩ := hempty
      rw [Finset.mem_filter] at hg0
      let f : G → G := fun g => g - g0
      have hinj : Function.Injective f := fun u v h => by dsimp only [f] at h; exact sub_left_injective h
      have hsub : (Sab.filter (fun g => a • g = y)).image f ⊆ Sa := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨g, hg, rfl⟩
        rw [Finset.mem_filter] at hg ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp only [f]
        rw [smul_sub, hg.2, hg0.2, sub_self]
      calc (Sab.filter (fun g => a • g = y)).card
          = ((Sab.filter (fun g => a • g = y)).image f).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ Sa.card := Finset.card_le_card hsub
    · rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.card_empty]
      exact Nat.zero_le _
  calc Sab.card
      = ∑ y ∈ Sb, (Sab.filter (fun g => a • g = y)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext g; simp only [Finset.mem_biUnion, Finset.mem_filter]
            exact ⟨fun hg => ⟨a • g, hmap g hg, hg, rfl⟩, fun ⟨_, _, hg, _⟩ => hg⟩
          · intro y1 _ y2 _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro g hg1 hg2
            rw [Finset.mem_filter] at hg1 hg2
            exact hne (hg1.2.symm.trans hg2.2)
    _ ≤ ∑ _y ∈ Sb, Sa.card := Finset.sum_le_sum hfib
    _ = Sb.card * Sa.card := by simp
    _ = Sa.card * Sb.card := mul_comm _ _

private lemma exists_prime_torsion_gt {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hnc : ¬ IsAddCyclic G) :
    ∃ p : ℕ, p.Prime ∧ p < (Finset.univ.filter (fun g : G => p • g = 0)).card := by
  by_contra hall
  push_neg at hall
  have hle_all : ∀ n : ℕ, 0 < n → (Finset.univ.filter (fun g : G => n • g = 0)).card ≤ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · subst hn1
        have hsub : Finset.univ.filter (fun g : G => (1 : ℕ) • g = 0) ⊆ {0} := by
          intro g hg; rw [Finset.mem_filter, one_nsmul] at hg; exact Finset.mem_singleton.mpr hg.2
        exact le_trans (Finset.card_le_card hsub) (by simp)
      · let p := n.minFac
        have hp : p.Prime := Nat.minFac_prime hn1
        have hpdvd : p ∣ n := Nat.minFac_dvd n
        rcases hpdvd with ⟨m, hm⟩
        have hmpos : 0 < m := by
          by_contra hm0; have : m = 0 := by omega
          rw [this, mul_zero] at hm; omega
        have hmlt : m < n := by rw [hm]; exact lt_mul_of_one_lt_left hmpos hp.one_lt
        have h1 := card_nsmul_eq_zero_le_mul (G := G) p m
        have h2 := hall p hp
        have h3 := ih m hmlt hmpos
        rw [hm]
        exact le_trans h1 (Nat.mul_le_mul h2 h3)
  -- Convert to Multiplicative G and apply isCyclic_of_card_pow_eq_one_le
  have hcyc_mul : IsCyclic (Multiplicative G) := by
    apply isCyclic_of_card_pow_eq_one_le
    intro n hn
    have heq : (Finset.univ.filter (fun x : Multiplicative G => x ^ n = 1)).card =
        (Finset.univ.filter (fun g : G => n • g = 0)).card := by
      apply Finset.card_bij (fun x _ => Multiplicative.toAdd x)
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have h := congrArg Multiplicative.toAdd hx.2
        simpa [toAdd_pow] using h
      · intro x1 _ x2 _ h; exact Multiplicative.toAdd.injective h
      · intro g hg
        rw [Finset.mem_filter] at hg
        refine ⟨Multiplicative.ofAdd g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        have h := congrArg Multiplicative.ofAdd hg.2
        simpa [ofAdd_nsmul] using h
    rw [heq]
    exact hle_all n hn
  apply hnc
  rcases hcyc_mul with ⟨g, hg⟩
  refine ⟨Multiplicative.toAdd g, fun x => ?_⟩
  obtain ⟨k, hk⟩ := hg (Multiplicative.ofAdd x)
  exact ⟨k, by simpa using congrArg Multiplicative.toAdd hk⟩

private lemma noncyclic_two_gen_prime_structure {G : Type*} [AddCommGroup G] [Fintype G]
    (hnc : ¬ IsAddCyclic G) {s : ℕ} {x y : G}
    (hspan : ∀ g : G, ∃ a b : ℤ, a.natAbs + b.natAbs ≤ s ∧ a • x + b • y = g) :
    ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ Fintype.card G ∧
      (∀ r1 r2 : ZMod p,
        Fintype.card G ≤ p ^ 2 *
          ((L1Ball s).filter (fun z => (z.1 : ZMod p) = r1 ∧ (z.2 : ZMod p) = r2)).card) ∧
      (∀ i : ZMod p,
        Fintype.card G ≤ p *
          ((L1Ball s).filter (fun z => ((z.1 + z.2 : ℤ) : ZMod p) = i)).card) := by
  classical
  obtain ⟨p, hp, hpgt⟩ := exists_prime_torsion_gt hnc
  haveI : NeZero p := ⟨hp.ne_zero⟩
  let mulp : G →+ G := nsmulAddMonoidHom p
  let pG : AddSubgroup G := mulp.range
  let Q := G ⧸ pG
  have hker_card : Fintype.card mulp.ker = (Finset.univ.filter (fun g : G => p • g = 0)).card := by
    rw [Fintype.card_subtype]
    congr 1
  have hQ_card : Fintype.card Q = Fintype.card mulp.ker := by
    have h1 := AddSubgroup.card_mul_index pG
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1
    have h2 : Fintype.card Q = pG.index := by
      rw [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card]
    have h3 : Fintype.card pG * Fintype.card mulp.ker = Fintype.card G := by
      have heq := Fintype.card_congr (QuotientAddGroup.quotientKerEquivRange mulp).toEquiv
      have h4 := AddSubgroup.card_mul_index mulp.ker
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h4
      have h5 : Fintype.card (G ⧸ mulp.ker) = mulp.ker.index := by
        rw [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card]
      rw [← h5, heq] at h4
      simpa [pG, mul_comm] using h4
    have hpG_pos : 0 < Fintype.card pG := Fintype.card_pos
    rw [h2]
    exact Nat.eq_of_mul_eq_mul_left hpG_pos (h1.trans h3.symm)
  -- Surjective homomorphism ZMod p × ZMod p →+ Q
  have hpQ : ∀ q : Q, p • q = 0 := by
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H g =>
      change (QuotientAddGroup.mk (p • g) : Q) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      exact ⟨g, rfl⟩
  let f1 : ℤ →+ Q :=
    { toFun := fun k => k • (QuotientAddGroup.mk x : Q)
      map_zero' := zero_zsmul _
      map_add' := fun a b => add_zsmul _ a b }
  let f2 : ℤ →+ Q :=
    { toFun := fun k => k • (QuotientAddGroup.mk y : Q)
      map_zero' := zero_zsmul _
      map_add' := fun a b => add_zsmul _ a b }
  let ψ1 : ZMod p →+ Q := ZMod.lift p ⟨f1, by
    change ((p : ℤ) • (QuotientAddGroup.mk x : Q)) = 0
    rw [natCast_zsmul]; exact hpQ _⟩
  let ψ2 : ZMod p →+ Q := ZMod.lift p ⟨f2, by
    change ((p : ℤ) • (QuotientAddGroup.mk y : Q)) = 0
    rw [natCast_zsmul]; exact hpQ _⟩
  let ψ : ZMod p × ZMod p →+ Q := ψ1.coprod ψ2
  have hψ_int : ∀ a b : ℤ, ψ ((a : ZMod p), (b : ZMod p)) = QuotientAddGroup.mk (a • x + b • y) := by
    intro a b
    change ψ1 (a : ZMod p) + ψ2 (b : ZMod p) = _
    simp only [ψ1, ψ2, ZMod.lift_coe, f1, f2, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      QuotientAddGroup.mk_add, QuotientAddGroup.mk_zsmul]
  have hψ_surj : Function.Surjective ψ := by
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H g =>
      obtain ⟨a, b, _, rfl⟩ := hspan g
      exact ⟨((a : ZMod p), (b : ZMod p)), hψ_int a b⟩
  have hQ_dvd : Fintype.card Q ∣ p ^ 2 := by
    have heq := Fintype.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv
    have h4 := AddSubgroup.card_mul_index ψ.ker
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h4
    have h5 : Fintype.card ((ZMod p × ZMod p) ⧸ ψ.ker) = ψ.ker.index := by
      rw [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card]
    rw [← h5, heq, Fintype.card_prod, ZMod.card, ← sq] at h4
    exact ⟨Fintype.card ψ.ker, by linarith⟩
  have hQ_eq : Fintype.card Q = p ^ 2 := by
    rw [Nat.dvd_prime_pow hp] at hQ_dvd
    rcases hQ_dvd with ⟨k, hk2, hk⟩
    have hgt : p < p ^ k := by rw [← hk, hQ_card, hker_card]; exact hpgt
    interval_cases k
    · simp only [pow_zero] at hgt; have := hp.two_le; omega
    · simp at hgt
    · exact hk
  have hψ_bij : Function.Bijective ψ :=
    (Fintype.bijective_iff_surjective_and_card ψ).mpr
      ⟨hψ_surj, by rw [Fintype.card_prod, ZMod.card, ← sq, hQ_eq]⟩
  have hp2_dvd : p ^ 2 ∣ Fintype.card G := by
    have h1 := AddSubgroup.card_mul_index pG
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1
    have h2 : pG.index = Fintype.card Q := by
      rw [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card]
    rw [h2, hQ_eq] at h1
    exact ⟨Fintype.card pG, by linarith⟩
  have hR : ∀ r1 r2 : ZMod p,
      Fintype.card G ≤ p ^ 2 *
        ((L1Ball s).filter (fun z => (z.1 : ZMod p) = r1 ∧ (z.2 : ZMod p) = r2)).card := by
    intro r1 r2
    let S := (L1Ball s).filter (fun z => (z.1 : ZMod p) = r1 ∧ (z.2 : ZMod p) = r2)
    let C := Finset.univ.filter (fun g : G => (QuotientAddGroup.mk g : Q) = ψ (r1, r2))
    have hC_card : p ^ 2 * C.card = Fintype.card G := by
      have h1 := AddSubgroup.card_mul_index pG
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h1
      have h2 : pG.index = Fintype.card Q := by
        rw [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card]
      rw [h2, hQ_eq] at h1
      -- C is a coset of pG, so C.card = Fintype.card pG
      obtain ⟨g0, hg0⟩ := QuotientAddGroup.mk_surjective (ψ (r1, r2))
      have hCeq : C.card = Fintype.card pG := by
        rw [← Finset.card_univ]
        apply Finset.card_bij (fun g hg => ⟨g - g0, by
          have h0 : (QuotientAddGroup.mk (g - g0) : Q) = 0 := by
            rw [QuotientAddGroup.mk_sub, (Finset.mem_filter.mp hg).2, hg0, sub_self]
          rwa [QuotientAddGroup.eq_zero_iff] at h0⟩)
        · intro g hg; exact Finset.mem_univ _
        · intro g1 _ g2 _ h
          have : g1 - g0 = g2 - g0 := congrArg Subtype.val h
          exact sub_left_injective this
        · intro h _
          refine ⟨g0 + h.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ext; simp⟩
          have hh0 : (QuotientAddGroup.mk h.1 : Q) = 0 := by
            rw [QuotientAddGroup.eq_zero_iff]; exact h.2
          rw [QuotientAddGroup.mk_add, hg0, hh0, add_zero]
      rw [hCeq]
      linarith
    have hC_le_S : C.card ≤ S.card := by
      let φ : ℤ × ℤ → G := fun z => z.1 • x + z.2 • y
      have hsub : C ⊆ S.image φ := by
        intro g hg
        rw [Finset.mem_filter] at hg
        obtain ⟨a, b, hab, rfl⟩ := hspan g
        rw [Finset.mem_image]
        refine ⟨(a, b), ?_, rfl⟩
        rw [Finset.mem_filter, mem_L1Ball]
        refine ⟨hab, ?_⟩
        have hEq : ψ ((a : ZMod p), (b : ZMod p)) = ψ (r1, r2) := by
          rw [hψ_int, hg.2]
        have hpair := hψ_bij.1 hEq
        exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
      exact le_trans (Finset.card_le_card hsub) Finset.card_image_le
    calc Fintype.card G = p ^ 2 * C.card := hC_card.symm
      _ ≤ p ^ 2 * S.card := Nat.mul_le_mul_left _ hC_le_S
  have hL : ∀ i : ZMod p,
      Fintype.card G ≤ p *
        ((L1Ball s).filter (fun z => ((z.1 + z.2 : ℤ) : ZMod p) = i)).card := by
    intro i
    have hsum : ∑ r1 : ZMod p, Fintype.card G ≤
        ∑ r1 : ZMod p, p ^ 2 *
          ((L1Ball s).filter (fun z => (z.1 : ZMod p) = r1 ∧ (z.2 : ZMod p) = i - r1)).card :=
      Finset.sum_le_sum (fun r1 _ => hR r1 (i - r1))
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, ← Finset.mul_sum] at hsum
    have hpart : ∑ r1 : ZMod p,
        ((L1Ball s).filter (fun z => (z.1 : ZMod p) = r1 ∧ (z.2 : ZMod p) = i - r1)).card =
        ((L1Ball s).filter (fun z => ((z.1 + z.2 : ℤ) : ZMod p) = i)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext z
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Int.cast_add]
        constructor
        · rintro ⟨r1, hz, h1, h2⟩; exact ⟨hz, by rw [h1, h2, add_sub_cancel]⟩
        · rintro ⟨hz, hsumz⟩
          exact ⟨(z.1 : ZMod p), hz, rfl, by rw [← hsumz, add_sub_cancel_left]⟩
      · intro r1 _ r2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        rw [Finset.mem_filter] at hz1 hz2
        exact hne (hz1.2.1.symm.trans hz2.2.1)
    rw [hpart] at hsum
    have hppos : 0 < p := hp.pos
    nlinarith
  exact ⟨p, hp, hp2_dvd, hR, hL⟩

private lemma line_count (s : ℕ) (h : ℤ) (hh : h.natAbs ≤ s) :
    ((L1Ball s).filter (fun z => z.1 + z.2 = h)).card =
      if (h - s) % 2 = 0 then s + 1 else s := by
  let S := (L1Ball s).filter (fun z => z.1 + z.2 = h)
  -- Bijection with k ∈ [0, s] (even) or [0, s-1] (odd) via v = z.1 - z.2 = 2k - s (or 2k - s + 1)
  by_cases hev : (h - s) % 2 = 0
  · rw [if_pos hev]
    have hbij : S.card = (Finset.range (s + 1)).card := by
      apply Finset.card_bij (fun z _ => ((z.1 - z.2 + (s : ℤ)) / 2).toNat)
      · intro z hz
        rw [Finset.mem_filter, mem_L1Ball] at hz
        rw [Finset.mem_range]
        omega
      · intro z1 hz1 z2 hz2 heq
        rw [Finset.mem_filter, mem_L1Ball] at hz1 hz2
        ext <;> omega
      · intro k hk
        rw [Finset.mem_range] at hk
        let v : ℤ := 2 * (k : ℤ) - (s : ℤ)
        let a : ℤ := (h + v) / 2
        let b : ℤ := (h - v) / 2
        refine ⟨(a, b), ?_, ?_⟩
        · rw [Finset.mem_filter, mem_L1Ball]
          refine ⟨?_, ?_⟩ <;> omega
        · omega
    simpa using hbij
  · rw [if_neg hev]
    have hbij : S.card = (Finset.range s).card := by
      apply Finset.card_bij (fun z _ => ((z.1 - z.2 + (s : ℤ) - 1) / 2).toNat)
      · intro z hz
        rw [Finset.mem_filter, mem_L1Ball] at hz
        rw [Finset.mem_range]
        omega
      · intro z1 hz1 z2 hz2 heq
        rw [Finset.mem_filter, mem_L1Ball] at hz1 hz2
        ext <;> omega
      · intro k hk
        rw [Finset.mem_range] at hk
        let v : ℤ := 2 * (k : ℤ) - (s : ℤ) + 1
        let a : ℤ := (h + v) / 2
        let b : ℤ := (h - v) / 2
        refine ⟨(a, b), ?_, ?_⟩
        · rw [Finset.mem_filter, mem_L1Ball]
          refine ⟨?_, ?_⟩ <;> omega
        · omega
    simpa using hbij

private lemma sum_line_count (s p : ℕ) (i : ZMod p) :
    ((L1Ball s).filter (fun z => ((z.1 + z.2 : ℤ) : ZMod p) = i)).card =
      ∑ h ∈ (Finset.Icc (-(s : ℤ)) (s : ℤ)).filter (fun h : ℤ => (h : ZMod p) = i),
        (if (h - s) % 2 = 0 then s + 1 else s) := by
  let H := (Finset.Icc (-(s : ℤ)) (s : ℤ)).filter (fun h : ℤ => (h : ZMod p) = i)
  have hpart : (L1Ball s).filter (fun z => ((z.1 + z.2 : ℤ) : ZMod p) = i) =
      H.biUnion (fun h => (L1Ball s).filter (fun z => z.1 + z.2 = h)) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_biUnion, H, Finset.mem_Icc, mem_L1Ball]
    constructor
    · rintro ⟨hz, hmod⟩
      exact ⟨z.1 + z.2, ⟨⟨by omega, by omega⟩, hmod⟩, hz, rfl⟩
    · rintro ⟨h, ⟨_, hmod⟩, hz, heq⟩
      exact ⟨hz, by rw [heq, hmod]⟩
  rw [hpart, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro h hh
    rw [Finset.mem_filter, Finset.mem_Icc] at hh
    exact line_count s h (by omega)
  · intro h1 _ h2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [Finset.mem_filter] at hz1 hz2
    exact hne (hz1.2.symm.trans hz2.2)

private lemma count_class_01_of_dvd {s p q : ℕ} (hp : 2 ≤ p) (hs : s = q * p) :
    ((L1Ball s).filter (fun z => (z.1 : ZMod p) = 0 ∧ (z.2 : ZMod p) = 1)).card = 2 * q ^ 2 := by
  haveI : NeZero p := ⟨by omega⟩
  let S := (L1Ball s).filter (fun z => (z.1 : ZMod p) = 0 ∧ (z.2 : ZMod p) = 1)
  -- Biject S with {(i, j) : ℤ × ℤ | |i| ≤ q ∧ -(q - |i|) ≤ j ∧ j ≤ (q - |i|) - 1}
  let T := (Finset.Icc (-(q : ℤ)) (q : ℤ)).biUnion (fun i =>
    (Finset.Ico (-((q : ℤ) - (i.natAbs : ℤ))) ((q : ℤ) - (i.natAbs : ℤ))).image (fun j => (i, j)))
  have hST : S.card = T.card := by
    apply Finset.card_bij (fun z _ => (z.1 / (p : ℤ), (z.2 - 1) / (p : ℤ)))
    · intro z hz
      rw [Finset.mem_filter, mem_L1Ball] at hz
      have h1 : ((p : ℤ) ∣ z.1) := (ZMod.intCast_zmod_eq_zero_iff_dvd z.1 p).mp hz.2.1
      have h2 : ((p : ℤ) ∣ z.2 - 1) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one, hz.2.2, sub_self]
      rcases h1 with ⟨i, hi⟩
      rcases h2 with ⟨j, hj⟩
      have hdi : z.1 / (p : ℤ) = i := by rw [hi, mul_comm]; exact Int.mul_ediv_cancel i (by omega)
      have hdj : (z.2 - 1) / (p : ℤ) = j := by rw [hj, mul_comm]; exact Int.mul_ediv_cancel j (by omega)
      rw [hdi, hdj]
      simp only [T, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.mem_Ico]
      have hbound : (i.natAbs : ℤ) * (p : ℤ) + ((p : ℤ) * j + 1).natAbs ≤ (q : ℤ) * (p : ℤ) := by
        have hz1 : z.1.natAbs = p * i.natAbs := by rw [hi, Int.natAbs_mul, Int.natAbs_natCast]
        have hz2 : z.2 = (p : ℤ) * j + 1 := by omega
        have hnat : p * i.natAbs + ((p : ℤ) * j + 1).natAbs ≤ q * p := by
          rw [← hz1, ← hz2, ← hs]; exact hz.1
        have hnat' : (p : ℤ) * (i.natAbs : ℤ) + (((p : ℤ) * j + 1).natAbs : ℤ) ≤ (q : ℤ) * (p : ℤ) := by
          exact_mod_cast hnat
        linarith
      have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
      have hi_le : (i.natAbs : ℤ) ≤ (q : ℤ) := by nlinarith
      have hj_abs : ((p : ℤ) * j + 1).natAbs ≤ ((q : ℤ) - (i.natAbs : ℤ)) * (p : ℤ) := by nlinarith
      have hja1 : -(((q : ℤ) - (i.natAbs : ℤ)) * (p : ℤ)) ≤ (p : ℤ) * j + 1 := by
        have := neg_abs_le ((p : ℤ) * j + 1); rw [← Int.natCast_natAbs] at this; linarith
      have hja2 : (p : ℤ) * j + 1 ≤ ((q : ℤ) - (i.natAbs : ℤ)) * (p : ℤ) := by
        have := le_abs_self ((p : ℤ) * j + 1); rw [← Int.natCast_natAbs] at this; linarith
      refine ⟨i, ⟨?_, ?_⟩, j, ⟨?_, ?_⟩, rfl⟩
      · have := neg_abs_le i; rw [← Int.natCast_natAbs] at this; linarith
      · have := le_abs_self i; rw [← Int.natCast_natAbs] at this; linarith
      · nlinarith
      · nlinarith
    · intro z1 hz1 z2 hz2 heq
      rw [Finset.mem_filter] at hz1 hz2
      have h1a : ((p : ℤ) ∣ z1.1) := (ZMod.intCast_zmod_eq_zero_iff_dvd z1.1 p).mp hz1.2.1
      have h1b : ((p : ℤ) ∣ z1.2 - 1) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one, hz1.2.2, sub_self]
      have h2a : ((p : ℤ) ∣ z2.1) := (ZMod.intCast_zmod_eq_zero_iff_dvd z2.1 p).mp hz2.2.1
      have h2b : ((p : ℤ) ∣ z2.2 - 1) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one, hz2.2.2, sub_self]
      rcases h1a with ⟨i1, hi1⟩; rcases h1b with ⟨j1, hj1⟩
      rcases h2a with ⟨i2, hi2⟩; rcases h2b with ⟨j2, hj2⟩
      have hfi : i1 = i2 := by
        have := congrArg Prod.fst heq
        simp only [hi1, hi2] at this
        rwa [mul_comm (p : ℤ) i1, Int.mul_ediv_cancel _ (by omega),
          mul_comm (p : ℤ) i2, Int.mul_ediv_cancel _ (by omega)] at this
      have hfj : j1 = j2 := by
        have := congrArg Prod.snd heq
        simp only [hj1, hj2] at this
        rwa [mul_comm (p : ℤ) j1, Int.mul_ediv_cancel _ (by omega),
          mul_comm (p : ℤ) j2, Int.mul_ediv_cancel _ (by omega)] at this
      ext
      · rw [hi1, hi2, hfi]
      · have : z1.2 - 1 = z2.2 - 1 := by rw [hj1, hj2, hfj]
        omega
    · intro x hx
      simp only [T, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Finset.mem_Ico] at hx
      rcases hx with ⟨i, ⟨hi1, hi2⟩, j, ⟨hj1, hj2⟩, rfl⟩
      refine ⟨((p : ℤ) * i, (p : ℤ) * j + 1), ?_, ?_⟩
      · rw [Finset.mem_filter, mem_L1Ball]
        refine ⟨?_, ?_, ?_⟩
        · have hz1 : ((p : ℤ) * i).natAbs = p * i.natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
          rw [hz1, hs]
          have hpz : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
          have hlo : -(((q : ℤ) - (i.natAbs : ℤ)) * (p : ℤ)) ≤ (p : ℤ) * j + 1 := by nlinarith
          have hhi : (p : ℤ) * j + 1 ≤ ((q : ℤ) - (i.natAbs : ℤ)) * (p : ℤ) := by nlinarith
          have habs : (((p : ℤ) * j + 1).natAbs : ℤ) ≤ ((q : ℤ) - (i.natAbs : ℤ)) * (p : ℤ) := by
            rw [Int.natCast_natAbs]; exact abs_le.mpr ⟨hlo, hhi⟩
          have hsumz : (p : ℤ) * (i.natAbs : ℤ) + (((p : ℤ) * j + 1).natAbs : ℤ) ≤ (q : ℤ) * (p : ℤ) := by
            linarith
          exact_mod_cast hsumz
        · simp
        · simp
      · ext
        · dsimp only; rw [mul_comm (p : ℤ) i, Int.mul_ediv_cancel _ (by omega)]
        · dsimp only; rw [add_sub_cancel_right, mul_comm (p : ℤ) j, Int.mul_ediv_cancel _ (by omega)]
  rw [hST]
  rw [Finset.card_biUnion]
  · have hsum : ∑ i ∈ Finset.Icc (-(q : ℤ)) (q : ℤ),
        ((Finset.Ico (-((q : ℤ) - (i.natAbs : ℤ))) ((q : ℤ) - (i.natAbs : ℤ))).image (fun j => (i, j))).card =
        ∑ i ∈ Finset.Icc (-(q : ℤ)) (q : ℤ), 2 * (q - i.natAbs) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_Icc] at hi
      rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.snd h), Int.card_Ico]
      omega
    rw [hsum]
    have h2q : ∀ n : ℕ, ∑ i ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), 2 * (n - i.natAbs) = 2 * n ^ 2 := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        have hsplit : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
            insert (-((m + 1 : ℕ) : ℤ)) (insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
        have h1 : (m + 1) - (-((m + 1 : ℕ) : ℤ)).natAbs = 0 := by omega
        have h2 : (m + 1) - ((m + 1 : ℕ) : ℤ).natAbs = 0 := by omega
        rw [h1, h2]
        have h3 : ∑ x ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), 2 * (m + 1 - x.natAbs) =
            ∑ x ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), (2 * (m - x.natAbs) + 2) := by
          apply Finset.sum_congr rfl
          intro x hx; rw [Finset.mem_Icc] at hx; omega
        rw [h3, Finset.sum_add_distrib, ih, Finset.sum_const, Int.card_Icc]
        have hcard : ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 := by omega
        rw [hcard, smul_eq_mul]
        ring
    exact h2q q
  · intro i1 _ i2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
    exact hne (congrArg Prod.fst h).symm

private lemma card_L1Ball (q : ℕ) : (L1Ball q).card = 2 * q ^ 2 + 2 * q + 1 := by
  have hpart : L1Ball q = (Finset.Icc (-(q : ℤ)) (q : ℤ)).biUnion
      (fun h => (L1Ball q).filter (fun z => z.1 + z.2 = h)) := by
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, mem_L1Ball]
    exact ⟨fun hz => ⟨z.1 + z.2, ⟨by omega, by omega⟩, hz, rfl⟩, fun ⟨_, _, hz, _⟩ => hz⟩
  rw [hpart, Finset.card_biUnion]
  · have hsum : ∑ h ∈ Finset.Icc (-(q : ℤ)) (q : ℤ),
        ((L1Ball q).filter (fun z => z.1 + z.2 = h)).card =
        ∑ h ∈ Finset.Icc (-(q : ℤ)) (q : ℤ), (if (h - q) % 2 = 0 then q + 1 else q) := by
      apply Finset.sum_congr rfl
      intro h hh; rw [Finset.mem_Icc] at hh; exact line_count q h (by omega)
    rw [hsum]
    have hsplit : ∑ h ∈ Finset.Icc (-(q : ℤ)) (q : ℤ), (if (h - q) % 2 = 0 then q + 1 else q) =
        ∑ h ∈ Finset.Icc (-(q : ℤ)) (q : ℤ), (q + if (h - q) % 2 = 0 then 1 else 0) := by
      apply Finset.sum_congr rfl; intro h _; split_ifs <;> omega
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Int.card_Icc, smul_eq_mul]
    have hcard : ((q : ℤ) + 1 - -(q : ℤ)).toNat = 2 * q + 1 := by omega
    rw [hcard]
    have hev : (∑ h ∈ Finset.Icc (-(q : ℤ)) (q : ℤ), if (h - q) % 2 = 0 then 1 else 0) = q + 1 := by
      rw [Finset.sum_boole]
      have hbij : ((Finset.Icc (-(q : ℤ)) (q : ℤ)).filter (fun h : ℤ => (h - q) % 2 = 0)).card =
          (Finset.range (q + 1)).card := by
        apply Finset.card_bij (fun h _ => ((h + (q : ℤ)) / 2).toNat)
        · intro h hh; rw [Finset.mem_filter, Finset.mem_Icc] at hh; rw [Finset.mem_range]; omega
        · intro h1 hh1 h2 hh2 heq; rw [Finset.mem_filter, Finset.mem_Icc] at hh1 hh2; omega
        · intro k hk; rw [Finset.mem_range] at hk
          refine ⟨2 * (k : ℤ) - (q : ℤ), ?_, by omega⟩
          rw [Finset.mem_filter, Finset.mem_Icc]; omega
      simpa using hbij
    rw [hev]
    ring
  · intro h1 _ h2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [Finset.mem_filter] at hz1 hz2
    exact hne (hz1.2.symm.trans hz2.2)

private lemma count_class_00_le {s p q : ℕ} (hp : 0 < p) (hsq : s < (q + 1) * p) :
    ((L1Ball s).filter (fun z => (z.1 : ZMod p) = 0 ∧ (z.2 : ZMod p) = 0)).card ≤
      2 * q ^ 2 + 2 * q + 1 := by
  haveI : NeZero p := ⟨by omega⟩
  rw [← card_L1Ball q]
  let S := (L1Ball s).filter (fun z => (z.1 : ZMod p) = 0 ∧ (z.2 : ZMod p) = 0)
  have hle : S.card ≤ (L1Ball q).card := by
    let f : ℤ × ℤ → ℤ × ℤ := fun z => (z.1 / (p : ℤ), z.2 / (p : ℤ))
    have hinj : Set.InjOn f S := by
      intro z1 hz1 z2 hz2 heq
      rw [Finset.mem_coe, Finset.mem_filter] at hz1 hz2
      have h1a := (ZMod.intCast_zmod_eq_zero_iff_dvd z1.1 p).mp hz1.2.1
      have h1b := (ZMod.intCast_zmod_eq_zero_iff_dvd z1.2 p).mp hz1.2.2
      have h2a := (ZMod.intCast_zmod_eq_zero_iff_dvd z2.1 p).mp hz2.2.1
      have h2b := (ZMod.intCast_zmod_eq_zero_iff_dvd z2.2 p).mp hz2.2.2
      rcases h1a with ⟨i1, hi1⟩; rcases h1b with ⟨j1, hj1⟩
      rcases h2a with ⟨i2, hi2⟩; rcases h2b with ⟨j2, hj2⟩
      have hfi : i1 = i2 := by
        have := congrArg Prod.fst heq; dsimp only [f] at this; rw [hi1, hi2] at this
        rwa [mul_comm (p : ℤ) i1, Int.mul_ediv_cancel _ (by omega),
          mul_comm (p : ℤ) i2, Int.mul_ediv_cancel _ (by omega)] at this
      have hfj : j1 = j2 := by
        have := congrArg Prod.snd heq; dsimp only [f] at this; rw [hj1, hj2] at this
        rwa [mul_comm (p : ℤ) j1, Int.mul_ediv_cancel _ (by omega),
          mul_comm (p : ℤ) j2, Int.mul_ediv_cancel _ (by omega)] at this
      ext
      · rw [hi1, hi2, hfi]
      · rw [hj1, hj2, hfj]
    have hsub : S.image f ⊆ L1Ball q := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
      rw [Finset.mem_filter, mem_L1Ball] at hz
      rw [mem_L1Ball]
      have h1a := (ZMod.intCast_zmod_eq_zero_iff_dvd z.1 p).mp hz.2.1
      have h1b := (ZMod.intCast_zmod_eq_zero_iff_dvd z.2 p).mp hz.2.2
      rcases h1a with ⟨i, hi⟩; rcases h1b with ⟨j, hj⟩
      have hfi : (f z).1 = i := by dsimp only [f]; rw [hi, mul_comm, Int.mul_ediv_cancel _ (by omega)]
      have hfj : (f z).2 = j := by dsimp only [f]; rw [hj, mul_comm, Int.mul_ediv_cancel _ (by omega)]
      rw [hfi, hfj]
      have hz1 : z.1.natAbs = p * i.natAbs := by rw [hi, Int.natAbs_mul, Int.natAbs_natCast]
      have hz2 : z.2.natAbs = p * j.natAbs := by rw [hj, Int.natAbs_mul, Int.natAbs_natCast]
      have hmul : p * (i.natAbs + j.natAbs) < p * (q + 1) := by
        calc p * (i.natAbs + j.natAbs) = z.1.natAbs + z.2.natAbs := by rw [mul_add, hz1, hz2]
          _ ≤ s := hz.1
          _ < (q + 1) * p := hsq
          _ = p * (q + 1) := mul_comm _ _
      have := Nat.lt_of_mul_lt_mul_left hmul
      omega
    calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (L1Ball q).card := Finset.card_le_card hsub
  exact hle

private lemma case_d_line_sum {s p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (hp3 : 3 ≤ p)
    (hr1 : 1 ≤ s % p) (hr2 : s % p ≤ p - 2) :
    ((L1Ball s).filter (fun z => ((z.1 + z.2 : ℤ) : ZMod p) = ((s + 2 : ℤ) : ZMod p))).card =
      (2 * (s / p) + (if p ≤ 2 * (s % p) + 2 then 1 else 0)) * s + (s / p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let q := s / p
  let r := s % p
  have hsqr : s = q * p + r := by rw [mul_comm]; exact (Nat.div_add_mod s p).symm
  have hrlt : r < p := Nat.mod_lt s hp.pos
  rw [sum_line_count]
  let δ : ℕ := if p ≤ 2 * r + 2 then 1 else 0
  let T : ℕ := 2 * q + δ
  let Hd := (Finset.Icc (-(s : ℤ)) (s : ℤ)).filter (fun x : ℤ => (x : ZMod p) = ((s + 2 : ℤ) : ZMod p))
  have hHd : Hd = (Finset.Icc (1 : ℕ) T).image (fun t : ℕ => (s : ℤ) + 2 - (t : ℤ) * (p : ℤ)) := by
    ext x
    simp only [Hd, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hmod⟩
      have hdvd : ((p : ℤ) ∣ ((s : ℤ) + 2) - x) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_add, Int.cast_natCast,
          Int.cast_ofNat, hmod]
        simp
      rcases hdvd with ⟨t, ht⟩
      have htpos : 1 ≤ t := by nlinarith
      have htle : t ≤ (T : ℤ) := by
        dsimp only [T, δ]
        have hsqrz : (s : ℤ) = (q : ℤ) * (p : ℤ) + (r : ℤ) := by exact_mod_cast hsqr
        have hr2z : (r : ℤ) ≤ (p : ℤ) - 2 := by omega
        split_ifs with hcond
        · have : ((2 * q + 1 : ℕ) : ℤ) = 2 * (q : ℤ) + 1 := by push_cast; ring
          rw [this]; nlinarith
        · have hnot : 2 * (r : ℤ) + 2 < (p : ℤ) := by omega
          have : ((2 * q + 0 : ℕ) : ℤ) = 2 * (q : ℤ) := by push_cast; ring
          rw [this]; nlinarith
      refine ⟨t.toNat, ⟨by omega, by omega⟩, ?_⟩
      have ht_eq : (t.toNat : ℤ) = t := Int.toNat_of_nonneg (by omega)
      rw [ht_eq]; linarith
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      have htp_le : (t : ℤ) * (p : ℤ) ≤ (T : ℤ) * (p : ℤ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast ht2) (by omega)
      have hsqrz : (s : ℤ) = (q : ℤ) * (p : ℤ) + (r : ℤ) := by exact_mod_cast hsqr
      have hTp : (T : ℤ) * (p : ℤ) ≤ 2 * (s : ℤ) + 2 := by
        dsimp only [T, δ]
        split_ifs with hc
        · have hcz : (p : ℤ) ≤ 2 * (r : ℤ) + 2 := by exact_mod_cast hc
          have : ((2 * q + 1 : ℕ) : ℤ) * (p : ℤ) = 2 * ((q : ℤ) * (p : ℤ)) + (p : ℤ) := by
            push_cast; ring
          rw [this]; linarith
        · have : ((2 * q + 0 : ℕ) : ℤ) * (p : ℤ) = 2 * ((q : ℤ) * (p : ℤ)) := by
            push_cast; ring
          rw [this]; linarith
      have htp_ge : (p : ℤ) ≤ (t : ℤ) * (p : ℤ) := by
        have : (1 : ℤ) * (p : ℤ) ≤ (t : ℤ) * (p : ℤ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast ht1) (by omega)
        linarith
      refine ⟨⟨by linarith, by omega⟩, by simp⟩
  change ∑ x ∈ Hd, (if (x - s) % 2 = 0 then s + 1 else s) = T * s + q
  rw [hHd, Finset.sum_image (fun a _ b _ hab => by nlinarith)]
  have hsp : ∑ t ∈ Finset.Icc 1 T,
      (if (((s : ℤ) + 2 - (t : ℤ) * (p : ℤ)) - (s : ℤ)) % 2 = 0 then s + 1 else s) =
      ∑ t ∈ Finset.Icc 1 T,
        (s + if (((s : ℤ) + 2 - (t : ℤ) * (p : ℤ)) - (s : ℤ)) % 2 = 0 then 1 else 0) := by
    apply Finset.sum_congr rfl; intro t _; split_ifs <;> omega
  rw [hsp, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
  have hcard : T + 1 - 1 = T := by omega
  rw [hcard]
  have hev : (∑ t ∈ Finset.Icc 1 T,
      if (((s : ℤ) + 2 - (t : ℤ) * (p : ℤ)) - (s : ℤ)) % 2 = 0 then 1 else 0) = q := by
    rw [Finset.sum_boole, Nat.cast_id]
    have hpar : ∀ t : ℕ, (((s : ℤ) + 2 - (t : ℤ) * (p : ℤ)) - (s : ℤ)) % 2 = 0 ↔ t % 2 = 0 := by
      intro t
      have hp2z : (p : ℤ) = 2 * ((p / 2 : ℕ) : ℤ) + 1 := by omega
      have hrew : ((s : ℤ) + 2 - (t : ℤ) * (p : ℤ)) - (s : ℤ) =
          2 * (1 - (t : ℤ) * ((p / 2 : ℕ) : ℤ)) - (t : ℤ) := by rw [hp2z]; ring
      rw [hrew]; omega
    have hbij : ((Finset.Icc (1 : ℕ) T).filter
        (fun t : ℕ => (((s : ℤ) + 2 - (t : ℤ) * (p : ℤ)) - (s : ℤ)) % 2 = 0)).card =
        (Finset.range q).card := by
      apply Finset.card_bij (fun t _ => t / 2 - 1)
      · intro t ht; rw [Finset.mem_filter, Finset.mem_Icc, hpar] at ht
        rw [Finset.mem_range]; dsimp only [T, δ] at ht; split_ifs at ht <;> omega
      · intro t1 ht1 t2 ht2 heq
        rw [Finset.mem_filter, Finset.mem_Icc, hpar] at ht1 ht2; omega
      · intro k hk; rw [Finset.mem_range] at hk
        refine ⟨2 * (k + 1), ?_, by omega⟩
        rw [Finset.mem_filter, Finset.mem_Icc, hpar]
        dsimp only [T, δ]; split_ifs <;> omega
    simpa using hbij
  rw [hev]

private lemma upper_bound_case_d {s p N : ℕ} (hs : 3 ≤ s) (hp : p.Prime)
    (hp2 : p ^ 2 ∣ N) (hp_odd : p % 2 = 1) (hp3 : 3 ≤ p)
    (hL : ∀ i : ZMod p,
      N ≤ p * ((L1Ball s).filter (fun z => ((z.1 + z.2 : ℤ) : ZMod p) = i)).card)
    (hr1 : 1 ≤ s % p) (hr2 : s % p ≤ p - 2)
    (h2s2_le_M : 2 * s ^ 2 ≤
      if Nat.Prime (2 * s + 1) then 2 * s ^ 2
      else 2 * s ^ 2 + 2 * s - ((Nat.minFac (2 * s + 1)) ^ 2 - 1) / 2) :
    N ≤ if Nat.Prime (2 * s + 1) then 2 * s ^ 2
        else 2 * s ^ 2 + 2 * s - ((Nat.minFac (2 * s + 1)) ^ 2 - 1) / 2 := by
  let q := s / p
  let r := s % p
  have hsqr : s = q * p + r := by rw [mul_comm]; exact (Nat.div_add_mod s p).symm
  let δ : ℕ := if p ≤ 2 * r + 2 then 1 else 0
  let T : ℕ := 2 * q + δ
  have h : N ≤ p * (T * s + q) := by
    have h1 := hL ((s + 2 : ℤ) : ZMod p)
    rwa [case_d_line_sum hp hp_odd hp3 hr1 hr2] at h1
  -- Analyze δ = 0, δ = 1 with 2r > p - 1, and δ = 1 with 2r = p - 1
  by_cases hcond : p ≤ 2 * r + 2
  · have hδ : δ = 1 := if_pos hcond
    by_cases hrmid : 2 * r + 1 = p
    · -- p ∣ 2s + 1
      have hpdvd : p ∣ 2 * s + 1 := ⟨2 * q + 1, by
        calc 2 * s + 1 = 2 * (q * p + r) + 1 := by rw [hsqr]
          _ = 2 * q * p + (2 * r + 1) := by ring
          _ = 2 * q * p + p := by rw [hrmid]
          _ = p * (2 * q + 1) := by ring⟩
      have hr_eq : (p - 1) / 2 = r := by omega
      have hpN : p * (T * s + q) = 2 * s ^ 2 + 2 * s - (p - 1) / 2 := by
        have hT : T = 2 * q + 1 := by omega
        have hadd : p * (T * s + q) + r = 2 * s ^ 2 + 2 * s := by
          calc p * (T * s + q) + r
              = p * ((2 * q + 1) * s + q) + r := by rw [hT]
            _ = (2 * (q * p) + p) * s + (q * p + r) := by ring
            _ = (2 * (q * p) + (2 * r + 1)) * s + (q * p + r) := by rw [hrmid]
            _ = (2 * (q * p + r) + 1) * s + (q * p + r) := by ring
            _ = (2 * s + 1) * s + s := by rw [← hsqr]
            _ = 2 * s ^ 2 + 2 * s := by ring
        rw [hr_eq]; omega
      let Mp := 2 * s ^ 2 + 2 * s - (p ^ 2 - 1) / 2
      have hMp_dvd : p ^ 2 ∣ Mp := by
        refine ⟨2 * q ^ 2 + 2 * q, ?_⟩
        have h2p2 : 2 * ((p ^ 2 - 1) / 2) = p ^ 2 - 1 := by
          have : p ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, hp_odd]
          omega
        have hpt : p * (2 * q + 1) = 2 * s + 1 := by
          calc p * (2 * q + 1) = 2 * (q * p) + p := by ring
            _ = 2 * (q * p) + (2 * r + 1) := by rw [hrmid]
            _ = 2 * (q * p + r) + 1 := by ring
            _ = 2 * s + 1 := by rw [← hsqr]
        have hmul2 : 2 * (p ^ 2 * (2 * q ^ 2 + 2 * q)) + (p ^ 2 - 1) = 4 * s ^ 2 + 4 * s := by
          have h1 : 2 * (p ^ 2 * (2 * q ^ 2 + 2 * q)) + p ^ 2 = (p * (2 * q + 1)) ^ 2 := by ring
          have h2 : (2 * s + 1) ^ 2 = 4 * s ^ 2 + 4 * s + 1 := by ring
          have h3 : 1 ≤ p ^ 2 := by nlinarith
          rw [hpt, h2] at h1
          omega
        dsimp only [Mp]
        omega
      have hNleMp : N ≤ Mp := by
        rcases hp2 with ⟨a, rfl⟩
        rcases hMp_dvd with ⟨b, hb⟩
        have hlt : p ^ 2 * a < p ^ 2 * (b + 1) := by
          calc p ^ 2 * a ≤ p * (T * s + q) := h
            _ = 2 * s ^ 2 + 2 * s - (p - 1) / 2 := hpN
            _ < Mp + p ^ 2 := by
                dsimp only [Mp]
                have hle1 : (p ^ 2 - 1) / 2 ≤ 2 * s ^ 2 + 2 * s := by
                  have hpt : p ≤ 2 * s + 1 := by
                    calc p = 2 * r + 1 := hrmid.symm
                      _ ≤ 2 * s + 1 := by omega
                  have hpsq : p ^ 2 ≤ (2 * s + 1) ^ 2 := Nat.pow_le_pow_left hpt 2
                  have : (2 * s + 1) ^ 2 = 4 * s ^ 2 + 4 * s + 1 := by ring
                  omega
                have hlt1 : (p ^ 2 - 1) / 2 < (p - 1) / 2 + p ^ 2 := by
                  have : p ^ 2 ≤ 2 * p ^ 2 := by omega
                  omega
                omega
            _ = p ^ 2 * (b + 1) := by rw [hb]; ring
        have hab : a < b + 1 := Nat.lt_of_mul_lt_mul_left hlt
        rw [hb]
        exact Nat.mul_le_mul_left _ (by omega)
      split_ifs with hpr
      · have hpeq : p = 2 * s + 1 := (hpr.eq_one_or_self_of_dvd p hpdvd).resolve_left hp.ne_one
        have hMp0 : Mp = 0 := by
          dsimp only [Mp]
          have : (p ^ 2 - 1) / 2 = 2 * s ^ 2 + 2 * s := by
            rw [hpeq]
            have : (2 * s + 1) ^ 2 - 1 = 2 * (2 * s ^ 2 + 2 * s) := by
              have : (2 * s + 1) ^ 2 = 2 * (2 * s ^ 2 + 2 * s) + 1 := by ring
              omega
            rw [this]
            exact Nat.mul_div_right _ (by omega)
          omega
        omega
      · have hmin_le : Nat.minFac (2 * s + 1) ≤ p := Nat.minFac_le_of_dvd hp.two_le hpdvd
        have hsq_le : (Nat.minFac (2 * s + 1)) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hmin_le 2
        have hdiv_le : ((Nat.minFac (2 * s + 1)) ^ 2 - 1) / 2 ≤ (p ^ 2 - 1) / 2 := by omega
        dsimp only [Mp] at hNleMp
        omega
    · have h2r : p + 1 ≤ 2 * r := by omega
      have hbound : p * (T * s + q) ≤ 2 * s ^ 2 := by
        have hT : T = 2 * q + 1 := by omega
        have h2r_sub : p + 1 + (2 * r - p - 1) = 2 * r := by omega
        have h1 : p * (T * s + q) + (2 * r - p - 1) * s + r + s = 2 * s ^ 2 + s := by
          calc p * (T * s + q) + (2 * r - p - 1) * s + r + s
              = (2 * (q * p) + (p + 1 + (2 * r - p - 1))) * s + (q * p + r) := by rw [hT]; ring
            _ = (2 * (q * p) + 2 * r) * s + (q * p + r) := by rw [h2r_sub]
            _ = 2 * (q * p + r) * s + (q * p + r) := by ring
            _ = 2 * s * s + s := by rw [← hsqr]
            _ = 2 * s ^ 2 + s := by ring
        omega
      exact le_trans (le_trans h hbound) h2s2_le_M
  · have hδ : δ = 0 := if_neg hcond
    have hbound : p * (T * s + q) ≤ 2 * s ^ 2 := by
      have hT : T = 2 * q := by omega
      have h2r_sub : 1 + (2 * r - 1) = 2 * r := by omega
      have h1 : p * (T * s + q) + (2 * r - 1) * s + r + s = 2 * s ^ 2 + s := by
        calc p * (T * s + q) + (2 * r - 1) * s + r + s
            = (2 * (q * p) + (1 + (2 * r - 1))) * s + (q * p + r) := by rw [hT]; ring
          _ = (2 * (q * p) + 2 * r) * s + (q * p + r) := by rw [h2r_sub]
          _ = 2 * (q * p + r) * s + (q * p + r) := by ring
          _ = 2 * s * s + s := by rw [← hsqr]
          _ = 2 * s ^ 2 + s := by ring
      omega
    exact le_trans (le_trans h hbound) h2s2_le_M

private lemma upper_bound_for_prime {s p N : ℕ} (hs : 3 ≤ s) (hp : p.Prime)
    (hp2 : p ^ 2 ∣ N)
    (hR : ∀ r1 r2 : ZMod p,
      N ≤ p ^ 2 * ((L1Ball s).filter (fun z => (z.1 : ZMod p) = r1 ∧ (z.2 : ZMod p) = r2)).card)
    (hL : ∀ i : ZMod p,
      N ≤ p * ((L1Ball s).filter (fun z => ((z.1 + z.2 : ℤ) : ZMod p) = i)).card) :
    N ≤ if Nat.Prime (2 * s + 1) then 2 * s ^ 2
        else 2 * s ^ 2 + 2 * s - ((Nat.minFac (2 * s + 1)) ^ 2 - 1) / 2 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have h2s2_le_M : 2 * s ^ 2 ≤
      if Nat.Prime (2 * s + 1) then 2 * s ^ 2
      else 2 * s ^ 2 + 2 * s - ((Nat.minFac (2 * s + 1)) ^ 2 - 1) / 2 := by
    split_ifs with hpr
    · exact le_rfl
    · have hne1 : 2 * s + 1 ≠ 1 := by omega
      have hsq : (Nat.minFac (2 * s + 1)) ^ 2 ≤ 2 * s + 1 :=
        Nat.minFac_sq_le_self (by omega) hpr
      omega
  -- Case (a): p = 2
  by_cases hp2eq : p = 2
  · subst hp2eq
    have h := hL ((s + 1 : ℤ) : ZMod 2)
    rw [sum_line_count] at h
    have hcount : (∑ x ∈ (Finset.Icc (-(s : ℤ)) (s : ℤ)).filter
        (fun x : ℤ => (x : ZMod 2) = ((s + 1 : ℤ) : ZMod 2)),
        if (x - s) % 2 = 0 then s + 1 else s) = s ^ 2 := by
      have hconst : ∀ x ∈ (Finset.Icc (-(s : ℤ)) (s : ℤ)).filter
          (fun x : ℤ => (x : ZMod 2) = ((s + 1 : ℤ) : ZMod 2)),
          (if (x - s) % 2 = 0 then s + 1 else s) = s := by
        intro x hx
        rw [Finset.mem_filter] at hx
        have hmod : (((2 : ℕ) : ℤ) ∣ x - ((s : ℤ) + 1)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hx.2, sub_self]
        rw [if_neg (by omega)]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
      have hbij : ((Finset.Icc (-(s : ℤ)) (s : ℤ)).filter
          (fun x : ℤ => (x : ZMod 2) = ((s + 1 : ℤ) : ZMod 2))).card = (Finset.range s).card := by
        apply Finset.card_bij (fun x _ => ((x + (s : ℤ) - 1) / 2).toNat)
        · intro x hx
          rw [Finset.mem_filter, Finset.mem_Icc] at hx
          have hmod : (((2 : ℕ) : ℤ) ∣ x - ((s : ℤ) + 1)) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hx.2, sub_self]
          rw [Finset.mem_range]; omega
        · intro x1 hx1 x2 hx2 heq
          rw [Finset.mem_filter, Finset.mem_Icc] at hx1 hx2
          have h1 : (((2 : ℕ) : ℤ) ∣ x1 - ((s : ℤ) + 1)) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hx1.2, sub_self]
          have h2 : (((2 : ℕ) : ℤ) ∣ x2 - ((s : ℤ) + 1)) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hx2.2, sub_self]
          omega
        · intro k hk
          rw [Finset.mem_range] at hk
          refine ⟨2 * (k : ℤ) - (s : ℤ) + 1, ?_, by omega⟩
          rw [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          have : (2 * (k : ℤ) - (s : ℤ) + 1) - ((s : ℤ) + 1) = 2 * ((k : ℤ) - (s : ℤ)) := by ring
          have hd : ((2 : ℤ) ∣ (2 * (k : ℤ) - (s : ℤ) + 1) - ((s : ℤ) + 1)) := ⟨(k : ℤ) - (s : ℤ), this⟩
          have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hd
          rw [Int.cast_sub] at hz
          exact sub_eq_zero.mp hz
      rw [hbij, Finset.card_range, sq]
    rw [hcount] at h
    exact le_trans h h2s2_le_M
  -- Now p is an odd prime
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2eq)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  let q := s / p
  let r := s % p
  have hsqr : s = q * p + r := by rw [mul_comm]; exact (Nat.div_add_mod s p).symm
  have hrlt : r < p := Nat.mod_lt s hp.pos
  -- Case (b): r = 0
  by_cases hr0 : r = 0
  · have hsq : s = q * p := by omega
    have h := hR 0 1
    rw [count_class_01_of_dvd hp.two_le hsq] at h
    have heq : p ^ 2 * (2 * q ^ 2) = 2 * s ^ 2 := by rw [hsq]; ring
    rw [heq] at h
    exact le_trans h h2s2_le_M
  -- Case (c): r = p - 1
  by_cases hrp1 : r = p - 1
  · by_cases hp3eq : p = 3
    · subst hp3eq
      have h := hR 0 0
      have hle := count_class_00_le (s := s) (p := 3) (q := q) (by omega) (by omega)
      have hq1 : 1 ≤ q := by omega
      have h9 : 3 ^ 2 * (2 * q ^ 2 + 2 * q + 1) ≤ 2 * s ^ 2 := by
        have hs3 : s = 3 * q + 2 := by omega
        rw [hs3]; nlinarith
      exact le_trans (le_trans h (Nat.mul_le_mul_left _ hle)) (le_trans h9 h2s2_le_M)
    · have hp5 : 5 ≤ p := by omega
      have h := hL 0
      rw [sum_line_count] at h
      let H0 := (Finset.Icc (-(s : ℤ)) (s : ℤ)).filter (fun x : ℤ => (x : ZMod p) = 0)
      have hH0 : H0 = (Finset.Icc (-(q : ℤ)) (q : ℤ)).image (fun j : ℤ => j * (p : ℤ)) := by
        ext x
        simp only [H0, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
        constructor
        · rintro ⟨⟨hx1, hx2⟩, hmod⟩
          obtain ⟨j, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hmod
          refine ⟨j, ⟨?_, ?_⟩, mul_comm _ _⟩ <;> nlinarith
        · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
          refine ⟨⟨by nlinarith, by nlinarith⟩, by simp⟩
      change N ≤ p * ∑ x ∈ H0, (if (x - s) % 2 = 0 then s + 1 else s) at h
      rw [hH0, Finset.sum_image (fun a _ b _ hab => by nlinarith)] at h
      have hsum : (∑ j ∈ Finset.Icc (-(q : ℤ)) (q : ℤ),
          if (j * (p : ℤ) - (s : ℤ)) % 2 = 0 then s + 1 else s) = (2 * q + 1) * s + (q + 1) := by
        have hsp : ∑ j ∈ Finset.Icc (-(q : ℤ)) (q : ℤ),
            (if (j * (p : ℤ) - (s : ℤ)) % 2 = 0 then s + 1 else s) =
            ∑ j ∈ Finset.Icc (-(q : ℤ)) (q : ℤ),
              (s + if (j * (p : ℤ) - (s : ℤ)) % 2 = 0 then 1 else 0) := by
          apply Finset.sum_congr rfl; intro j _; split_ifs <;> omega
        rw [hsp, Finset.sum_add_distrib, Finset.sum_const, Int.card_Icc, smul_eq_mul]
        have hcard : ((q : ℤ) + 1 - -(q : ℤ)).toNat = 2 * q + 1 := by omega
        rw [hcard]
        have hev : (∑ j ∈ Finset.Icc (-(q : ℤ)) (q : ℤ),
            if (j * (p : ℤ) - (s : ℤ)) % 2 = 0 then 1 else 0) = q + 1 := by
          rw [Finset.sum_boole, Nat.cast_id]
          have hpar : ∀ j : ℤ, (j * (p : ℤ) - (s : ℤ)) % 2 = 0 ↔ (j - (q : ℤ)) % 2 = 0 := by
            intro j
            have hsqrz : (s : ℤ) = (q : ℤ) * (p : ℤ) + (r : ℤ) := by exact_mod_cast hsqr
            have hp2z : (p : ℤ) = 2 * ((p / 2 : ℕ) : ℤ) + 1 := by omega
            have hr2z : (r : ℤ) = 2 * ((p / 2 : ℕ) : ℤ) := by omega
            have hrew : j * (p : ℤ) - (s : ℤ) =
                2 * ((j - (q : ℤ)) * ((p / 2 : ℕ) : ℤ) - ((p / 2 : ℕ) : ℤ)) + (j - (q : ℤ)) := by
              rw [hsqrz, hp2z, hr2z]; ring
            rw [hrew]; omega
          have hbij : ((Finset.Icc (-(q : ℤ)) (q : ℤ)).filter
              (fun j => (j * (p : ℤ) - (s : ℤ)) % 2 = 0)).card = (Finset.range (q + 1)).card := by
            apply Finset.card_bij (fun j _ => ((j + (q : ℤ)) / 2).toNat)
            · intro j hj; rw [Finset.mem_filter, Finset.mem_Icc, hpar] at hj
              rw [Finset.mem_range]; omega
            · intro j1 hj1 j2 hj2 heq
              rw [Finset.mem_filter, Finset.mem_Icc, hpar] at hj1 hj2; omega
            · intro k hk; rw [Finset.mem_range] at hk
              refine ⟨2 * (k : ℤ) - (q : ℤ), ?_, by omega⟩
              rw [Finset.mem_filter, Finset.mem_Icc, hpar]; omega
          simpa using hbij
        rw [hev]
      rw [hsum] at h
      have hbound : p * ((2 * q + 1) * s + (q + 1)) ≤ 2 * s ^ 2 := by
        have hpq : q * p + p = s + 1 := by omega
        nlinarith
      exact le_trans (le_trans h hbound) h2s2_le_M
  -- Case (d): 1 ≤ r ≤ p - 2
  exact upper_bound_case_d hs hp hp2 hp_odd hp3 hL (by omega) (by omega) h2s2_le_M

private lemma noncyclic_zmod_prod {a b : ℕ} (ha : 2 ≤ a) (hb : 0 < b) (hab : a ∣ b) :
    ¬ IsAddCyclic (ZMod a × ZMod b) := by
  haveI : NeZero a := ⟨by omega⟩
  haveI : NeZero b := ⟨by omega⟩
  intro hcyc
  -- Every element g has b • g = 0, so card of cyclic group ≤ b, contradicting a * b > b
  rcases hcyc with ⟨g, hg⟩
  have hord : ∀ x : ZMod a × ZMod b, b • x = 0 := by
    intro x
    apply Prod.ext
    · change b • x.1 = 0
      rw [nsmul_eq_mul]
      rcases hab with ⟨c, rfl⟩
      simp
    · change b • x.2 = 0
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hsub : (Finset.univ : Finset (ZMod a × ZMod b)) ⊆
      (Finset.range b).image (fun k : ℕ => k • g) := by
    intro x _
    obtain ⟨k, rfl⟩ := hg x
    rw [Finset.mem_image]
    have hnn : 0 ≤ k % (b : ℤ) := Int.emod_nonneg k (by omega)
    have hlt : k % (b : ℤ) < (b : ℤ) := Int.emod_lt_of_pos k (by omega)
    refine ⟨(k % (b : ℤ)).toNat, Finset.mem_range.mpr (by omega), ?_⟩
    have hdiv : k = (b : ℤ) * (k / (b : ℤ)) + k % (b : ℤ) := (Int.mul_ediv_add_emod k b).symm
    calc ((k % (b : ℤ)).toNat) • g
        = (k % (b : ℤ)) • g := by rw [← natCast_zsmul, Int.toNat_of_nonneg hnn]
      _ = (k % (b : ℤ)) • g + (k / (b : ℤ)) • (b • g) := by rw [hord g, smul_zero, add_zero]
      _ = ((b : ℤ) * (k / (b : ℤ)) + k % (b : ℤ)) • g := by
          rw [add_smul, mul_comm (b : ℤ), mul_zsmul, natCast_zsmul, add_comm]
      _ = k • g := by rw [← hdiv]
  have hcard := Finset.card_le_card hsub
  have himg := Finset.card_image_le (s := Finset.range b) (f := fun k : ℕ => k • g)
  rw [Finset.card_univ, Fintype.card_prod, ZMod.card, ZMod.card] at hcard
  rw [Finset.card_range] at himg
  nlinarith

private lemma lower_bound_prime_case (s : ℕ) (hs : 3 ≤ s) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G),
      ¬ IsAddCyclic G ∧
      Fintype.card G = 2 * s ^ 2 ∧
      ∃ x y : G, ∀ g : G, ∃ a b : ℤ, a.natAbs + b.natAbs ≤ s ∧ a • x + b • y = g := by
  haveI : NeZero s := ⟨by omega⟩
  haveI : NeZero (2 * s) := ⟨by omega⟩
  refine ⟨ZMod s × ZMod (2 * s), inferInstance, inferInstance,
    noncyclic_zmod_prod (by omega) (by omega) ⟨2, by ring⟩, ?_, (0, 1), (1, 1), ?_⟩
  · rw [Fintype.card_prod, ZMod.card, ZMod.card]; ring
  · rintro ⟨u, v⟩
    let b1 : ℤ := (u.val : ℤ)
    have hb1 : 0 ≤ b1 ∧ b1 < s := ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt u)⟩
    let r : ℤ := ((v - (b1 : ZMod (2 * s))).val : ℤ)
    have hr : 0 ≤ r ∧ r < 2 * s := ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt _)⟩
    have hr_cast : (r : ZMod (2 * s)) = v - (b1 : ZMod (2 * s)) := by
      dsimp only [r]; simp
    have hb1_cast : (b1 : ZMod s) = u := by
      dsimp only [b1]; simp
    by_cases h1 : r ≤ (s : ℤ) - b1
    · refine ⟨r, b1, by omega, ?_⟩
      apply Prod.ext
      · change r • (0 : ZMod s) + b1 • (1 : ZMod s) = u
        simp [zsmul_eq_mul, hb1_cast]
      · change r • (1 : ZMod (2 * s)) + b1 • (1 : ZMod (2 * s)) = v
        simp [zsmul_eq_mul, hr_cast]
    · by_cases h2 : (s : ℤ) + b1 ≤ r
      · refine ⟨r - 2 * (s : ℤ), b1, by omega, ?_⟩
        apply Prod.ext
        · change (r - 2 * (s : ℤ)) • (0 : ZMod s) + b1 • (1 : ZMod s) = u
          simp [zsmul_eq_mul, hb1_cast]
        · change (r - 2 * (s : ℤ)) • (1 : ZMod (2 * s)) + b1 • (1 : ZMod (2 * s)) = v
          rw [zsmul_eq_mul, zsmul_eq_mul, mul_one, mul_one]
          simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, hr_cast]
          have h2s0 : (2 : ZMod (2 * s)) * (s : ZMod (2 * s)) = 0 := by
            have h0 : ((2 * s : ℕ) : ZMod (2 * s)) = 0 := ZMod.natCast_self (2 * s)
            rw [Nat.cast_mul, Nat.cast_ofNat] at h0
            exact h0
          rw [h2s0, sub_zero, sub_add_cancel]
      · refine ⟨r - (s : ℤ), b1 - (s : ℤ), by omega, ?_⟩
        apply Prod.ext
        · change (r - (s : ℤ)) • (0 : ZMod s) + (b1 - (s : ℤ)) • (1 : ZMod s) = u
          simp [zsmul_eq_mul, hb1_cast]
        · change (r - (s : ℤ)) • (1 : ZMod (2 * s)) + (b1 - (s : ℤ)) • (1 : ZMod (2 * s)) = v
          rw [zsmul_eq_mul, zsmul_eq_mul, mul_one, mul_one]
          simp only [Int.cast_sub, Int.cast_natCast, hr_cast]
          have h2s0 : (s : ZMod (2 * s)) + (s : ZMod (2 * s)) = 0 := by
            have h0 : ((2 * s : ℕ) : ZMod (2 * s)) = 0 := ZMod.natCast_self (2 * s)
            rw [Nat.cast_mul, Nat.cast_ofNat] at h0
            rw [← two_mul]
            exact h0
          calc v - (b1 : ZMod (2 * s)) - (s : ZMod (2 * s)) + ((b1 : ZMod (2 * s)) - (s : ZMod (2 * s)))
              = v - ((s : ZMod (2 * s)) + (s : ZMod (2 * s))) := by ring
            _ = v := by rw [h2s0, sub_zero]

private lemma lower_bound_composite_case (s : ℕ) (hs : 3 ≤ s) (hcomp : ¬ Nat.Prime (2 * s + 1)) :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G),
      ¬ IsAddCyclic G ∧
      Fintype.card G = 2 * s ^ 2 + 2 * s - ((Nat.minFac (2 * s + 1)) ^ 2 - 1) / 2 ∧
      ∃ x y : G, ∀ g : G, ∃ a b : ℤ, a.natAbs + b.natAbs ≤ s ∧ a • x + b • y = g := by
  let p := Nat.minFac (2 * s + 1)
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpdvd : p ∣ 2 * s + 1 := Nat.minFac_dvd (2 * s + 1)
  have hp_ne2 : p ≠ 2 := by
    intro h2; rw [h2] at hpdvd; rcases hpdvd with ⟨m, hm⟩; omega
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp_ne2)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  let t := (2 * s + 1) / p
  have hpt : p * t = 2 * s + 1 := Nat.mul_div_cancel' hpdvd
  have ht_odd : t % 2 = 1 := by
    have hmod : (p * t) % 2 = 1 := by rw [hpt]; omega
    rw [Nat.mul_mod, hp_odd] at hmod
    simp only [one_mul, Nat.mod_mod] at hmod
    exact hmod
  have ht3 : 3 ≤ t := by
    have hlt : p < 2 * s + 1 := lt_of_le_of_ne (Nat.minFac_le (by omega))
      (fun heq => hcomp (heq ▸ hp))
    have htne0 : t ≠ 0 := by intro h0; rw [h0, mul_zero] at hpt; omega
    have htne1 : t ≠ 1 := by intro h1; rw [h1, mul_one] at hpt; omega
    have htne2 : t ≠ 2 := by intro h2; rw [h2] at ht_odd; simp at ht_odd
    match t, htne0, htne1, htne2 with
    | 0, h0, _, _ => exact absurd rfl h0
    | 1, _, h1, _ => exact absurd rfl h1
    | 2, _, _, h2 => exact absurd rfl h2
    | _ + 3, _, _, _ => omega
  let u : ℕ := (t - 1) / 2
  let k : ℕ := (t ^ 2 - 1) / 2
  have hu2 : 2 * u + 1 = t := by omega
  have hk_eq : k = 2 * u * (u + 1) := by
    have ht2 : t ^ 2 - 1 = 2 * (2 * u * (u + 1)) := by
      have hsq : t ^ 2 = (2 * u + 1) ^ 2 := by rw [hu2]
      have hexp : (2 * u + 1) ^ 2 = 2 * (2 * u * (u + 1)) + 1 := by ring
      omega
    dsimp only [k]
    rw [ht2]
    exact Nat.mul_div_right _ (by omega)
  have hu_pos : 1 ≤ u := by omega
  have hk_pos : 0 < k := by rw [hk_eq]; nlinarith
  have hpk_pos : 0 < p * k := Nat.mul_pos hp.pos hk_pos
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero (p * k) := ⟨by omega⟩
  have hcard_eq : p * (p * k) = 2 * s ^ 2 + 2 * s - (p ^ 2 - 1) / 2 := by
    have hp_sq_le : p ^ 2 ≤ 2 * s + 1 := Nat.minFac_sq_le_self (by omega) hcomp
    have h2p2 : 2 * ((p ^ 2 - 1) / 2) = p ^ 2 - 1 := by
      have : p ^ 2 % 2 = 1 := by rw [sq, Nat.mul_mod, hp_odd]
      omega
    have h2k : 2 * k = t ^ 2 - 1 := by
      have hsq : t ^ 2 = (2 * u + 1) ^ 2 := by rw [hu2]
      have hexp : (2 * u + 1) ^ 2 = 2 * (2 * u * (u + 1)) + 1 := by ring
      rw [hk_eq, hsq, hexp]; omega
    have hsub : (p ^ 2 - 1) / 2 ≤ 2 * s ^ 2 + 2 * s := by
      have : 2 * s + 1 ≤ 2 * s ^ 2 + 2 * s := by nlinarith
      omega
    have hmul2 : 2 * (p * (p * k)) = 2 * (2 * s ^ 2 + 2 * s - (p ^ 2 - 1) / 2) := by
      have h1 : 2 * (p * (p * k)) = p ^ 2 * (t ^ 2 - 1) := by
        calc 2 * (p * (p * k)) = p ^ 2 * (2 * k) := by ring
          _ = p ^ 2 * (t ^ 2 - 1) := by rw [h2k]
      have h2 : p ^ 2 * t ^ 2 = (2 * s + 1) ^ 2 := by
        calc p ^ 2 * t ^ 2 = (p * t) ^ 2 := by ring
          _ = (2 * s + 1) ^ 2 := by rw [hpt]
      have h3 : (2 * s + 1) ^ 2 = 4 * s ^ 2 + 4 * s + 1 := by ring
      have h4 : p ^ 2 * (t ^ 2 - 1) + p ^ 2 = p ^ 2 * t ^ 2 := by
        rw [Nat.mul_sub, mul_one, Nat.sub_add_cancel (by nlinarith)]
      omega
    omega
  refine ⟨ZMod p × ZMod (p * k), inferInstance, inferInstance,
    noncyclic_zmod_prod hp.two_le hpk_pos ⟨k, rfl⟩, ?_,
    (1, (u : ZMod (p * k))), (1, ((u + 1 : ℕ) : ZMod (p * k))), ?_⟩
  · rw [Fintype.card_prod, ZMod.card, ZMod.card, hcard_eq]
  · rintro ⟨c, d⟩
    let rem : ℕ := (c + (s : ZMod p)).val
    have hrem_lt : rem < p := ZMod.val_lt _
    let h0 : ℤ := -(s : ℤ) + (rem : ℤ)
    have hh0_cast : (h0 : ZMod p) = c := by
      dsimp only [h0, rem]; simp
    let lo0 : ℤ := (u : ℤ) * h0 + (h0 - (s : ℤ) + 1) / 2
    let off : ℕ := (d - (lo0 : ZMod (p * k))).val
    have hoff_lt : off < p * k := ZMod.val_lt _
    let z : ℤ := lo0 + (off : ℤ)
    have hz_cast : (z : ZMod (p * k)) = d := by
      dsimp only [z, off]; simp
    have h2up : 2 * ((u : ℤ) * (p : ℤ)) = 2 * (s : ℤ) + 1 - (p : ℤ) := by
      have hnat : 2 * u * p + p = 2 * s + 1 := by
        calc 2 * u * p + p = p * (2 * u + 1) := by ring
          _ = p * t := by rw [hu2]
          _ = 2 * s + 1 := hpt
      zify at hnat; linarith
    have hup : (u : ℤ) * (p : ℤ) = (s : ℤ) - ((p : ℤ) - 1) / 2 := by omega
    have hstep : ∀ j : ℕ,
        let hj : ℤ := h0 + (j : ℤ) * (p : ℤ)
        let hj1 : ℤ := h0 + ((j + 1 : ℕ) : ℤ) * (p : ℤ)
        ((u : ℤ) * hj1 + (hj1 - (s : ℤ) + 1) / 2) =
          ((u : ℤ) * hj + (hj + (s : ℤ)) / 2) + 1 := by
      intro j
      have hdiff : (u : ℤ) * (h0 + ((j + 1 : ℕ) : ℤ) * (p : ℤ)) -
          (u : ℤ) * (h0 + (j : ℤ) * (p : ℤ)) = (u : ℤ) * (p : ℤ) := by push_cast; ring
      have harg : (h0 + ((j + 1 : ℕ) : ℤ) * (p : ℤ)) - (h0 + (j : ℤ) * (p : ℤ)) = (p : ℤ) := by
        push_cast; ring
      have hpm : (p : ℤ) % 2 = 1 := by exact_mod_cast hp_odd
      have hdiv : ((h0 + ((j + 1 : ℕ) : ℤ) * (p : ℤ)) - (s : ℤ) + 1) / 2 -
          ((h0 + (j : ℤ) * (p : ℤ)) + (s : ℤ)) / 2 = ((p : ℤ) + 1) / 2 - (s : ℤ) := by
        have : (h0 + ((j + 1 : ℕ) : ℤ) * (p : ℤ)) - (s : ℤ) + 1 =
            ((h0 + (j : ℤ) * (p : ℤ)) + (s : ℤ)) + ((p : ℤ) + 1 - 2 * (s : ℤ)) := by linarith
        rw [this]; omega
      have hpm2 : ((p : ℤ) + 1) / 2 - ((p : ℤ) - 1) / 2 = 1 := by omega
      linarith
    have hpk_nat : p * k = u * (2 * s + 1) + u * p := by
      calc p * k = p * (2 * u * (u + 1)) := by rw [hk_eq]
        _ = u * (p * (2 * u + 1)) + u * p := by ring
        _ = u * (p * t) + u * p := by rw [hu2]
        _ = u * (2 * s + 1) + u * p := by rw [hpt]
    have htop : lo0 + (p * k : ℤ) - 1 ≤
        (u : ℤ) * (h0 + ((t - 1 : ℕ) : ℤ) * (p : ℤ)) +
        ((h0 + ((t - 1 : ℕ) : ℤ) * (p : ℤ)) + (s : ℤ)) / 2 := by
      have hpk_z : ((p * k : ℕ) : ℤ) = (u : ℤ) * (2 * (s : ℤ) + 1) + (u : ℤ) * (p : ℤ) := by
        exact_mod_cast hpk_nat
      have ht1 : ((t - 1 : ℕ) : ℤ) = 2 * (u : ℤ) := by omega
      have h1 : (u : ℤ) * (h0 + ((t - 1 : ℕ) : ℤ) * (p : ℤ)) - (u : ℤ) * h0 =
          2 * (u : ℤ) * ((u : ℤ) * (p : ℤ)) := by rw [ht1]; ring
      have h2 : 2 * (u : ℤ) * ((u : ℤ) * (p : ℤ)) =
          (u : ℤ) * (2 * (s : ℤ) + 1) - (u : ℤ) * (p : ℤ) := by
        calc 2 * (u : ℤ) * ((u : ℤ) * (p : ℤ)) = (u : ℤ) * (2 * ((u : ℤ) * (p : ℤ))) := by ring
          _ = (u : ℤ) * (2 * (s : ℤ) + 1 - (p : ℤ)) := by rw [h2up]
          _ = (u : ℤ) * (2 * (s : ℤ) + 1) - (u : ℤ) * (p : ℤ) := by ring
      have h3 : (h0 + ((t - 1 : ℕ) : ℤ) * (p : ℤ)) + (s : ℤ) =
          (h0 - (s : ℤ) + 1) + (2 * ((u : ℤ) * (p : ℤ) + (s : ℤ)) - 1) := by rw [ht1]; ring
      have hdiv_aux : ∀ x y : ℤ, (x + (2 * y - 1)) / 2 ≥ x / 2 + y - 1 := by
        intro x y; omega
      have h4 : ((h0 + ((t - 1 : ℕ) : ℤ) * (p : ℤ)) + (s : ℤ)) / 2 - (h0 - (s : ℤ) + 1) / 2 ≥
          (u : ℤ) * (p : ℤ) + (s : ℤ) - 1 := by
        rw [h3]
        have := hdiv_aux (h0 - (s : ℤ) + 1) ((u : ℤ) * (p : ℤ) + (s : ℤ))
        linarith
      have hup_le_s : (u : ℤ) * (p : ℤ) ≤ (s : ℤ) := by omega
      dsimp only [lo0]
      linarith
    have hex_j : ∃ j < t,
        (u : ℤ) * (h0 + (j : ℤ) * (p : ℤ)) + ((h0 + (j : ℤ) * (p : ℤ)) - (s : ℤ) + 1) / 2 ≤ z ∧
        z ≤ (u : ℤ) * (h0 + (j : ℤ) * (p : ℤ)) + ((h0 + (j : ℤ) * (p : ℤ)) + (s : ℤ)) / 2 := by
      have haux : ∀ m : ℕ, m ≤ t →
          z ≤ (u : ℤ) * (h0 + ((m - 1 : ℕ) : ℤ) * (p : ℤ)) +
              ((h0 + ((m - 1 : ℕ) : ℤ) * (p : ℤ)) + (s : ℤ)) / 2 →
          1 ≤ m →
          ∃ j < m,
            (u : ℤ) * (h0 + (j : ℤ) * (p : ℤ)) + ((h0 + (j : ℤ) * (p : ℤ)) - (s : ℤ) + 1) / 2 ≤ z ∧
            z ≤ (u : ℤ) * (h0 + (j : ℤ) * (p : ℤ)) + ((h0 + (j : ℤ) * (p : ℤ)) + (s : ℤ)) / 2 := by
        intro m
        induction m with
        | zero => intro _ _ h1; omega
        | succ m ih =>
          intro hmle hzle _
          by_cases hm0 : m = 0
          · subst hm0
            refine ⟨0, by omega, ?_, by simpa using hzle⟩
            simp only [Nat.cast_zero, zero_mul, add_zero]
            dsimp only [z, lo0]; omega
          · by_cases hzlo :
                (u : ℤ) * (h0 + (m : ℤ) * (p : ℤ)) +
                  ((h0 + (m : ℤ) * (p : ℤ)) - (s : ℤ) + 1) / 2 ≤ z
            · exact ⟨m, by omega, hzlo, by simpa using hzle⟩
            · have hprev := hstep (m - 1)
              have hm1 : (m - 1) + 1 = m := by omega
              rw [hm1] at hprev
              obtain ⟨j, hjm, h1, h2⟩ := ih (by omega) (by omega) (by omega)
              exact ⟨j, by omega, h1, h2⟩
      exact haux t le_rfl (by dsimp only [z]; linarith) (by omega)
    rcases hex_j with ⟨j, hjt, hzlo, hzhi⟩
    let h : ℤ := h0 + (j : ℤ) * (p : ℤ)
    let b : ℤ := z - (u : ℤ) * h
    let a : ℤ := h - b
    have hh_ge : -(s : ℤ) ≤ h := by
      have : (0 : ℤ) ≤ (j : ℤ) * (p : ℤ) := by positivity
      dsimp only [h, h0]; linarith
    have hh_le : h ≤ (s : ℤ) := by
      have hjle : (j : ℤ) ≤ (t : ℤ) - 1 := by omega
      have hp0 : (0 : ℤ) ≤ (p : ℤ) := by positivity
      have hjp : (j : ℤ) * (p : ℤ) ≤ ((t : ℤ) - 1) * (p : ℤ) := mul_le_mul_of_nonneg_right hjle hp0
      have hptz : (t : ℤ) * (p : ℤ) = 2 * (s : ℤ) + 1 := by
        have : t * p = 2 * s + 1 := by rw [mul_comm, hpt]
        exact_mod_cast this
      have hremz : (rem : ℤ) ≤ (p : ℤ) - 1 := by omega
      have hsubp : ((t : ℤ) - 1) * (p : ℤ) = (t : ℤ) * (p : ℤ) - (p : ℤ) := by ring
      dsimp only [h, h0]; linarith
    have hb_lo : (h - (s : ℤ) + 1) / 2 ≤ b := by dsimp only [b, h]; linarith
    have hb_hi : b ≤ (h + (s : ℤ)) / 2 := by dsimp only [b, h]; linarith
    have hab_bound : a.natAbs + b.natAbs ≤ s := by
      have hab_aux : ∀ (s0 : ℕ) (h1 b1 : ℤ),
          -(s0 : ℤ) ≤ h1 → h1 ≤ (s0 : ℤ) →
          (h1 - (s0 : ℤ) + 1) / 2 ≤ b1 → b1 ≤ (h1 + (s0 : ℤ)) / 2 →
          (h1 - b1).natAbs + b1.natAbs ≤ s0 := by
        intro s0 h1 b1 _ _ _ _; omega
      exact hab_aux s h b hh_ge hh_le hb_lo hb_hi
    refine ⟨a, b, hab_bound, ?_⟩
    apply Prod.ext
    · change a • (1 : ZMod p) + b • (1 : ZMod p) = c
      rw [zsmul_eq_mul, zsmul_eq_mul, mul_one, mul_one, ← Int.cast_add,
        show a + b = h by dsimp only [a]; ring]
      dsimp only [h]
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self,
        mul_zero, add_zero, hh0_cast]
    · change a • (u : ZMod (p * k)) + b • ((u + 1 : ℕ) : ZMod (p * k)) = d
      rw [zsmul_eq_mul, zsmul_eq_mul]
      have hz_eq : a * (u : ℤ) + b * ((u + 1 : ℕ) : ℤ) = z := by
        dsimp only [a, b]; push_cast; ring
      have hcast := congrArg (Int.cast (R := ZMod (p * k))) hz_eq
      rw [Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast] at hcast
      rw [hcast, hz_cast]

theorem main (s : ℕ) (hs : 3 ≤ s) :
    let M : ℕ :=
      if Nat.Prime (2 * s + 1) then 2 * s ^ 2
      else 2 * s ^ 2 + 2 * s - ((Nat.minFac (2 * s + 1)) ^ 2 - 1) / 2
    (∀ (G : Type) [AddCommGroup G] [Fintype G],
      ¬ IsAddCyclic G →
      (∃ x y : G, ∀ g : G, ∃ a b : ℤ, a.natAbs + b.natAbs ≤ s ∧ a • x + b • y = g) →
      Fintype.card G ≤ M) ∧
    (∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G),
      ¬ IsAddCyclic G ∧
      Fintype.card G = M ∧
      ∃ x y : G, ∀ g : G, ∃ a b : ℤ, a.natAbs + b.natAbs ≤ s ∧ a • x + b • y = g) := by
  intro M
  constructor
  · intro G _ _ hnc ⟨x, y, hspan⟩
    obtain ⟨p, hp, hp2, hR, hL⟩ := noncyclic_two_gen_prime_structure hnc hspan
    exact upper_bound_for_prime hs hp hp2 hR hL
  · by_cases hpr : Nat.Prime (2 * s + 1)
    · have hM : M = 2 * s ^ 2 := if_pos hpr
      rw [hM]
      exact lower_bound_prime_case s hs
    · have hM : M = 2 * s ^ 2 + 2 * s - ((Nat.minFac (2 * s + 1)) ^ 2 - 1) / 2 := if_neg hpr
      rw [hM]
      exact lower_bound_composite_case s hs hpr

end Sublemma.Arxiv240604045
