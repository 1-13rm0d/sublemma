module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Sublemma.Data.PopCount

/-- Count the set bits among the lowest `n` bits of `x`, one bit at a time. -/
def popCount (x : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (x &&& 1) + popCount (x >>> 1) n

/-- The bit count equals the cardinality of the set of occupied positions below `n`. -/
lemma popCount_eq_card (x n : Nat) :
    popCount x n = ((Finset.range n).filter (fun i => x.testBit i)).card := by
  induction n generalizing x with
  | zero => simp [popCount]
  | succ n ih =>
    simp only [popCount, ih]
    rw [Finset.range_add_one', Finset.filter_insert]
    have hcard : ((Finset.range n).filter (fun i => (x >>> 1).testBit i)).card =
        (((Finset.range n).map ⟨fun i => i + 1, fun _ _ h => Nat.succ.inj h⟩).filter
          (fun i => x.testBit i)).card := by
      rw [Finset.filter_map, Finset.card_map]
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_range, Function.comp_apply,
        Nat.testBit_shiftRight, Nat.add_comm]
      rfl
    rw [hcard]
    have hmem : (0 : Nat) ∉ (Finset.range n).map ⟨fun i => i + 1, fun _ _ h => Nat.succ.inj h⟩ := by
      simp
    have hbit0 : x.testBit 0 = true ↔ x &&& 1 = 1 := by
      simp [Nat.testBit_zero, Nat.and_one_is_mod]
    by_cases h : x.testBit 0 = true
    · have ha : x &&& 1 = 1 := hbit0.mp h
      rw [ite_eq_left h, Finset.card_insert_of_notMem (by simp [hmem]), ha]
      omega
    · have ha : x &&& 1 = 0 := by
        have := Nat.and_one_is_mod x
        have : x % 2 ≠ 1 := fun hm => h (hbit0.mpr (by omega))
        omega
      rw [ite_eq_right h, ha, zero_add]

/-- Split a count at bit `a` and shift the remaining bits down. -/
lemma popCount_add (x a b : Nat) :
    popCount x (a + b) = popCount x a + popCount (x >>> a) b := by
  induction a generalizing x with
  | zero => simp [popCount]
  | succ a ih =>
    rw [Nat.succ_add, popCount, popCount, ih (x >>> 1)]
    have h1 : (x >>> 1) >>> a = x >>> (a + 1) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← pow_add, Nat.add_comm]
    rw [h1]
    omega

/-- Discarding bits at or above `n` preserves the count below `n`. -/
lemma popCount_mod_pow (x n : Nat) :
    popCount (x % 2 ^ n) n = popCount x n := by
  rw [popCount_eq_card, popCount_eq_card]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range]
  constructor <;> rintro ⟨hi, hb⟩ <;> refine ⟨hi, ?_⟩
  · rwa [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and] at hb
  · rwa [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]

/-- Count bits in a byte by summing pairs, then nibbles, then the whole byte. -/
def pop8Swar (b : Nat) : Nat :=
  let c1 := b - ((b >>> 1) &&& 0x55)
  let c2 := (c1 &&& 0x33) + ((c1 >>> 2) &&& 0x33)
  (c2 + (c2 >>> 4)) &&& 0x0f

/-- Subtracting the high bit of a two-bit number gives its population count. -/
lemma pop2_swar (a : Nat) (ha : a < 4) :
    a - ((a >>> 1) &&& 1) = popCount a 2 := by
  interval_cases a <;> rfl

/-- The parallel byte count agrees with the bitwise count for every byte. -/
lemma pop8Swar_eq_popCount (b : Nat) (hb : b < 256) :
    pop8Swar b = popCount b 8 := by
  have hcheck : (List.range 256).all (fun n => pop8Swar n == popCount n 8) = true := by
    decide +kernel
  have hmem : b ∈ List.range 256 := List.mem_range.mpr hb
  exact eq_of_beq (List.all_eq_true.mp hcheck b hmem)

/-- A byte contributes at most eight set bits. -/
lemma pop8Swar_le_eight (b : Nat) (hb : b < 256) :
    pop8Swar b ≤ 8 := by
  rw [pop8Swar_eq_popCount b hb, popCount_eq_card]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Read a bit from the low or high part of a number split at bit `k`. -/
lemma testBit_add_mul_pow (a b k i : Nat) (ha : a < 2 ^ k) :
    (a + 2 ^ k * b).testBit i = if i < k then a.testBit i else b.testBit (i - k) := by
  by_cases h : i < k
  · rw [ite_eq_left h]
    have hsplit : (a + 2 ^ k * b) / 2 ^ i = a / 2 ^ i + 2 ^ (k - i) * b := by
      have hk : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt h)]
      rw [hk, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
    have hmod2 : 2 ^ (k - i) * b % 2 = 0 := by
      have hd : 2 ∣ 2 ^ (k - i) := dvd_pow_self 2 (by omega)
      exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd b)
    simp only [Nat.testBit_eq_decide_div_mod_eq, hsplit, Nat.add_mod, hmod2, add_zero, Nat.mod_mod]
  · rw [ite_eq_right h]
    have hle : k ≤ i := Nat.le_of_not_lt h
    have hi : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← pow_add, Nat.add_sub_of_le hle]
    have hsplit : (a + 2 ^ k * b) / 2 ^ i = b / 2 ^ (i - k) := by
      rw [hi, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
        Nat.div_eq_of_lt ha, zero_add]
    simp only [Nat.testBit_eq_decide_div_mod_eq, hsplit]

/-- Bitwise AND acts independently on the low byte and the remaining bits. -/
lemma byte_and (lo hi mlo mhi : Nat) (hlo : lo < 256) (hmlo : mlo < 256) :
    (lo + 256 * hi) &&& (mlo + 256 * mhi) = (lo &&& mlo) + 256 * (hi &&& mhi) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  have hlt_and : (lo &&& mlo) < 256 := lt_of_le_of_lt Nat.and_le_left hlo
  rw [show (256 : Nat) = 2 ^ 8 by norm_num,
      testBit_add_mul_pow lo hi 8 i (by norm_num; exact hlo),
      testBit_add_mul_pow mlo mhi 8 i (by norm_num; exact hmlo),
      testBit_add_mul_pow (lo &&& mlo) (hi &&& mhi) 8 i (by norm_num; exact hlt_and)]
  split_ifs <;> rw [Nat.testBit_and]

/-- The masked subtraction for pair counts splits at the byte boundary. -/
lemma byte_c1 (lo hi mhi : Nat) (hlo : lo < 256) :
    (lo + 256 * hi) - (((lo + 256 * hi) >>> 1) &&& (0x55 + 256 * mhi)) =
    (lo - ((lo >>> 1) &&& 0x55)) + 256 * (hi - ((hi >>> 1) &&& mhi)) := by
  have hsh : ((lo + 256 * hi) >>> 1) &&& (0x55 + 256 * mhi) =
      ((lo >>> 1) &&& 0x55) + 256 * ((hi >>> 1) &&& mhi) := by
    have hdiv : (lo + 256 * hi) >>> 1 = (lo / 2 + 128 * (hi % 2)) + 256 * (hi / 2) := by
      rw [Nat.shiftRight_eq_div_pow]; norm_num; omega
    have hlt_lo : lo / 2 + 128 * (hi % 2) < 256 := by omega
    rw [hdiv, byte_and _ _ 0x55 mhi hlt_lo (by norm_num)]
    have hbit7 : ((lo / 2 + 128 * (hi % 2)) &&& 0x55) = ((lo / 2) &&& 0x55) := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.testBit_and]
      by_cases hi7 : i < 7
      · rw [show (128 : Nat) = 2 ^ 7 by norm_num,
            testBit_add_mul_pow (lo / 2) (hi % 2) 7 i (by norm_num; omega), ite_eq_left hi7]
      · have : (0x55 : Nat).testBit i = false := by
          rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : (0x55 : Nat) < 2 ^ 7)
            (Nat.pow_le_pow_right (by norm_num) (by omega)))]
        simp [this]
    rw [hbit7, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  rw [hsh]
  have hle_lo : ((lo >>> 1) &&& 0x55) ≤ lo :=
    le_trans Nat.and_le_left (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _)
  have hle_hi : ((hi >>> 1) &&& mhi) ≤ hi :=
    le_trans Nat.and_le_left (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _)
  omega

/-- The masked addition for nibble counts splits at the byte boundary. -/
lemma byte_c2 (lo hi mhi : Nat) (hlo : lo < 256) :
    (((lo + 256 * hi) &&& (0x33 + 256 * mhi)) + (((lo + 256 * hi) >>> 2) &&& (0x33 + 256 * mhi))) =
    ((lo &&& 0x33) + ((lo >>> 2) &&& 0x33)) + 256 * ((hi &&& mhi) + ((hi >>> 2) &&& mhi)) := by
  have ha : (lo + 256 * hi) &&& (0x33 + 256 * mhi) = (lo &&& 0x33) + 256 * (hi &&& mhi) :=
    byte_and lo hi 0x33 mhi hlo (by norm_num)
  have hsh : ((lo + 256 * hi) >>> 2) &&& (0x33 + 256 * mhi) =
      ((lo >>> 2) &&& 0x33) + 256 * ((hi >>> 2) &&& mhi) := by
    have hdiv : (lo + 256 * hi) >>> 2 = (lo / 4 + 64 * (hi % 4)) + 256 * (hi / 4) := by
      rw [Nat.shiftRight_eq_div_pow]; norm_num; omega
    have hlt_lo : lo / 4 + 64 * (hi % 4) < 256 := by omega
    rw [hdiv, byte_and _ _ 0x33 mhi hlt_lo (by norm_num)]
    have hbit6 : ((lo / 4 + 64 * (hi % 4)) &&& 0x33) = ((lo / 4) &&& 0x33) := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_and, Nat.testBit_and]
      by_cases hi6 : i < 6
      · rw [show (64 : Nat) = 2 ^ 6 by norm_num,
            testBit_add_mul_pow (lo / 4) (hi % 4) 6 i (by norm_num; omega), ite_eq_left hi6]
      · have : (0x33 : Nat).testBit i = false := by
          rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : (0x33 : Nat) < 2 ^ 6)
            (Nat.pow_le_pow_right (by norm_num) (by omega)))]
        simp [this]
    rw [hbit6, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  rw [ha, hsh]
  omega

/-- Nibble counts bounded by four allow the byte sums to be masked independently. -/
lemma byte_c3 (lo hi mhi : Nat) (hlo_nib : lo % 16 ≤ 4 ∧ lo / 16 ≤ 4) (hhi_nib : hi % 16 ≤ 4) :
    ((lo + 256 * hi) + ((lo + 256 * hi) >>> 4)) &&& (0x0f + 256 * mhi) =
    ((lo + (lo >>> 4)) &&& 0x0f) + 256 * ((hi + (hi >>> 4)) &&& mhi) := by
  have hdiv : (lo + 256 * hi) >>> 4 = (lo / 16 + 16 * (hi % 16)) + 256 * (hi / 16) := by
    rw [Nat.shiftRight_eq_div_pow]; norm_num; omega
  rw [hdiv]
  have hlo_eq : lo + 256 * hi + (lo / 16 + 16 * (hi % 16) + 256 * (hi / 16)) =
      (lo + lo / 16 + 16 * (hi % 16)) + 256 * (hi + hi / 16) := by omega
  have hlow_lt : lo + lo / 16 + 16 * (hi % 16) < 256 := by omega
  rw [hlo_eq, byte_and _ _ 0x0f mhi hlow_lt (by norm_num)]
  have hlow_and : (lo + lo / 16 + 16 * (hi % 16)) &&& 0x0f = (lo + lo / 16) &&& 0x0f := by
    rw [show (0x0f : Nat) = 2 ^ 4 - 1 by norm_num,
        Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [hlow_and, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]

/-- Count the low 64 bits in parallel and sum the eight byte counts by multiplication. -/
def pop64 (x : Nat) : Nat :=
  let x0 := x &&& 0xffffffffffffffff
  let c1 := x0 - ((x0 >>> 1) &&& 0x5555555555555555)
  let c2 := (c1 &&& 0x3333333333333333) + ((c1 >>> 2) &&& 0x3333333333333333)
  let c3 := (c2 + (c2 >>> 4)) &&& 0x0f0f0f0f0f0f0f0f
  ((c3 * 0x0101010101010101) >>> 56) &&& 0xff

/-- The parallel word count agrees with the bitwise count on the low 64 bits. -/
lemma pop64_eq_popCount (x : Nat) : pop64 x = popCount x 64 := by
  set b0 := x % 256
  set b1 := (x / 256) % 256
  set b2 := (x / 256 ^ 2) % 256
  set b3 := (x / 256 ^ 3) % 256
  set b4 := (x / 256 ^ 4) % 256
  set b5 := (x / 256 ^ 5) % 256
  set b6 := (x / 256 ^ 6) % 256
  set b7 := (x / 256 ^ 7) % 256
  have hb0 : b0 < 256 := Nat.mod_lt _ (by norm_num)
  have hb1 : b1 < 256 := Nat.mod_lt _ (by norm_num)
  have hb2 : b2 < 256 := Nat.mod_lt _ (by norm_num)
  have hb3 : b3 < 256 := Nat.mod_lt _ (by norm_num)
  have hb4 : b4 < 256 := Nat.mod_lt _ (by norm_num)
  have hb5 : b5 < 256 := Nat.mod_lt _ (by norm_num)
  have hb6 : b6 < 256 := Nat.mod_lt _ (by norm_num)
  have hb7 : b7 < 256 := Nat.mod_lt _ (by norm_num)
  have hpop_split : popCount x 64 =
      popCount b0 8 + popCount b1 8 + popCount b2 8 + popCount b3 8 +
      popCount b4 8 + popCount b5 8 + popCount b6 8 + popCount b7 8 := by
    have hsplit : ∀ a, popCount x (8 + a) = popCount (x % 256) 8 + popCount (x >>> 8) a := by
      intro a; rw [popCount_add, ← popCount_mod_pow x 8]; norm_num
    rw [show (64 : Nat) = 8 + 56 by rfl, hsplit,
      show (56 : Nat) = 8 + 48 by rfl, popCount_add,
      show (48 : Nat) = 8 + 40 by rfl, popCount_add,
      show (40 : Nat) = 8 + 32 by rfl, popCount_add,
      show (32 : Nat) = 8 + 24 by rfl, popCount_add,
      show (24 : Nat) = 8 + 16 by rfl, popCount_add,
      show (16 : Nat) = 8 + 8 by rfl, popCount_add]
    simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
    rw [← popCount_mod_pow (x / 2 ^ 8) 8,
        ← popCount_mod_pow (x / (2 ^ 8 * 2 ^ 8)) 8,
        ← popCount_mod_pow (x / (2 ^ 8 * 2 ^ 8 * 2 ^ 8)) 8,
        ← popCount_mod_pow (x / (2 ^ 8 * 2 ^ 8 * 2 ^ 8 * 2 ^ 8)) 8,
        ← popCount_mod_pow (x / (2 ^ 8 * 2 ^ 8 * 2 ^ 8 * 2 ^ 8 * 2 ^ 8)) 8,
        ← popCount_mod_pow (x / (2 ^ 8 * 2 ^ 8 * 2 ^ 8 * 2 ^ 8 * 2 ^ 8 * 2 ^ 8)) 8,
        ← popCount_mod_pow (x / (2 ^ 8 * 2 ^ 8 * 2 ^ 8 * 2 ^ 8 * 2 ^ 8 * 2 ^ 8 * 2 ^ 8)) 8]
    simp only [show (2 : Nat) ^ 8 = 256 by norm_num, b0, b1, b2, b3, b4, b5, b6, b7]
    norm_num
    omega
  rw [hpop_split, ← pop8Swar_eq_popCount b0 hb0, ← pop8Swar_eq_popCount b1 hb1,
      ← pop8Swar_eq_popCount b2 hb2, ← pop8Swar_eq_popCount b3 hb3,
      ← pop8Swar_eq_popCount b4 hb4, ← pop8Swar_eq_popCount b5 hb5,
      ← pop8Swar_eq_popCount b6 hb6, ← pop8Swar_eq_popCount b7 hb7]
  have hx_eq : x &&& 0xffffffffffffffff =
      b0 + 256 * (b1 + 256 * (b2 + 256 * (b3 + 256 * (b4 + 256 * (b5 + 256 * (b6 + 256 * b7)))))) := by
    rw [show (0xffffffffffffffff : Nat) = 2 ^ 64 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]
    simp only [b0, b1, b2, b3, b4, b5, b6, b7]
    omega
  have hc1_lt : ∀ a, a < 256 → a - ((a >>> 1) &&& 0x55) < 256 := fun a ha => by omega
  have hc2_lt : ∀ a, a < 256 →
      let c1 := a - ((a >>> 1) &&& 0x55)
      (c1 &&& 0x33) + ((c1 >>> 2) &&& 0x33) < 256 := by
    intro a ha
    have h : (List.range 256).all (fun n =>
      let c1 := n - ((n >>> 1) &&& 0x55)
      decide ((c1 &&& 0x33) + ((c1 >>> 2) &&& 0x33) < 256)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp h a (List.mem_range.mpr ha))
  have hc2_nib : ∀ a, a < 256 →
      let c1 := a - ((a >>> 1) &&& 0x55)
      let c2 := (c1 &&& 0x33) + ((c1 >>> 2) &&& 0x33)
      c2 % 16 ≤ 4 ∧ c2 / 16 ≤ 4 := by
    intro a ha
    have h : (List.range 256).all (fun n =>
      let c1 := n - ((n >>> 1) &&& 0x55)
      let c2 := (c1 &&& 0x33) + ((c1 >>> 2) &&& 0x33)
      decide (c2 % 16 ≤ 4 ∧ c2 / 16 ≤ 4)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp h a (List.mem_range.mpr ha))
  have hc2_hi_nib : ∀ (a hi : Nat), a < 256 →
      let c1 := a - ((a >>> 1) &&& 0x55)
      let c2 := (c1 &&& 0x33) + ((c1 >>> 2) &&& 0x33)
      (c2 + 256 * hi) % 16 ≤ 4 := by
    intro a hi ha
    have := (hc2_nib a ha).1
    omega
  unfold pop64
  dsimp only
  rw [hx_eq]
  -- Peel byte_c1, byte_c2, byte_c3 across all 8 bytes
  rw [byte_c1 b0 _ 0x55555555555555 hb0,
      byte_c1 b1 _ 0x555555555555 hb1,
      byte_c1 b2 _ 0x5555555555 hb2,
      byte_c1 b3 _ 0x55555555 hb3,
      byte_c1 b4 _ 0x555555 hb4,
      byte_c1 b5 _ 0x5555 hb5,
      byte_c1 b6 _ 0x55 hb6]
  rw [show (0x3333333333333333 : Nat) = 0x33 + 256 * 0x33333333333333 by norm_num,
      byte_c2 _ _ 0x33333333333333 (hc1_lt b0 hb0),
      show (0x33333333333333 : Nat) = 0x33 + 256 * 0x333333333333 by norm_num,
      byte_c2 _ _ 0x333333333333 (hc1_lt b1 hb1),
      show (0x333333333333 : Nat) = 0x33 + 256 * 0x3333333333 by norm_num,
      byte_c2 _ _ 0x3333333333 (hc1_lt b2 hb2),
      show (0x3333333333 : Nat) = 0x33 + 256 * 0x33333333 by norm_num,
      byte_c2 _ _ 0x33333333 (hc1_lt b3 hb3),
      show (0x33333333 : Nat) = 0x33 + 256 * 0x333333 by norm_num,
      byte_c2 _ _ 0x333333 (hc1_lt b4 hb4),
      show (0x333333 : Nat) = 0x33 + 256 * 0x3333 by norm_num,
      byte_c2 _ _ 0x3333 (hc1_lt b5 hb5),
      show (0x3333 : Nat) = 0x33 + 256 * 0x33 by norm_num,
      byte_c2 _ _ 0x33 (hc1_lt b6 hb6)]
  rw [show (0x0f0f0f0f0f0f0f0f : Nat) = 0x0f + 256 * 0x0f0f0f0f0f0f0f by norm_num,
      byte_c3 _ _ 0x0f0f0f0f0f0f0f (hc2_nib b0 hb0) (hc2_hi_nib b1 _ hb1),
      show (0x0f0f0f0f0f0f0f : Nat) = 0x0f + 256 * 0x0f0f0f0f0f0f by norm_num,
      byte_c3 _ _ 0x0f0f0f0f0f0f (hc2_nib b1 hb1) (hc2_hi_nib b2 _ hb2),
      show (0x0f0f0f0f0f0f : Nat) = 0x0f + 256 * 0x0f0f0f0f0f by norm_num,
      byte_c3 _ _ 0x0f0f0f0f0f (hc2_nib b2 hb2) (hc2_hi_nib b3 _ hb3),
      show (0x0f0f0f0f0f : Nat) = 0x0f + 256 * 0x0f0f0f0f by norm_num,
      byte_c3 _ _ 0x0f0f0f0f (hc2_nib b3 hb3) (hc2_hi_nib b4 _ hb4),
      show (0x0f0f0f0f : Nat) = 0x0f + 256 * 0x0f0f0f by norm_num,
      byte_c3 _ _ 0x0f0f0f (hc2_nib b4 hb4) (hc2_hi_nib b5 _ hb5),
      show (0x0f0f0f : Nat) = 0x0f + 256 * 0x0f0f by norm_num,
      byte_c3 _ _ 0x0f0f (hc2_nib b5 hb5) (hc2_hi_nib b6 _ hb6),
      show (0x0f0f : Nat) = 0x0f + 256 * 0x0f by norm_num,
      byte_c3 _ _ 0x0f (hc2_nib b6 hb6) (hc2_nib b7 hb7).1]
  have hp_fold : ∀ a,
      ((a - ((a >>> 1) &&& 0x55) &&& 0x33) + ((a - ((a >>> 1) &&& 0x55)) >>> 2 &&& 0x33) +
        ((a - ((a >>> 1) &&& 0x55) &&& 0x33) + ((a - ((a >>> 1) &&& 0x55)) >>> 2 &&& 0x33)) >>> 4) &&& 0x0f =
      pop8Swar a := fun _ => rfl
  simp only [hp_fold]
  have hd0 : pop8Swar b0 ≤ 8 := pop8Swar_le_eight b0 hb0
  have hd1 : pop8Swar b1 ≤ 8 := pop8Swar_le_eight b1 hb1
  have hd2 : pop8Swar b2 ≤ 8 := pop8Swar_le_eight b2 hb2
  have hd3 : pop8Swar b3 ≤ 8 := pop8Swar_le_eight b3 hb3
  have hd4 : pop8Swar b4 ≤ 8 := pop8Swar_le_eight b4 hb4
  have hd5 : pop8Swar b5 ≤ 8 := pop8Swar_le_eight b5 hb5
  have hd6 : pop8Swar b6 ≤ 8 := pop8Swar_le_eight b6 hb6
  have hd7 : pop8Swar b7 ≤ 8 := pop8Swar_le_eight b7 hb7
  have hmul_sum : ∀ (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      d0 ≤ 8 → d1 ≤ 8 → d2 ≤ 8 → d3 ≤ 8 → d4 ≤ 8 → d5 ≤ 8 → d6 ≤ 8 → d7 ≤ 8 →
      ((d0 + 256 * (d1 + 256 * (d2 + 256 * (d3 + 256 * (d4 + 256 * (d5 + 256 * (d6 + 256 * d7))))))) *
        0x0101010101010101) / 2 ^ 56 % 256 =
      d0 + d1 + d2 + d3 + d4 + d5 + d6 + d7 := by
    intro d0 d1 d2 d3 d4 d5 d6 d7 h0 h1 h2 h3 h4 h5 h6 h7
    set s := d0 + d1 + d2 + d3 + d4 + d5 + d6 + d7
    set lo :=
      d0 +
      256 * (d0 + d1) +
      256 ^ 2 * (d0 + d1 + d2) +
      256 ^ 3 * (d0 + d1 + d2 + d3) +
      256 ^ 4 * (d0 + d1 + d2 + d3 + d4) +
      256 ^ 5 * (d0 + d1 + d2 + d3 + d4 + d5) +
      256 ^ 6 * (d0 + d1 + d2 + d3 + d4 + d5 + d6)
    set hi :=
      (d1 + d2 + d3 + d4 + d5 + d6 + d7) +
      256 * (d2 + d3 + d4 + d5 + d6 + d7) +
      256 ^ 2 * (d3 + d4 + d5 + d6 + d7) +
      256 ^ 3 * (d4 + d5 + d6 + d7) +
      256 ^ 4 * (d5 + d6 + d7) +
      256 ^ 5 * (d6 + d7) +
      256 ^ 6 * d7
    have heq :
        (d0 + 256 * (d1 + 256 * (d2 + 256 * (d3 + 256 * (d4 + 256 * (d5 + 256 * (d6 + 256 * d7))))))) *
          0x0101010101010101 = lo + 2 ^ 56 * (s + 256 * hi) := by
      simp only [lo, s, hi]; ring
    have hlo_lt : lo < 2 ^ 56 := by simp only [lo]; omega
    have hs_lt : s < 256 := by simp only [s]; omega
    rw [heq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos 56), Nat.div_eq_of_lt hlo_lt, zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs_lt]
  rw [show (0xff : Nat) = 2 ^ 8 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow]
  exact hmul_sum _ _ _ _ _ _ _ _ hd0 hd1 hd2 hd3 hd4 hd5 hd6 hd7

/-- Sum the population counts of the lowest `k` words of 64 bits each. -/
def popNat (x : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => pop64 x + popNat (x >>> 64) k

/-- Counting `k` words counts precisely the lowest `64 * k` bits. -/
lemma popNat_eq_popCount (x k : Nat) : popNat x k = popCount x (64 * k) := by
  induction k generalizing x with
  | zero => simp [popNat, popCount]
  | succ k ih =>
    rw [popNat, pop64_eq_popCount, ih, show 64 * (k + 1) = 64 + 64 * k by omega, popCount_add]

end Sublemma.Data.PopCount
