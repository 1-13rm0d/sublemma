package main

import (
	"bytes"
	_ "embed"
	"fmt"
	"math/big"
	"sort"
	"strconv"
	"strings"
)

//go:embed core_lemmas.lean.txt
var coreLemmasTmpl string

const (
	blocksPerChunk = 16
	spChunkSize    = 500
)

func formatUint64List(vals []uint64, indent string, perLine int) string {
	if len(vals) == 0 {
		return "[]"
	}
	var b strings.Builder
	b.WriteByte('[')
	for i, v := range vals {
		if i > 0 {
			b.WriteByte(',')
			if i%perLine == 0 {
				b.WriteByte('\n')
				b.WriteString(indent)
			} else {
				b.WriteByte(' ')
			}
		}
		b.WriteString(strconv.FormatUint(v, 10))
	}
	b.WriteByte(']')
	return b.String()
}

func formatIntList(vals []int, indent string, perLine int) string {
	if len(vals) == 0 {
		return "[]"
	}
	var b strings.Builder
	b.WriteByte('[')
	for i, v := range vals {
		if i > 0 {
			b.WriteByte(',')
			if i%perLine == 0 {
				b.WriteByte('\n')
				b.WriteString(indent)
			} else {
				b.WriteByte(' ')
			}
		}
		b.WriteString(strconv.Itoa(v))
	}
	b.WriteByte(']')
	return b.String()
}

type ecPair struct {
	e int
	c uint64
}

func formatECPairs(vals []ecPair, indent string, perLine int) string {
	if len(vals) == 0 {
		return "[]"
	}
	var b strings.Builder
	b.WriteByte('[')
	for i, v := range vals {
		if i > 0 {
			b.WriteByte(',')
			if i%perLine == 0 {
				b.WriteByte('\n')
				b.WriteString(indent)
			} else {
				b.WriteByte(' ')
			}
		}
		fmt.Fprintf(&b, "(%d, %d)", v.e, v.c)
	}
	b.WriteByte(']')
	return b.String()
}

type tanChunk struct {
	lo      uint64
	blkW    uint64
	nSub    uint64
	nPrimes int
	ecs     []ecPair
	accIn   *big.Int
	accOut  *big.Int
	endHi   uint64
	nextLo  uint64
}

func groupTanChunks(blocks []Block, subW uint64, smallPrimes []uint64) []tanChunk {
	var chunks []tanChunk
	for i := 0; i < len(blocks); {
		nSub := blocks[i].NSub
		end := i + 1
		for end < len(blocks) && end-i < blocksPerChunk && blocks[end].NSub == nSub {
			end++
		}
		ecs := make([]ecPair, 0, end-i)
		for j := i; j < end; j++ {
			ecs = append(ecs, ecPair{e: blocks[j].E0, c: blocks[j].C0})
		}
		blkW := nSub * subW
		chLo := blocks[i].Lo
		chNextLo := chLo + blkW*uint64(end-i)
		chEndHi := chNextLo - 1
		lim := isqrt(chEndHi)
		nPrimes := sort.Search(len(smallPrimes), func(k int) bool { return smallPrimes[k] > lim })
		chunks = append(chunks, tanChunk{
			lo:      chLo,
			blkW:    blkW,
			nSub:    nSub,
			nPrimes: nPrimes,
			ecs:     ecs,
			accIn:   blocks[i].AccIn,
			accOut:  blocks[end-1].AccOut,
			endHi:   chEndHi,
			nextLo:  chNextLo,
		})
		i = end
	}
	return chunks
}

// EmitLean renders a standalone pure-Mathlib Lean 4 proof for c.
// The emitted file uses only standard axioms ([propext, Classical.choice, Quot.sound]),
// zero sorry, zero native_decide, and zero maxHeartbeats overrides.
func (c *Cert) EmitLean() string {
	var b bytes.Buffer
	core := strings.Replace(coreLemmasTmpl, "namespace {{NAMESPACE}}", fmt.Sprintf("namespace %s\n\nnamespace Internal", c.Spec.Namespace), 1)
	b.WriteString(core)
	b.WriteByte('\n')

	subW := c.Spec.SubW
	subK := subW / 64
	S := c.Spec.Scale
	sb := c.SmallBound
	td := c.TDBound
	loN := c.Spec.Lo
	hiN := c.Spec.Hi

	hasExactP2 := false
	for _, blk := range c.P2Blocks {
		if blk.Exact {
			hasExactP2 = true
			break
		}
	}

	bridgeTmpl := `/-! ### 4. Bridge lemmas from ` + "`sieveBad`" + ` / ` + "`popNat`" + ` to ` + "`Chebyshev.theta`" + ` -/

def popNat (x : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => pop64 x + popNat (x >>> 64) k

lemma popNat_eq_popCount (x k : Nat) : popNat x k = popCount x (64 * k) := by
  induction k generalizing x with
  | zero => simp [popNat, popCount]
  | succ k ih =>
    rw [popNat, pop64_eq_popCount, ih, show 64 * (k + 1) = 64 + 64 * k by omega, popCount_add]

def maskW (W : Nat) : Nat := (1 <<< W) - 1

def maskSub : Nat := maskW __SUBW__

def geomBase (p W : Nat) : Nat :=
  let q := (W + p - 1) / p
  ((1 <<< (q * p)) - 1) / ((1 <<< p) - 1)

def sieveBadWithBases (lo : Nat) (bases : List (Nat × Nat)) : Nat :=
  bases.foldl (fun acc pb => acc ||| (pb.2 <<< ((pb.1 - lo % pb.1) % pb.1))) 0

lemma sieveBadWithBases_eq_sieveBad (lo W : Nat) (ps : List Nat) :
    sieveBadWithBases lo (ps.map (fun p => (p, geomBase p W))) = sieveBad lo W ps := by
  unfold sieveBadWithBases sieveBad
  rw [List.foldl_map]
  rfl

def survMask (lo W : Nat) (ps : List Nat) : Nat :=
  let m := maskW W
  m &&& (m ^^^ (sieveBad lo W ps &&& m))

lemma testBit_maskW {W i : Nat} (hi : i < W) : (maskW W).testBit i = true := by
  unfold maskW
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true hi]

lemma testBit_survMask_of_prime {lo W i : Nat} {ps : List Nat}
    (hi : i < W) (hall : ∀ p ∈ ps, Nat.Prime p ∧ p < lo) (hp : Nat.Prime (lo + i)) :
    (survMask lo W ps).testBit i = true := by
  unfold survMask
  dsimp only
  have hm : (maskW W).testBit i = true := testBit_maskW hi
  have hbad : (sieveBad lo W ps).testBit i = false := by
    by_contra hne
    have ht : (sieveBad lo W ps).testBit i = true := by
      cases hb : (sieveBad lo W ps).testBit i <;> simp_all
    exact not_prime_of_testBit_sieveBad hall ht hp
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_and, hm, hbad]
  simp

lemma card_primes_Ico_le_popNat {lo m w k : Nat} (hw : w ≤ 64 * k)
    (hsurv : ∀ i < w, Nat.Prime (lo + i) → m.testBit i = true) :
    ((Finset.Ico lo (lo + w)).filter Nat.Prime).card ≤ popNat m k := by
  rw [popNat_eq_popCount, popCount_eq_card]
  refine Finset.card_le_card_of_injOn (fun p => p - lo) ?_ ?_
  · intro p hp
    have hp' : p ∈ Finset.Ico lo (lo + w) ∧ Nat.Prime p := Finset.mem_filter.mp hp
    have hmem : lo ≤ p ∧ p < lo + w := Finset.mem_Ico.mp hp'.1
    have hi : p - lo < w := by omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le hi hw), ?_⟩
    have heq : lo + (p - lo) = p := by omega
    exact hsurv (p - lo) hi (by rw [heq]; exact hp'.2)
  · intro p1 hp1 p2 hp2 heq
    dsimp only at heq
    have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hp1).1
    have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hp2).1
    omega

lemma card_primes_Ico_le_popNat_mask {lo m w k : Nat} (hw : w ≤ 64 * k)
    (hsurv : ∀ i < w, Nat.Prime (lo + i) → m.testBit i = true) :
    ((Finset.Ico lo (lo + w)).filter Nat.Prime).card ≤ popNat (m &&& maskW w) k :=
  card_primes_Ico_le_popNat hw fun i hi hp => by
    rw [Nat.testBit_and, hsurv i hi hp, testBit_maskW hi, Bool.and_true]

lemma theta_nat_eq_sum (n : Nat) :
    Chebyshev.theta (n : ℝ) = ∑ p ∈ (Finset.Icc 0 n).filter Nat.Prime, Real.log (p : ℝ) := by
  unfold Chebyshev.theta
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Nat.floor_natCast,
    Nat.zero_le, true_and]
  constructor
  · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨hle, hp⟩
  · rintro ⟨hle, hp⟩; exact ⟨⟨hp.pos, hle⟩, hp⟩

lemma theta_split {a b : Nat} (hab : a ≤ b) :
    Chebyshev.theta (b : ℝ) = Chebyshev.theta (a : ℝ) +
      ∑ p ∈ (Finset.Ico (a + 1) (b + 1)).filter Nat.Prime, Real.log (p : ℝ) := by
  rw [theta_nat_eq_sum, theta_nat_eq_sum, ← Finset.sum_union]
  · congr 1; ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h0, hle⟩, hp⟩
      by_cases hpa : p ≤ a
      · exact Or.inl ⟨⟨h0, hpa⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
    · rintro (⟨⟨h0, hpa⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h0, le_trans hpa hab⟩, hp⟩
      · exact ⟨⟨by omega, by omega⟩, hp⟩
  · rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at h1 h2
    omega

lemma sum_log_primes_Ico_le {lo w e S c : Nat} (hS : 0 < S) (hw : 0 < w)
    (hchk : checkLogUB (lo + w - 1) e S c = true) :
    (S : ℝ) * (∑ p ∈ (Finset.Ico lo (lo + w)).filter Nat.Prime, Real.log (p : ℝ)) ≤
      (((Finset.Ico lo (lo + w)).filter Nat.Prime).card * c : Nat) := by
  have hlog_ub : (S : ℝ) * Real.log ((lo + w - 1 : Nat) : ℝ) ≤ (c : ℝ) :=
    log_nat_le_scaled hS hchk
  rw [Finset.mul_sum]
  calc
    ∑ p ∈ (Finset.Ico lo (lo + w)).filter Nat.Prime, (S : ℝ) * Real.log (p : ℝ)
        ≤ ∑ _p ∈ (Finset.Ico lo (lo + w)).filter Nat.Prime, (c : ℝ) := by
          refine Finset.sum_le_sum ?_
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_Ico] at hp
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2.pos
          have hp_le : (p : ℝ) ≤ ((lo + w - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : p ≤ lo + w - 1)
          have hlog_le : Real.log (p : ℝ) ≤ Real.log ((lo + w - 1 : Nat) : ℝ) :=
            Real.log_le_log hp_pos hp_le
          exact (mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans hlog_ub
    _ = (((Finset.Ico lo (lo + w)).filter Nat.Prime).card : ℝ) * (c : ℝ) := by simp
    _ = ((((Finset.Ico lo (lo + w)).filter Nat.Prime).card * c : Nat) : ℝ) := by push_cast; rfl

def isPrimeTD (n : Nat) : Bool :=
  2 ≤ n && (List.range __TD__).all (fun d => d < 2 || d * d > n || n % d != 0)

lemma prime_of_isPrimeTD {n : Nat} (hle : n ≤ __SB__) (h : isPrimeTD n = true) : Nat.Prime n := by
  unfold isPrimeTD at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with ⟨h2, hall⟩
  rw [Nat.prime_def_lt]
  refine ⟨h2, ?_⟩
  by_contra hnot
  push Not at hnot
  have hdvd : ∃ m, 2 ≤ m ∧ m * m ≤ n ∧ m ∣ n := by
    have hex := Nat.exists_dvd_of_not_prime2 h2 (by
      intro hp; exact absurd (Nat.prime_def_lt.mp hp).2 (by push Not; exact hnot))
    rcases hex with ⟨m, hm_dvd, hm2, hm_lt⟩
    by_cases hsq : m * m ≤ n
    · exact ⟨m, hm2, hsq, hm_dvd⟩
    · rcases hm_dvd with ⟨q, hq⟩
      refine ⟨q, ?_, ?_, ⟨m, by linarith⟩⟩
      · nlinarith
      · nlinarith
  rcases hdvd with ⟨d, hd2, hdsq, hddvd⟩
  have hdb : d < __TD__ := by nlinarith
  rcases hall d hdb with (hlt | hgt) | hmod
  · omega
  · omega
  · exact hmod (Nat.mod_eq_zero_of_dvd hddvd)

lemma isPrimeTD_of_prime {n : Nat} (hp : Nat.Prime n) : isPrimeTD n = true := by
  unfold isPrimeTD
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  refine ⟨hp.two_le, ?_⟩
  intro d _
  by_cases h2 : d < 2
  · exact Or.inl (Or.inl h2)
  · by_cases hsq : d * d > n
    · exact Or.inl (Or.inr hsq)
    · right
      intro hmod
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | heq
      · omega
      · nlinarith

def checkSmallSum (ps es cs : List Nat) (S acc target : Nat) : Bool :=
  match ps, es, cs with
  | [], [], [] => acc == target
  | p :: ps, e :: es, c :: cs =>
    checkLogUB p e S c && checkSmallSum ps es cs S (acc + c) target
  | _, _, _ => false

lemma sum_small_primes_le {ps es cs : List Nat} {S acc target : Nat} (hS : 0 < S)
    (hchk : checkSmallSum ps es cs S acc target = true) :
    (acc : ℝ) + (S : ℝ) * (∑ p ∈ ps.toFinset, Real.log (p : ℝ)) ≤ (target : ℝ) := by
  induction ps generalizing es cs acc with
  | nil =>
    cases es <;> cases cs <;> simp [checkSmallSum] at hchk ⊢
    exact_mod_cast hchk.le
  | cons p ps ih =>
    cases es with
    | nil => simp [checkSmallSum] at hchk
    | cons e es =>
      cases cs with
      | nil => simp [checkSmallSum] at hchk
      | cons c cs =>
        simp only [checkSmallSum, Bool.and_eq_true] at hchk
        have h1 : (S : ℝ) * Real.log (p : ℝ) ≤ (c : ℝ) := log_nat_le_scaled hS hchk.1
        have h2 := ih hchk.2
        push_cast at h2
        simp only [List.toFinset_cons]
        by_cases hmem : p ∈ ps.toFinset
        · rw [Finset.insert_eq_of_mem hmem]
          have hc_nn : (0 : ℝ) ≤ (c : ℝ) := by positivity
          linarith
        · rw [Finset.sum_insert hmem, mul_add]
          linarith

def checkSubSums (m lo S : Nat) (es cs : List Nat) (acc target : Nat) : Bool :=
  match es, cs with
  | [], [] => acc == target
  | e :: es, c :: cs =>
    let cnt := popNat (m &&& maskSub) __SUBK__
    checkLogUB (lo + __SUBWM1__) e S c && checkSubSums (m >>> __SUBW__) (lo + __SUBW__) S es cs (acc + cnt * c) target
  | _, _ => false

lemma checkSubSums_sound {m lo S : Nat} {es cs : List Nat} {acc target : Nat}
    (hS : 0 < S) (hlen : es.length = cs.length)
    (hprev : (S : ℝ) * Chebyshev.theta ((lo - 1 : Nat) : ℝ) ≤ (acc : ℝ))
    (hlo : 1 ≤ lo)
    (hsurv : ∀ i < __SUBW__ * es.length, Nat.Prime (lo + i) → m.testBit i = true)
    (hchk : checkSubSums m lo S es cs acc target = true) :
    (S : ℝ) * Chebyshev.theta ((lo + __SUBW__ * es.length - 1 : Nat) : ℝ) ≤ (target : ℝ) := by
  induction es generalizing m lo cs acc with
  | nil =>
    cases cs with
    | nil =>
      simp only [checkSubSums, beq_iff_eq] at hchk
      simp only [List.length_nil, mul_zero, add_zero]
      exact hchk ▸ hprev
    | cons _ _ => simp at hlen
  | cons e es ih =>
    cases cs with
    | nil => simp at hlen
    | cons c cs =>
      simp only [checkSubSums, Bool.and_eq_true] at hchk
      have hcnt : ((Finset.Ico lo (lo + __SUBW__)).filter Nat.Prime).card ≤ popNat (m &&& maskSub) __SUBK__ :=
        card_primes_Ico_le_popNat_mask (by norm_num) (fun i hi hp =>
          hsurv i (by simp only [List.length_cons]; omega) hp)
      have hstep_sum := sum_log_primes_Ico_le hS (by norm_num : 0 < __SUBW__) hchk.1
      have hsplit : Chebyshev.theta ((lo + __SUBW__ - 1 : Nat) : ℝ) =
          Chebyshev.theta ((lo - 1 : Nat) : ℝ) +
          ∑ p ∈ (Finset.Ico lo (lo + __SUBW__)).filter Nat.Prime, Real.log (p : ℝ) := by
        have := theta_split (a := lo - 1) (b := lo + __SUBW__ - 1) (by omega)
        simpa [Nat.sub_add_cancel hlo, show lo + __SUBW__ - 1 + 1 = lo + __SUBW__ by omega] using this
      have hnext_prev : (S : ℝ) * Chebyshev.theta ((lo + __SUBW__ - 1 : Nat) : ℝ) ≤
          ((acc + popNat (m &&& maskSub) __SUBK__ * c : Nat) : ℝ) := by
        rw [hsplit, mul_add]
        have hc_le : (((Finset.Ico lo (lo + __SUBW__)).filter Nat.Prime).card * c : Nat) ≤
            popNat (m &&& maskSub) __SUBK__ * c := Nat.mul_le_mul_right c hcnt
        have hc_le_r : ((((Finset.Ico lo (lo + __SUBW__)).filter Nat.Prime).card * c : Nat) : ℝ) ≤
            ((popNat (m &&& maskSub) __SUBK__ * c : Nat) : ℝ) := by exact_mod_cast hc_le
        push_cast at hstep_sum hc_le_r ⊢
        linarith
      have hsurv_next : ∀ i < __SUBW__ * es.length, Nat.Prime (lo + __SUBW__ + i) →
          (m >>> __SUBW__).testBit i = true := by
        intro i hi hp
        rw [Nat.testBit_shiftRight, Nat.add_comm __SUBW__ i]
        exact hsurv (i + __SUBW__) (by simp only [List.length_cons]; omega) (by
          have heq : lo + (i + __SUBW__) = lo + __SUBW__ + i := by omega
          rwa [heq])
      have hres := ih (by simpa using hlen) hnext_prev (by omega) hsurv_next hchk.2
      have heq : lo + __SUBW__ + __SUBW__ * es.length - 1 = lo + __SUBW__ * (e :: es).length - 1 := by
        simp only [List.length_cons]; omega
      rwa [heq] at hres

`

	exactP2Tmpl := `def checkSubBounds (m lo S : Nat) (es cs : List Nat) (acc target : Nat) : Bool :=
  match es, cs with
  | [], [] => acc == target
  | e :: es, c :: cs =>
    let cnt := popNat (m &&& maskSub) __SUBK__
    let acc' := acc + cnt * c
    checkLogUB (lo + __SUBWM1__) e S c && decide (acc' < lo * S) &&
      checkSubBounds (m >>> __SUBW__) (lo + __SUBW__) S es cs acc' target
  | _, _ => false

lemma checkSubBounds_sound {m lo S : Nat} {es cs : List Nat} {acc target : Nat}
    (hS : 0 < S) (hlen : es.length = cs.length)
    (hprev : (S : ℝ) * Chebyshev.theta ((lo - 1 : Nat) : ℝ) ≤ (acc : ℝ))
    (hlo : 1 ≤ lo)
    (hsurv : ∀ i < __SUBW__ * es.length, Nat.Prime (lo + i) → m.testBit i = true)
    (hchk : checkSubBounds m lo S es cs acc target = true) :
    (S : ℝ) * Chebyshev.theta ((lo + __SUBW__ * es.length - 1 : Nat) : ℝ) ≤ (target : ℝ) ∧
    ∀ x : ℝ, (lo : ℝ) ≤ x → x < ((lo + __SUBW__ * es.length : Nat) : ℝ) → Chebyshev.theta x < x := by
  induction es generalizing m lo cs acc with
  | nil =>
    cases cs with
    | nil =>
      simp only [checkSubBounds, beq_iff_eq] at hchk
      simp only [List.length_nil, mul_zero, add_zero]
      exact ⟨hchk ▸ hprev, fun x hx1 hx2 => by linarith⟩
    | cons _ _ => simp at hlen
  | cons e es ih =>
    cases cs with
    | nil => simp at hlen
    | cons c cs =>
      simp only [checkSubBounds, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨hlog, hlt_bound⟩, hrest⟩
      have hcnt : ((Finset.Ico lo (lo + __SUBW__)).filter Nat.Prime).card ≤ popNat (m &&& maskSub) __SUBK__ :=
        card_primes_Ico_le_popNat_mask (by norm_num) (fun i hi hp =>
          hsurv i (by simp only [List.length_cons]; omega) hp)
      have hstep_sum := sum_log_primes_Ico_le hS (by norm_num : 0 < __SUBW__) hlog
      have hsplit : Chebyshev.theta ((lo + __SUBW__ - 1 : Nat) : ℝ) =
          Chebyshev.theta ((lo - 1 : Nat) : ℝ) +
          ∑ p ∈ (Finset.Ico lo (lo + __SUBW__)).filter Nat.Prime, Real.log (p : ℝ) := by
        have := theta_split (a := lo - 1) (b := lo + __SUBW__ - 1) (by omega)
        simpa [Nat.sub_add_cancel hlo, show lo + __SUBW__ - 1 + 1 = lo + __SUBW__ by omega] using this
      have hnext_prev : (S : ℝ) * Chebyshev.theta ((lo + __SUBW__ - 1 : Nat) : ℝ) ≤
          ((acc + popNat (m &&& maskSub) __SUBK__ * c : Nat) : ℝ) := by
        rw [hsplit, mul_add]
        have hc_le : (((Finset.Ico lo (lo + __SUBW__)).filter Nat.Prime).card * c : Nat) ≤
            popNat (m &&& maskSub) __SUBK__ * c := Nat.mul_le_mul_right c hcnt
        have hc_le_r : ((((Finset.Ico lo (lo + __SUBW__)).filter Nat.Prime).card * c : Nat) : ℝ) ≤
            ((popNat (m &&& maskSub) __SUBK__ * c : Nat) : ℝ) := by exact_mod_cast hc_le
        push_cast at hstep_sum hc_le_r ⊢
        linarith
      have hsurv_next : ∀ i < __SUBW__ * es.length, Nat.Prime (lo + __SUBW__ + i) →
          (m >>> __SUBW__).testBit i = true := by
        intro i hi hp
        rw [Nat.testBit_shiftRight, Nat.add_comm __SUBW__ i]
        exact hsurv (i + __SUBW__) (by simp only [List.length_cons]; omega) (by
          have heq : lo + (i + __SUBW__) = lo + __SUBW__ + i := by omega
          rwa [heq])
      have ⟨hres_acc, hres_all⟩ := ih (by simpa using hlen) hnext_prev (by omega) hsurv_next hrest
      have heq1 : lo + __SUBW__ + __SUBW__ * es.length - 1 = lo + __SUBW__ * (e :: es).length - 1 := by
        simp only [List.length_cons]; omega
      have heq2 : lo + __SUBW__ + __SUBW__ * es.length = lo + __SUBW__ * (e :: es).length := by
        simp only [List.length_cons]; omega
      refine ⟨by rwa [heq1] at hres_acc, ?_⟩
      intro x hx1 hx2
      by_cases hsub : x < ((lo + __SUBW__ : Nat) : ℝ)
      · have hfl : ⌊x⌋₊ ≤ lo + __SUBW__ - 1 := by
          have : ⌊x⌋₊ < lo + __SUBW__ := (Nat.floor_lt (by linarith)).mpr hsub
          omega
        have hmono : Chebyshev.theta x ≤ Chebyshev.theta ((lo + __SUBW__ - 1 : Nat) : ℝ) := by
          unfold Chebyshev.theta
          rw [Nat.floor_natCast]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
            exact ⟨⟨hp.1.1, le_trans hp.1.2 hfl⟩, hp.2⟩
          · intro p _ _
            exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero (by rintro rfl; simp at *))
        have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
        have hbound_r : ((acc + popNat (m &&& maskSub) __SUBK__ * c : Nat) : ℝ) < (lo : ℝ) * (S : ℝ) := by
          exact_mod_cast hlt_bound
        have htheta_lt : Chebyshev.theta ((lo + __SUBW__ - 1 : Nat) : ℝ) < (lo : ℝ) := by
          nlinarith
        linarith
      · push Not at hsub
        exact hres_all x hsub (by rwa [heq2])

`

	tanBridgeTmpl := `/-! ### 4b. Per-block tangent ` + "`log`" + ` bound and chunked shared-base sieve -/

def logTanNat (lo0 m S c0 : Nat) : Nat :=
  c0 + (S * (m - lo0) + lo0 - 1) / lo0

lemma log_nat_le_logTanNat {lo0 m S c0 : Nat} (hlo0 : 0 < lo0) (hm : lo0 ≤ m)
    (hc0 : (S : ℝ) * Real.log (lo0 : ℝ) ≤ (c0 : ℝ)) :
    (S : ℝ) * Real.log (m : ℝ) ≤ (logTanNat lo0 m S c0 : ℝ) := by
  unfold logTanNat
  have hlo0_r : (0 : ℝ) < (lo0 : ℝ) := by exact_mod_cast hlo0
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le hlo0 hm)
  have hratio_pos : (0 : ℝ) < (m : ℝ) / (lo0 : ℝ) := div_pos hm_r hlo0_r
  have hlog : Real.log (m : ℝ) - Real.log (lo0 : ℝ) ≤ (m : ℝ) / (lo0 : ℝ) - 1 := by
    rw [← Real.log_div hm_r.ne' hlo0_r.ne']
    exact Real.log_le_sub_one_of_pos hratio_pos
  have hsub : (m : ℝ) / (lo0 : ℝ) - 1 = ((m - lo0 : Nat) : ℝ) / (lo0 : ℝ) := by
    rw [Nat.cast_sub hm]; field_simp
  rw [hsub] at hlog
  have hnat : S * (m - lo0) ≤ ((S * (m - lo0) + lo0 - 1) / lo0) * lo0 := by
    have hdiv := Nat.div_add_mod (S * (m - lo0) + lo0 - 1) lo0
    have hmod := Nat.mod_lt (S * (m - lo0) + lo0 - 1) hlo0
    rw [Nat.mul_comm] at hdiv; omega
  have hmul : (S : ℝ) * ((m - lo0 : Nat) : ℝ) ≤ (((S * (m - lo0) + lo0 - 1) / lo0 : Nat) : ℝ) * (lo0 : ℝ) := by
    exact_mod_cast hnat
  have hdiv_r : (S : ℝ) * (((m - lo0 : Nat) : ℝ) / (lo0 : ℝ)) ≤ (((S * (m - lo0) + lo0 - 1) / lo0 : Nat) : ℝ) := by
    rw [mul_div_assoc', div_le_iff₀ hlo0_r]; exact hmul
  push_cast
  have hstep := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ (S : ℝ))
  linarith

lemma sum_log_primes_Ico_tan {lo0 c0 lo w S : Nat} (hlo0 : 0 < lo0) (hlo : lo0 ≤ lo) (hw : 0 < w)
    (hc0 : (S : ℝ) * Real.log (lo0 : ℝ) ≤ (c0 : ℝ)) :
    (S : ℝ) * (∑ p ∈ (Finset.Ico lo (lo + w)).filter Nat.Prime, Real.log (p : ℝ)) ≤
      (((Finset.Ico lo (lo + w)).filter Nat.Prime).card * logTanNat lo0 (lo + w - 1) S c0 : Nat) := by
  have hm : lo0 ≤ lo + w - 1 := by omega
  have hlog_ub := log_nat_le_logTanNat hlo0 hm hc0
  rw [Finset.mul_sum]
  calc
    ∑ p ∈ (Finset.Ico lo (lo + w)).filter Nat.Prime, (S : ℝ) * Real.log (p : ℝ)
        ≤ ∑ _p ∈ (Finset.Ico lo (lo + w)).filter Nat.Prime, (logTanNat lo0 (lo + w - 1) S c0 : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [Finset.mem_filter, Finset.mem_Ico] at hp
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2.pos
          have hp_le : (p : ℝ) ≤ ((lo + w - 1 : Nat) : ℝ) := by exact_mod_cast (by omega : p ≤ lo + w - 1)
          exact (mul_le_mul_of_nonneg_left (Real.log_le_log hp_pos hp_le) (by positivity)).trans hlog_ub
    _ = (((Finset.Ico lo (lo + w)).filter Nat.Prime).card : ℝ) * (logTanNat lo0 (lo + w - 1) S c0 : ℝ) := by simp
    _ = ((((Finset.Ico lo (lo + w)).filter Nat.Prime).card * logTanNat lo0 (lo + w - 1) S c0 : Nat) : ℝ) := by push_cast; rfl

def sumSubTan (lo0 c0 S subK : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | k + 1, m, lo, acc =>
    sumSubTan lo0 c0 S subK k (m >>> __SUBW__) (lo + __SUBW__)
      (acc + popNat (m &&& maskSub) subK * logTanNat lo0 (lo + __SUBWM1__) S c0)

lemma sumSubTan_sound {lo0 c0 S subK nSub m lo acc : Nat}
    (hsubK : __SUBW__ ≤ 64 * subK)
    (hlo0 : 0 < lo0) (hlo : lo0 ≤ lo)
    (hc0 : (S : ℝ) * Real.log (lo0 : ℝ) ≤ (c0 : ℝ))
    (hprev : (S : ℝ) * Chebyshev.theta ((lo - 1 : Nat) : ℝ) ≤ (acc : ℝ))
    (hsurv : ∀ i < __SUBW__ * nSub, Nat.Prime (lo + i) → m.testBit i = true) :
    (S : ℝ) * Chebyshev.theta ((lo + __SUBW__ * nSub - 1 : Nat) : ℝ) ≤
      (sumSubTan lo0 c0 S subK nSub m lo acc : ℝ) := by
  induction nSub generalizing m lo acc with
  | zero =>
    simp only [sumSubTan, mul_zero, add_zero]
    exact hprev
  | succ k ih =>
    rw [sumSubTan]
    have hcnt : ((Finset.Ico lo (lo + __SUBW__)).filter Nat.Prime).card ≤ popNat (m &&& maskSub) subK :=
      card_primes_Ico_le_popNat_mask hsubK (fun i hi hp => hsurv i (by omega) hp)
    have hstep := sum_log_primes_Ico_tan (lo0 := lo0) (c0 := c0) (lo := lo) (w := __SUBW__) (S := S)
      hlo0 hlo (by norm_num) hc0
    have hsplit := theta_split (a := lo - 1) (b := lo + __SUBW__ - 1) (by omega)
    rw [show lo - 1 + 1 = lo by omega, show lo + __SUBW__ - 1 + 1 = lo + __SUBW__ by omega] at hsplit
    have hc_le := Nat.mul_le_mul_right (logTanNat lo0 (lo + __SUBW__ - 1) S c0) hcnt
    have h1 : (S : ℝ) * Chebyshev.theta ((lo + __SUBW__ - 1 : Nat) : ℝ) ≤
        ((acc + popNat (m &&& maskSub) subK * logTanNat lo0 (lo + __SUBWM1__) S c0 : Nat) : ℝ) := by
      have hc_le_r : ((((Finset.Ico lo (lo + __SUBW__)).filter Nat.Prime).card * logTanNat lo0 (lo + __SUBW__ - 1) S c0 : Nat) : ℝ) ≤
          ((popNat (m &&& maskSub) subK * logTanNat lo0 (lo + __SUBW__ - 1) S c0 : Nat) : ℝ) := by exact_mod_cast hc_le
      rw [show lo + __SUBW__ - 1 = lo + __SUBWM1__ by omega] at hstep hc_le_r
      rw [Nat.cast_add, hsplit, mul_add]; linarith
    have hres := ih (by omega) h1
      (fun i hi hp => by
        rw [Nat.testBit_shiftRight]
        exact hsurv (__SUBW__ + i) (by omega) (by rwa [show lo + (__SUBW__ + i) = lo + __SUBW__ + i by omega]))
    rwa [show lo + __SUBW__ + __SUBW__ * k - 1 = lo + __SUBW__ * (k + 1) - 1 by omega] at hres

def boundSubTan (lo0 c0 S subK : Nat) : Nat → Nat → Nat → Nat → Bool × Nat
  | 0, _, _, acc => (true, acc)
  | k + 1, m, lo, acc =>
    let acc1 := acc + popNat (m &&& maskSub) subK * logTanNat lo0 (lo + __SUBWM1__) S c0
    if acc1 < lo * S then
      boundSubTan lo0 c0 S subK k (m >>> __SUBW__) (lo + __SUBW__) acc1
    else
      (false, acc1)

lemma boundSubTan_sound {lo0 c0 S subK nSub m lo acc : Nat}
    (hsubK : __SUBW__ ≤ 64 * subK)
    (hS : 0 < S) (hlo0 : 0 < lo0) (hlo : lo0 ≤ lo)
    (hc0 : (S : ℝ) * Real.log (lo0 : ℝ) ≤ (c0 : ℝ))
    (hprev : (S : ℝ) * Chebyshev.theta ((lo - 1 : Nat) : ℝ) ≤ (acc : ℝ))
    (hsurv : ∀ i < __SUBW__ * nSub, Nat.Prime (lo + i) → m.testBit i = true)
    (hchk : (boundSubTan lo0 c0 S subK nSub m lo acc).1 = true) :
    (S : ℝ) * Chebyshev.theta ((lo + __SUBW__ * nSub - 1 : Nat) : ℝ) ≤
      ((boundSubTan lo0 c0 S subK nSub m lo acc).2 : ℝ) ∧
    ∀ x : ℝ, (lo : ℝ) ≤ x → x < ((lo + __SUBW__ * nSub : Nat) : ℝ) → Chebyshev.theta x < x := by
  induction nSub generalizing m lo acc with
  | zero =>
    simp only [boundSubTan, mul_zero, add_zero]
    exact ⟨hprev, fun x hx1 hx2 => by linarith⟩
  | succ k ih =>
    rw [boundSubTan] at hchk ⊢
    set acc1 := acc + popNat (m &&& maskSub) subK * logTanNat lo0 (lo + __SUBWM1__) S c0
    by_cases hlt : acc1 < lo * S
    · rw [if_pos hlt] at hchk ⊢
      have hcnt : ((Finset.Ico lo (lo + __SUBW__)).filter Nat.Prime).card ≤ popNat (m &&& maskSub) subK :=
        card_primes_Ico_le_popNat_mask hsubK (fun i hi hp => hsurv i (by omega) hp)
      have hstep := sum_log_primes_Ico_tan (lo0 := lo0) (c0 := c0) (lo := lo) (w := __SUBW__) (S := S)
        hlo0 hlo (by norm_num) hc0
      have hsplit := theta_split (a := lo - 1) (b := lo + __SUBW__ - 1) (by omega)
      rw [show lo - 1 + 1 = lo by omega, show lo + __SUBW__ - 1 + 1 = lo + __SUBW__ by omega] at hsplit
      have hc_le := Nat.mul_le_mul_right (logTanNat lo0 (lo + __SUBW__ - 1) S c0) hcnt
      have h1 : (S : ℝ) * Chebyshev.theta ((lo + __SUBW__ - 1 : Nat) : ℝ) ≤ (acc1 : ℝ) := by
        have hc_le_r : ((((Finset.Ico lo (lo + __SUBW__)).filter Nat.Prime).card * logTanNat lo0 (lo + __SUBW__ - 1) S c0 : Nat) : ℝ) ≤
            ((popNat (m &&& maskSub) subK * logTanNat lo0 (lo + __SUBW__ - 1) S c0 : Nat) : ℝ) := by exact_mod_cast hc_le
        rw [show lo + __SUBW__ - 1 = lo + __SUBWM1__ by omega] at hstep hc_le_r
        simp only [acc1, Nat.cast_add]; rw [hsplit, mul_add]; linarith
      obtain ⟨h2a, h2b⟩ := ih (by omega) h1
        (fun i hi hp => by
          rw [Nat.testBit_shiftRight]
          exact hsurv (__SUBW__ + i) (by omega) (by rwa [show lo + (__SUBW__ + i) = lo + __SUBW__ + i by omega]))
        hchk
      refine ⟨by rwa [show lo + __SUBW__ + __SUBW__ * k - 1 = lo + __SUBW__ * (k + 1) - 1 by omega] at h2a, fun x hx1 hx2 => ?_⟩
      by_cases hsub : x < ((lo + __SUBW__ : Nat) : ℝ)
      · have hfl : ⌊x⌋₊ ≤ lo + __SUBWM1__ := by
          have := (Nat.floor_lt (le_trans (by positivity) hx1)).mpr hsub; omega
        have hmono : Chebyshev.theta x ≤ Chebyshev.theta ((lo + __SUBWM1__ : Nat) : ℝ) := by
          unfold Chebyshev.theta; rw [Nat.floor_natCast]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p _ _ => ?_)
          · simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢; exact ⟨⟨hp.1.1, le_trans hp.1.2 hfl⟩, hp.2⟩
          · by_cases hp0 : p = 0
            · subst hp0; simp
            · exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hp0)
        have hlt_r : (acc1 : ℝ) < (lo : ℝ) * (S : ℝ) := by exact_mod_cast hlt
        have hS_r : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
        have h1' : (S : ℝ) * Chebyshev.theta ((lo + __SUBWM1__ : Nat) : ℝ) ≤ (acc1 : ℝ) := by
          rwa [show lo + __SUBW__ - 1 = lo + __SUBWM1__ by omega] at h1
        nlinarith
      · push Not at hsub
        exact h2b x hsub (by rwa [show lo + __SUBW__ + __SUBW__ * k = lo + __SUBW__ * (k + 1) by omega])
    · rw [if_neg hlt] at hchk
      exact absurd hchk Bool.false_ne_true

def checkChunkSumLoop (W S subK nSub target mW : Nat) (bases : List (Nat × Nat)) :
    Nat → List (Nat × Nat) → Nat → Bool
  | _, [], acc => acc == target
  | lo, (e0, c0) :: rest, acc =>
    let bad := sieveBadWithBases lo bases
    let surv := mW &&& (mW ^^^ (bad &&& mW))
    let acc' := sumSubTan lo c0 S subK nSub surv lo acc
    checkLogUB lo e0 S c0 && checkChunkSumLoop W S subK nSub target mW bases (lo + W) rest acc'

def checkChunkSumTan (lo W S subK nSub target : Nat) (ps : List Nat) (ecs : List (Nat × Nat)) (acc : Nat) : Bool :=
  let bases := ps.map (fun p => (p, geomBase p W))
  checkChunkSumLoop W S subK nSub target (maskW W) bases lo ecs acc

lemma checkChunkSumLoop_sound {W S subK nSub target : Nat} {ps : List Nat}
    {ecs : List (Nat × Nat)} {lo acc : Nat}
    (hW : W = __SUBW__ * nSub) (hsubK : __SUBW__ ≤ 64 * subK) (hS : 0 < S) (hlo : 0 < lo)
    (hall : ∀ p ∈ ps, Nat.Prime p ∧ p < lo)
    (hprev : (S : ℝ) * Chebyshev.theta ((lo - 1 : Nat) : ℝ) ≤ (acc : ℝ))
    (hchk : checkChunkSumLoop W S subK nSub target (maskW W) (ps.map (fun p => (p, geomBase p W))) lo ecs acc = true) :
    (S : ℝ) * Chebyshev.theta ((lo + W * ecs.length - 1 : Nat) : ℝ) ≤ (target : ℝ) := by
  induction ecs generalizing lo acc with
  | nil =>
    rw [checkChunkSumLoop, beq_iff_eq] at hchk
    simp only [List.length_nil, mul_zero, add_zero]
    exact hchk ▸ hprev
  | cons ec rest ih =>
    rcases ec with ⟨e0, c0⟩
    rw [checkChunkSumLoop, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hlog, hrest⟩
    have hsurv_eq : maskW W &&& (maskW W ^^^ (sieveBadWithBases lo (ps.map (fun p => (p, geomBase p W))) &&& maskW W)) =
        survMask lo W ps := by
      rw [sieveBadWithBases_eq_sieveBad]; rfl
    have hblk := sumSubTan_sound (lo0 := lo) (c0 := c0) (S := S) (subK := subK) (nSub := nSub)
      (m := maskW W &&& (maskW W ^^^ (sieveBadWithBases lo (ps.map (fun p => (p, geomBase p W))) &&& maskW W)))
      (lo := lo) (acc := acc) hsubK hlo le_rfl (log_nat_le_scaled hS hlog) hprev
      (fun i hi hpr => by rw [hsurv_eq]; exact testBit_survMask_of_prime (hW ▸ hi) hall hpr)
    rw [← hW] at hblk
    have hres := ih (by omega) (fun p hp => ⟨(hall p hp).1, by have := (hall p hp).2; omega⟩)
      (by rwa [show lo + W - 1 = lo + W - 1 from rfl]) hrest
    rwa [show lo + W + W * rest.length - 1 = lo + W * ((e0, c0) :: rest).length - 1 by simp only [List.length_cons, Nat.mul_succ]; omega] at hres

def checkChunkBoundLoop (W S subK nSub target mW : Nat) (bases : List (Nat × Nat)) :
    Nat → List (Nat × Nat) → Nat → Bool
  | _, [], acc => acc == target
  | lo, (e0, c0) :: rest, acc =>
    let bad := sieveBadWithBases lo bases
    let surv := mW &&& (mW ^^^ (bad &&& mW))
    let res := boundSubTan lo c0 S subK nSub surv lo acc
    checkLogUB lo e0 S c0 && res.1 && checkChunkBoundLoop W S subK nSub target mW bases (lo + W) rest res.2

def checkChunkBoundTan (lo W S subK nSub target : Nat) (ps : List Nat) (ecs : List (Nat × Nat)) (acc : Nat) : Bool :=
  let bases := ps.map (fun p => (p, geomBase p W))
  checkChunkBoundLoop W S subK nSub target (maskW W) bases lo ecs acc

lemma checkChunkBoundLoop_sound {W S subK nSub target : Nat} {ps : List Nat}
    {ecs : List (Nat × Nat)} {lo acc : Nat}
    (hW : W = __SUBW__ * nSub) (hsubK : __SUBW__ ≤ 64 * subK) (hS : 0 < S) (hlo : 0 < lo)
    (hall : ∀ p ∈ ps, Nat.Prime p ∧ p < lo)
    (hprev : (S : ℝ) * Chebyshev.theta ((lo - 1 : Nat) : ℝ) ≤ (acc : ℝ))
    (hchk : checkChunkBoundLoop W S subK nSub target (maskW W) (ps.map (fun p => (p, geomBase p W))) lo ecs acc = true) :
    (S : ℝ) * Chebyshev.theta ((lo + W * ecs.length - 1 : Nat) : ℝ) ≤ (target : ℝ) ∧
    ∀ x : ℝ, (lo : ℝ) ≤ x → x < ((lo + W * ecs.length : Nat) : ℝ) → Chebyshev.theta x < x := by
  induction ecs generalizing lo acc with
  | nil =>
    rw [checkChunkBoundLoop, beq_iff_eq] at hchk
    simp only [List.length_nil, mul_zero, add_zero]
    exact ⟨hchk ▸ hprev, fun x hx1 hx2 => by linarith⟩
  | cons ec rest ih =>
    rcases ec with ⟨e0, c0⟩
    rw [checkChunkBoundLoop, Bool.and_eq_true, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨hlog, hok⟩, hrest⟩
    have hsurv_eq : maskW W &&& (maskW W ^^^ (sieveBadWithBases lo (ps.map (fun p => (p, geomBase p W))) &&& maskW W)) =
        survMask lo W ps := by
      rw [sieveBadWithBases_eq_sieveBad]; rfl
    obtain ⟨h1a, h1b⟩ := boundSubTan_sound (lo0 := lo) (c0 := c0) (S := S) (subK := subK) (nSub := nSub)
      (m := maskW W &&& (maskW W ^^^ (sieveBadWithBases lo (ps.map (fun p => (p, geomBase p W))) &&& maskW W)))
      (lo := lo) (acc := acc) hsubK hS hlo le_rfl (log_nat_le_scaled hS hlog) hprev
      (fun i hi hpr => by rw [hsurv_eq]; exact testBit_survMask_of_prime (hW ▸ hi) hall hpr) hok
    rw [← hW] at h1a h1b
    obtain ⟨h2a, h2b⟩ := ih (by omega) (fun p hp => ⟨(hall p hp).1, by have := (hall p hp).2; omega⟩) h1a hrest
    refine ⟨by rwa [show lo + W + W * rest.length - 1 = lo + W * ((e0, c0) :: rest).length - 1 by simp only [List.length_cons, Nat.mul_succ]; omega] at h2a,
      fun x hx1 hx2 => ?_⟩
    by_cases hlt : x < ((lo + W : Nat) : ℝ)
    · exact h1b x hx1 hlt
    · push Not at hlt
      exact h2b x hlt (by rwa [show lo + W + W * rest.length = lo + W * ((e0, c0) :: rest).length by simp only [List.length_cons, Nat.mul_succ]; omega])

/-! ### 5. Small primes (≤ __SB__) and base bound ` + "`theta(__SB__)`" + ` -/

`
	rep := strings.NewReplacer(
		"__TD__", strconv.FormatUint(td, 10),
		"__SB__", strconv.FormatUint(sb, 10),
		"__SUBW__", strconv.FormatUint(subW, 10),
		"__SUBWM1__", strconv.FormatUint(subW-1, 10),
		"__SUBK__", strconv.FormatUint(subK, 10),
	)
	b.WriteString(rep.Replace(bridgeTmpl))
	if hasExactP2 {
		b.WriteString(rep.Replace(exactP2Tmpl))
	}
	b.WriteString(rep.Replace(tanBridgeTmpl))

	fmt.Fprintf(&b, "def smallPrimes : List Nat := %s\n\n", formatUint64List(c.SmallPrimes, "  ", 16))
	fmt.Fprintf(&b, "def smallEs : List Nat := %s\n\n", formatIntList(c.SmallEs, "  ", 32))
	fmt.Fprintf(&b, "def smallCs : List Nat := %s\n\n", formatUint64List(c.SmallCs, "  ", 12))

	type spChunk struct {
		lo  uint64
		len uint64
	}
	var spChunks []spChunk
	for cLo := uint64(0); cLo <= sb; {
		cLen := uint64(spChunkSize)
		if sb+1-cLo < cLen {
			cLen = sb + 1 - cLo
		}
		spChunks = append(spChunks, spChunk{lo: cLo, len: cLen})
		cLo += cLen
	}
	var spChunksBuf, spDispBuf strings.Builder
	for i, ch := range spChunks {
		fmt.Fprintf(&spChunksBuf,
			"private theorem sp_chk_%d : (List.range %d).all (fun i => !isPrimeTD (%d + i) || smallPrimes.contains (%d + i)) = true := by decide +kernel\n",
			i, ch.len, ch.lo, ch.lo,
		)
		hiExcl := ch.lo + ch.len
		if i == len(spChunks)-1 {
			fmt.Fprintf(&spDispBuf, "  exact smallPrimes_complete_chunk sp_chk_%d p hp (by omega) (by omega)\n", i)
		} else {
			fmt.Fprintf(&spDispBuf, "  if h%d : p < %d then exact smallPrimes_complete_chunk sp_chk_%d p hp (by omega) h%d\n  else\n", i, hiExcl, i, i)
		}
	}

	fmt.Fprintf(&b, `lemma smallPrimes_prime_and_lt : ∀ p ∈ smallPrimes, Nat.Prime p ∧ p ≤ %d := by
  have hall : smallPrimes.all (fun p => isPrimeTD p && decide (p ≤ %d)) = true := by
    decide +kernel
  intro p hp
  have h := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hall p hp)
  have hle : p ≤ %d := of_decide_eq_true h.2
  exact ⟨prime_of_isPrimeTD hle h.1, hle⟩

private lemma smallPrimes_complete_chunk {lo len : Nat}
    (h : (List.range len).all (fun i => !isPrimeTD (lo + i) || smallPrimes.contains (lo + i)) = true) :
    ∀ p, Nat.Prime p → lo ≤ p → p < lo + len → p ∈ smallPrimes := by
  intro p hp h1 h2
  have hm := List.all_eq_true.mp h (p - lo) (List.mem_range.mpr (by omega))
  rw [show lo + (p - lo) = p by omega, isPrimeTD_of_prime hp] at hm
  simpa using hm

%s
lemma smallPrimes_complete : ∀ p, Nat.Prime p → p ≤ %d → p ∈ smallPrimes := by
  intro p hp hle
%s
lemma smallPrimes_for_lo {lo : Nat} (hlo : %d < lo) :
    ∀ p ∈ smallPrimes, Nat.Prime p ∧ p < lo :=
  fun p hp => ⟨(smallPrimes_prime_and_lt p hp).1, lt_of_le_of_lt (smallPrimes_prime_and_lt p hp).2 hlo⟩

lemma smallPrimes_take_for_lo {n lo : Nat} (hlo : %d < lo) :
    ∀ p ∈ smallPrimes.take n, Nat.Prime p ∧ p < lo :=
  fun p hp => smallPrimes_for_lo hlo p (List.mem_of_mem_take hp)

theorem theta_small_le : (%d : ℝ) * Chebyshev.theta ((%d : Nat) : ℝ) ≤ (%s : ℝ) := by
  have hchk : checkSmallSum smallPrimes smallEs smallCs %d 0 %s = true := by decide +kernel
  have hsum := sum_small_primes_le (by norm_num : 0 < %d) hchk
  simp only [Nat.cast_zero, zero_add] at hsum
  have hsub : (Finset.Icc 0 %d).filter Nat.Prime ⊆ smallPrimes.toFinset := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    exact List.mem_toFinset.mpr (smallPrimes_complete p hp.2 hp.1.2)
  rw [theta_nat_eq_sum]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_) (by positivity)).trans hsum
  intro p _ _
  by_cases h0 : p = 0
  · subst h0; simp
  · exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero h0)

private lemma theta_cast_step {a b : Nat} {S acc : ℝ} (heq : a = b)
    (h : S * Chebyshev.theta (a : ℝ) ≤ acc) :
    S * Chebyshev.theta (b : ℝ) ≤ acc := heq ▸ h

private lemma checkSubSums_block {lo w n_sub S acc target : Nat} {es cs : List Nat}
    (hchk : checkSubSums (survMask lo w smallPrimes) lo S es cs acc target = true)
    (hW : w = %d * n_sub) (hes : es.length = n_sub) (hcs : cs.length = n_sub)
    (hS : 0 < S) (hlo : 1 ≤ lo) (hlo_s : %d < lo)
    (hprev : (S : ℝ) * Chebyshev.theta ((lo - 1 : Nat) : ℝ) ≤ (acc : ℝ)) :
    (S : ℝ) * Chebyshev.theta ((lo + w - 1 : Nat) : ℝ) ≤ (target : ℝ) := by
  have h := checkSubSums_sound hS (hes.trans hcs.symm) hprev hlo
    (fun i hi hp => testBit_survMask_of_prime (by rw [hW, ← hes]; exact hi) (smallPrimes_for_lo hlo_s) hp) hchk
  exact theta_cast_step (by rw [hW, ← hes]) h
`,
		sb, sb, sb,
		spChunksBuf.String(), sb, spDispBuf.String(),
		sb, sb,
		S, sb, c.AccSmall.String(),
		S, c.AccSmall.String(),
		S, sb,
		subW, sb,
	)

	if hasExactP2 {
		fmt.Fprintf(&b, `
private lemma checkSubBounds_block {lo w n_sub S acc target : Nat} {es cs : List Nat}
    (hchk : checkSubBounds (survMask lo w smallPrimes) lo S es cs acc target = true)
    (hW : w = %d * n_sub) (hes : es.length = n_sub) (hcs : cs.length = n_sub)
    (hS : 0 < S) (hlo : 1 ≤ lo) (hlo_s : %d < lo)
    (hprev : (S : ℝ) * Chebyshev.theta ((lo - 1 : Nat) : ℝ) ≤ (acc : ℝ)) :
    ((S : ℝ) * Chebyshev.theta ((lo + w - 1 : Nat) : ℝ) ≤ (target : ℝ)) ∧
    ∀ x : ℝ, (lo : ℝ) ≤ x → x < ((lo + w : Nat) : ℝ) → Chebyshev.theta x < x := by
  obtain ⟨h, hbd⟩ := checkSubBounds_sound hS (hes.trans hcs.symm) hprev hlo
    (fun i hi hp => testBit_survMask_of_prime (by rw [hW, ← hes]; exact hi) (smallPrimes_for_lo hlo_s) hp) hchk
  refine ⟨theta_cast_step (by rw [hW, ← hes]) h, fun x hx1 hx2 => hbd x hx1 ?_⟩
  rw [hes, ← hW]; exact hx2
`, subW, sb)
	}

	fmt.Fprintf(&b, `
private lemma chunkSumTan_step {lo W S nSub nP acc target prev_hi next_hi : Nat} {ecs : List (Nat × Nat)}
    (hchk : checkChunkSumTan lo W S %d nSub target (smallPrimes.take nP) ecs acc = true)
    (hW : W = %d * nSub) (hS : 0 < S) (hlo_s : %d < lo)
    (hp : prev_hi = lo - 1) (hn : lo + W * ecs.length - 1 = next_hi)
    (hprev : (S : ℝ) * Chebyshev.theta (prev_hi : ℝ) ≤ (acc : ℝ)) :
    (S : ℝ) * Chebyshev.theta (next_hi : ℝ) ≤ (target : ℝ) := by
  unfold checkChunkSumTan at hchk
  have h := checkChunkSumLoop_sound hW (by norm_num) hS (by omega) (smallPrimes_take_for_lo hlo_s) (hp ▸ hprev) hchk
  exact theta_cast_step hn h

private lemma chunkBoundTan_first {lo W S nSub nP acc target prev_hi next_hi next_lo : Nat} {ecs : List (Nat × Nat)}
    (hchk : checkChunkBoundTan lo W S %d nSub target (smallPrimes.take nP) ecs acc = true)
    (hW : W = %d * nSub) (hS : 0 < S) (hlo_s : %d < lo)
    (hp : prev_hi = lo - 1) (hn : lo + W * ecs.length - 1 = next_hi) (hnl : lo + W * ecs.length = next_lo)
    (hprev : (S : ℝ) * Chebyshev.theta (prev_hi : ℝ) ≤ (acc : ℝ)) :
    ((S : ℝ) * Chebyshev.theta (next_hi : ℝ) ≤ (target : ℝ)) ∧
    ∀ x : ℝ, (lo : ℝ) ≤ x → x < (next_lo : ℝ) → Chebyshev.theta x < x := by
  unfold checkChunkBoundTan at hchk
  obtain ⟨ha, hb⟩ := checkChunkBoundLoop_sound hW (by norm_num) hS (by omega) (smallPrimes_take_for_lo hlo_s) (hp ▸ hprev) hchk
  exact ⟨theta_cast_step hn ha, fun x hx1 hx2 => hb x hx1 (hnl ▸ hx2)⟩

private lemma chunkBoundTan_chain {base lo W S nSub nP acc target prev_hi next_hi next_lo : Nat} {ecs : List (Nat × Nat)}
    (hchk : checkChunkBoundTan lo W S %d nSub target (smallPrimes.take nP) ecs acc = true)
    (hW : W = %d * nSub) (hS : 0 < S) (hlo_s : %d < lo)
    (hp : prev_hi = lo - 1) (hn : lo + W * ecs.length - 1 = next_hi) (hnl : lo + W * ecs.length = next_lo)
    (hprev : ((S : ℝ) * Chebyshev.theta (prev_hi : ℝ) ≤ (acc : ℝ)) ∧
      ∀ x : ℝ, (base : ℝ) ≤ x → x < (lo : ℝ) → Chebyshev.theta x < x) :
    ((S : ℝ) * Chebyshev.theta (next_hi : ℝ) ≤ (target : ℝ)) ∧
    ∀ x : ℝ, (base : ℝ) ≤ x → x < (next_lo : ℝ) → Chebyshev.theta x < x := by
  unfold checkChunkBoundTan at hchk
  obtain ⟨ha, hb⟩ := checkChunkBoundLoop_sound hW (by norm_num) hS (by omega) (smallPrimes_take_for_lo hlo_s) (hp ▸ hprev.1) hchk
  refine ⟨theta_cast_step hn ha, fun x hx1 hx2 => ?_⟩
  by_cases hlt : x < (lo : ℝ)
  · exact hprev.2 x hx1 hlt
  · push Not at hlt
    exact hb x hlt (hnl ▸ hx2)
`,
		subK, subW, sb,
		subK, subW, sb,
		subK, subW, sb,
	)

	// Phase 1
	fmt.Fprintf(&b, "\n/-! ### 6. Phase 1: `[%d, %d]` -/\n\n", sb+1, loN)
	prevThm := "theta_small_le"
	prevEnd := sb
	p1TanStart := 0
	for p1TanStart < len(c.P1Blocks) && c.P1Blocks[p1TanStart].Exact {
		blk := c.P1Blocks[p1TanStart]
		w := blk.NSub * subW
		endN := blk.Lo + w - 1
		fmt.Fprintf(&b,
			"private theorem p1_chk_%d :\n"+
				"    checkSubSums (survMask %d %d smallPrimes) %d %d\n"+
				"      %s\n"+
				"      %s\n"+
				"      %s %s = true := by decide +kernel\n\n",
			p1TanStart, blk.Lo, w, blk.Lo, S,
			formatIntList(blk.Es, "        ", 32),
			formatUint64List(blk.Cs, "        ", 10),
			blk.AccIn.String(), blk.AccOut.String(),
		)
		fmt.Fprintf(&b,
			"private theorem p1_step_%d : (%d : ℝ) * Chebyshev.theta ((%d : Nat) : ℝ) ≤ (%s : ℝ) :=\n"+
				"  theta_cast_step (a := %d + %d - 1) (b := %d) (by norm_num) (checkSubSums_block p1_chk_%d (n_sub := %d) rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (theta_cast_step (a := %d) (b := %d - 1) (by norm_num) %s))\n\n",
			p1TanStart, S, endN, blk.AccOut.String(), blk.Lo, w, endN, p1TanStart, blk.NSub, prevEnd, blk.Lo, prevThm,
		)
		prevThm = fmt.Sprintf("p1_step_%d", p1TanStart)
		prevEnd = endN
		p1TanStart++
	}

	p1Chunks := groupTanChunks(c.P1Blocks[p1TanStart:], subW, c.SmallPrimes)
	for i, ch := range p1Chunks {
		idx := p1TanStart + i
		fmt.Fprintf(&b,
			"private theorem p1_chk_%d : checkChunkSumTan %d %d %d %d %d %s (smallPrimes.take %d) %s %s = true := by decide +kernel\n"+
				"private theorem p1_step_%d : (%d : ℝ) * Chebyshev.theta ((%d : Nat) : ℝ) ≤ (%s : ℝ) :=\n"+
				"  chunkSumTan_step p1_chk_%d rfl (by norm_num) (by norm_num) rfl rfl %s\n\n",
			idx, ch.lo, ch.blkW, S, subK, ch.nSub, ch.accOut.String(), ch.nPrimes,
			formatECPairs(ch.ecs, "    ", 4), ch.accIn.String(),
			idx, S, ch.endHi, ch.accOut.String(), idx, prevThm,
		)
		prevThm = fmt.Sprintf("p1_step_%d", idx)
		prevEnd = ch.endHi
	}

	if t := c.P1Tail; t != nil {
		fmt.Fprintf(&b,
			"private theorem p1_tail_log : checkLogUB %d %d %d %d = true := by decide +kernel\n"+
				"private theorem p1_tail_pop : %s + popNat (survMask %d %d smallPrimes) %d * %d ≤ %s := by decide +kernel\n\n",
			t.Lo+t.Len-1, t.E, S, t.C,
			t.AccIn.String(), t.Lo, t.Len, t.PopK, t.C, t.AccOut.String(),
		)
		fmt.Fprintf(&b, `theorem theta_lo_le : (%d : ℝ) * Chebyshev.theta ((%d : Nat) : ℝ) ≤ (%s : ℝ) := by
  have h := theta_cast_step (a := %d) (b := %d) (by norm_num) %s
  have hcnt := card_primes_Ico_le_popNat (lo := %d) (m := survMask %d %d smallPrimes) (w := %d) (k := %d)
    (by norm_num) (fun i hi hp => testBit_survMask_of_prime hi (smallPrimes_for_lo (by norm_num)) hp)
  have hstep := sum_log_primes_Ico_le (lo := %d) (w := %d) (by norm_num : 0 < %d) (by norm_num) p1_tail_log
  have hsplit := theta_split (a := %d) (b := %d) (by norm_num)
  have hpop_r : ((%s + popNat (survMask %d %d smallPrimes) %d * %d : Nat) : ℝ) ≤ (%s : ℝ) := by exact_mod_cast p1_tail_pop
  have hc_le : (((Finset.Ico %d (%d + %d)).filter Nat.Prime).card * %d : Nat) ≤ popNat (survMask %d %d smallPrimes) %d * %d := Nat.mul_le_mul_right %d hcnt
  have hc_le_r : ((((Finset.Ico %d (%d + %d)).filter Nat.Prime).card * %d : Nat) : ℝ) ≤ ((popNat (survMask %d %d smallPrimes) %d * %d : Nat) : ℝ) := by exact_mod_cast hc_le
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hpop_r hc_le_r hstep h hsplit
  rw [show %d + 1 = %d by norm_num, show %d + 1 = %d + %d by norm_num] at hsplit
  rw [Nat.cast_ofNat, hsplit, mul_add]
  linarith
`,
			S, loN, c.AccLo.String(),
			prevEnd, t.Lo-1, prevThm,
			t.Lo, t.Lo, t.Len, t.Len, t.PopK,
			t.Lo, t.Len, S,
			t.Lo-1, loN,
			t.AccIn.String(), t.Lo, t.Len, t.PopK, t.C, t.AccOut.String(),
			t.Lo, t.Lo, t.Len, t.C, t.Lo, t.Len, t.PopK, t.C, t.C,
			t.Lo, t.Lo, t.Len, t.C, t.Lo, t.Len, t.PopK, t.C,
			t.Lo-1, t.Lo, loN, t.Lo, t.Len,
		)
	} else {
		fmt.Fprintf(&b,
			"theorem theta_lo_le : (%d : ℝ) * Chebyshev.theta ((%d : Nat) : ℝ) ≤ (%s : ℝ) := theta_cast_step (a := %d) (b := %d) (by norm_num) %s\n",
			S, loN, c.AccLo.String(), prevEnd, loN, prevThm,
		)
	}

	// Phase 2
	fmt.Fprintf(&b, "\n/-! ### 7. Phase 2: `(%d, %d]` -/\n\n", loN, hiN)
	p2StepCount := 0
	lastP2End := loN
	lastP2Next := loN + 1

	if hasExactP2 {
		for i, blk := range c.P2Blocks {
			w := blk.NSub * subW
			endN := blk.Lo + w - 1
			endNext := blk.Lo + w
			fmt.Fprintf(&b,
				"private theorem p2_chk_%d :\n"+
					"    checkSubBounds (survMask %d %d smallPrimes) %d %d\n"+
					"      %s\n"+
					"      %s\n"+
					"      %s %s = true := by decide +kernel\n\n",
				i, blk.Lo, w, blk.Lo, S,
				formatIntList(blk.Es, "        ", 32),
				formatUint64List(blk.Cs, "        ", 10),
				blk.AccIn.String(), blk.AccOut.String(),
			)
			if i == 0 {
				fmt.Fprintf(&b,
					"private theorem p2_step_0 :\n"+
						"    ((%d : ℝ) * Chebyshev.theta ((%d : Nat) : ℝ) ≤ (%s : ℝ)) ∧\n"+
						"    ∀ x : ℝ, ((%d : Nat) : ℝ) ≤ x → x < ((%d : Nat) : ℝ) → Chebyshev.theta x < x := by\n"+
						"  obtain ⟨hacc, hbd⟩ := checkSubBounds_block p2_chk_0 (n_sub := %d) rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (theta_cast_step (a := %d) (b := %d - 1) (by norm_num) theta_lo_le)\n"+
						"  exact ⟨theta_cast_step (a := %d + %d - 1) (b := %d) (by norm_num) hacc, hbd⟩\n\n",
					S, endN, blk.AccOut.String(), loN+1, endNext, blk.NSub, loN, blk.Lo, blk.Lo, w, endN,
				)
			} else {
				fmt.Fprintf(&b,
					"private theorem p2_step_%d :\n"+
						"    ((%d : ℝ) * Chebyshev.theta ((%d : Nat) : ℝ) ≤ (%s : ℝ)) ∧\n"+
						"    ∀ x : ℝ, ((%d : Nat) : ℝ) ≤ x → x < ((%d : Nat) : ℝ) → Chebyshev.theta x < x := by\n"+
						"  obtain ⟨hacc, hbd⟩ := checkSubBounds_block p2_chk_%d (n_sub := %d) rfl rfl rfl (by norm_num) (by norm_num) (by norm_num) (theta_cast_step (a := %d) (b := %d - 1) (by norm_num) p2_step_%d.1)\n"+
						"  refine ⟨theta_cast_step (a := %d + %d - 1) (b := %d) (by norm_num) hacc, fun x hx1 hx2 => ?_⟩\n"+
						"  by_cases hprev : x < ((%d : Nat) : ℝ)\n"+
						"  · exact p2_step_%d.2 x hx1 hprev\n"+
						"  · push Not at hprev\n"+
						"    exact hbd x hprev hx2\n\n",
					i, S, endN, blk.AccOut.String(), loN+1, endNext, i, blk.NSub, lastP2End, blk.Lo, i-1, blk.Lo, w, endN, lastP2Next, i-1,
				)
			}
			p2StepCount = i + 1
			lastP2End = endN
			lastP2Next = endNext
		}
	} else {
		p2Chunks := groupTanChunks(c.P2Blocks, subW, c.SmallPrimes)
		for i, ch := range p2Chunks {
			fmt.Fprintf(&b,
				"private theorem p2_chk_%d : checkChunkBoundTan %d %d %d %d %d %s (smallPrimes.take %d) %s %s = true := by decide +kernel\n",
				i, ch.lo, ch.blkW, S, subK, ch.nSub, ch.accOut.String(), ch.nPrimes,
				formatECPairs(ch.ecs, "    ", 4), ch.accIn.String(),
			)
			if i == 0 {
				fmt.Fprintf(&b,
					"private theorem p2_step_0 :\n"+
						"    ((%d : ℝ) * Chebyshev.theta ((%d : Nat) : ℝ) ≤ (%s : ℝ)) ∧\n"+
						"    ∀ x : ℝ, ((%d : Nat) : ℝ) ≤ x → x < ((%d : Nat) : ℝ) → Chebyshev.theta x < x :=\n"+
						"  chunkBoundTan_first p2_chk_0 rfl (by norm_num) (by norm_num) rfl rfl rfl theta_lo_le\n\n",
					S, ch.endHi, ch.accOut.String(), loN+1, ch.nextLo,
				)
			} else {
				fmt.Fprintf(&b,
					"private theorem p2_step_%d :\n"+
						"    ((%d : ℝ) * Chebyshev.theta ((%d : Nat) : ℝ) ≤ (%s : ℝ)) ∧\n"+
						"    ∀ x : ℝ, ((%d : Nat) : ℝ) ≤ x → x < ((%d : Nat) : ℝ) → Chebyshev.theta x < x :=\n"+
						"  chunkBoundTan_chain p2_chk_%d rfl (by norm_num) (by norm_num) rfl rfl rfl p2_step_%d\n\n",
					i, S, ch.endHi, ch.accOut.String(), loN+1, ch.nextLo, i, i-1,
				)
			}
			p2StepCount = i + 1
			lastP2End = ch.endHi
			lastP2Next = ch.nextLo
		}
	}

	if t := c.P2Tail; t != nil {
		fmt.Fprintf(&b,
			"private theorem p2_tail_log : checkLogUB %d %d %d %d = true := by decide +kernel\n"+
				"private theorem p2_tail_pop : %s + popNat (survMask %d %d smallPrimes) %d * %d < %d * %d := by decide +kernel\n\n",
			t.Lo+t.Len-1, t.E, S, t.C,
			t.AccIn.String(), t.Lo, t.Len, t.PopK, t.C, t.Lo, S,
		)
	}

	// Internal main proof
	fmt.Fprintf(&b,
		"theorem main_proof (x : ℝ) (hx : (%d : ℝ) < x)\n    (hx' : x ≤ %d) : Chebyshev.theta x < x := by\n",
		loN, hiN,
	)
	fmt.Fprintf(&b, `  by_cases h0 : x < ((%d : Nat) : ℝ)
  · have hfl : ⌊x⌋₊ = %d := (Nat.floor_eq_iff (by linarith)).mpr ⟨by norm_num at h0 ⊢; linarith, by norm_num at h0 ⊢; linarith⟩
    have heq : Chebyshev.theta x = Chebyshev.theta ((%d : Nat) : ℝ) := by
      unfold Chebyshev.theta; rw [hfl, Nat.floor_natCast]
    have hlo_ub : (%d : ℝ) * Chebyshev.theta ((%d : Nat) : ℝ) ≤ (%s : ℝ) := theta_lo_le
    rw [heq]; have : Chebyshev.theta ((%d : Nat) : ℝ) ≤ (%s : ℝ) / (%d : ℝ) := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < %d)]; linarith [hlo_ub]
    linarith
  · push Not at h0
`,
		loN+1, loN, loN, S, loN, c.AccLo.String(), loN, c.AccLo.String(), S, S,
	)

	if p2StepCount > 0 {
		lastIdx := p2StepCount - 1
		if c.P2Tail == nil {
			fmt.Fprintf(&b, "    exact p2_step_%d.2 x h0 (by norm_num at hx' ⊢; linarith)\n", lastIdx)
		} else {
			t := c.P2Tail
			fmt.Fprintf(&b, `    by_cases hmain : x < ((%d : Nat) : ℝ)
    · exact p2_step_%d.2 x h0 hmain
    · push Not at hmain
      have h := theta_cast_step (a := %d) (b := %d) (by norm_num) p2_step_%d.1
      have hcnt := card_primes_Ico_le_popNat (lo := %d) (m := survMask %d %d smallPrimes) (w := %d) (k := %d)
        (by norm_num) (fun i hi hp => testBit_survMask_of_prime hi (smallPrimes_for_lo (by norm_num)) hp)
      have hstep := sum_log_primes_Ico_le (lo := %d) (w := %d) (by norm_num : 0 < %d) (by norm_num) p2_tail_log
      have hsplit := theta_split (a := %d) (b := %d) (by norm_num)
      have hpop_r : ((%s + popNat (survMask %d %d smallPrimes) %d * %d : Nat) : ℝ) < (%d : ℝ) * (%d : ℝ) := by exact_mod_cast p2_tail_pop
      have hc_le : (((Finset.Ico %d (%d + %d)).filter Nat.Prime).card * %d : Nat) ≤ popNat (survMask %d %d smallPrimes) %d * %d := Nat.mul_le_mul_right %d hcnt
      have hc_le_r : ((((Finset.Ico %d (%d + %d)).filter Nat.Prime).card * %d : Nat) : ℝ) ≤ ((popNat (survMask %d %d smallPrimes) %d * %d : Nat) : ℝ) := by exact_mod_cast hc_le
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hpop_r hc_le_r hstep h hsplit
      rw [show %d + 1 = %d by norm_num, show %d + 1 = %d + %d by norm_num] at hsplit
      have hfl : ⌊x⌋₊ ≤ %d := Nat.floor_le_of_le (by norm_num; linarith)
      have hmono : Chebyshev.theta x ≤ Chebyshev.theta ((%d : Nat) : ℝ) := by
        unfold Chebyshev.theta; rw [Nat.floor_natCast]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p _ _ => ?_)
        · simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢; exact ⟨⟨hp.1.1, le_trans hp.1.2 hfl⟩, hp.2⟩
        · by_cases hp0 : p = 0
          · subst hp0; simp
          · exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hp0)
      have htheta_lt : Chebyshev.theta ((%d : Nat) : ℝ) < (%d : ℝ) := by
        rw [Nat.cast_ofNat, hsplit]
        have hmul : (%d : ℝ) * (Chebyshev.theta (%d : ℝ) + ∑ p ∈ (Finset.Ico %d (%d + %d)).filter Nat.Prime, Real.log (p : ℝ)) < (%d : ℝ) * (%d : ℝ) := by
          linarith [h, hstep, hc_le_r, hpop_r]
        linarith
      have hlo_le : (%d : ℝ) ≤ x := by norm_num at hmain ⊢; linarith
      linarith
`,
				lastP2Next, lastIdx,
				lastP2End, t.Lo-1, lastIdx,
				t.Lo, t.Lo, t.Len, t.Len, t.PopK,
				t.Lo, t.Len, S,
				t.Lo-1, hiN,
				t.AccIn.String(), t.Lo, t.Len, t.PopK, t.C, t.Lo, S,
				t.Lo, t.Lo, t.Len, t.C, t.Lo, t.Len, t.PopK, t.C, t.C,
				t.Lo, t.Lo, t.Len, t.C, t.Lo, t.Len, t.PopK, t.C,
				t.Lo-1, t.Lo, hiN, t.Lo, t.Len,
				hiN, hiN,
				hiN, t.Lo,
				S, t.Lo-1, t.Lo, t.Lo, t.Len, t.Lo, S,
				t.Lo,
			)
		}
	} else if c.P2Tail != nil {
		t := c.P2Tail
		fmt.Fprintf(&b, `    have h := theta_cast_step (a := %d) (b := %d) (by norm_num) theta_lo_le
    have hcnt := card_primes_Ico_le_popNat (lo := %d) (m := survMask %d %d smallPrimes) (w := %d) (k := %d)
      (by norm_num) (fun i hi hp => testBit_survMask_of_prime hi (smallPrimes_for_lo (by norm_num)) hp)
    have hstep := sum_log_primes_Ico_le (lo := %d) (w := %d) (by norm_num : 0 < %d) (by norm_num) p2_tail_log
    have hsplit := theta_split (a := %d) (b := %d) (by norm_num)
    have hpop_r : ((%s + popNat (survMask %d %d smallPrimes) %d * %d : Nat) : ℝ) < (%d : ℝ) * (%d : ℝ) := by exact_mod_cast p2_tail_pop
    have hc_le : (((Finset.Ico %d (%d + %d)).filter Nat.Prime).card * %d : Nat) ≤ popNat (survMask %d %d smallPrimes) %d * %d := Nat.mul_le_mul_right %d hcnt
    have hc_le_r : ((((Finset.Ico %d (%d + %d)).filter Nat.Prime).card * %d : Nat) : ℝ) ≤ ((popNat (survMask %d %d smallPrimes) %d * %d : Nat) : ℝ) := by exact_mod_cast hc_le
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hpop_r hc_le_r hstep h hsplit
    rw [show %d + 1 = %d by norm_num, show %d + 1 = %d + %d by norm_num] at hsplit
    have hfl : ⌊x⌋₊ ≤ %d := Nat.floor_le_of_le (by norm_num; linarith)
    have hmono : Chebyshev.theta x ≤ Chebyshev.theta ((%d : Nat) : ℝ) := by
      unfold Chebyshev.theta; rw [Nat.floor_natCast]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p _ _ => ?_)
      · simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢; exact ⟨⟨hp.1.1, le_trans hp.1.2 hfl⟩, hp.2⟩
      · by_cases hp0 : p = 0
        · subst hp0; simp
        · exact Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hp0)
    have htheta_lt : Chebyshev.theta ((%d : Nat) : ℝ) < (%d : ℝ) := by
      rw [Nat.cast_ofNat, hsplit]
      have hmul : (%d : ℝ) * (Chebyshev.theta (%d : ℝ) + ∑ p ∈ (Finset.Ico %d (%d + %d)).filter Nat.Prime, Real.log (p : ℝ)) < (%d : ℝ) * (%d : ℝ) := by
        linarith [h, hstep, hc_le_r, hpop_r]
      linarith
    have hlo_le : (%d : ℝ) ≤ x := by norm_num at h0 ⊢; linarith
    linarith
`,
			loN, t.Lo-1,
			t.Lo, t.Lo, t.Len, t.Len, t.PopK,
			t.Lo, t.Len, S,
			t.Lo-1, hiN,
			t.AccIn.String(), t.Lo, t.Len, t.PopK, t.C, t.Lo, S,
			t.Lo, t.Lo, t.Len, t.C, t.Lo, t.Len, t.PopK, t.C, t.C,
			t.Lo, t.Lo, t.Len, t.C, t.Lo, t.Len, t.PopK, t.C,
			t.Lo-1, t.Lo, hiN, t.Lo, t.Len,
			hiN, hiN,
			hiN, t.Lo,
			S, t.Lo-1, t.Lo, t.Lo, t.Len, t.Lo, S,
			t.Lo,
		)
	}

	fmt.Fprintf(&b,
		"\nend Internal\n\n"+
			"theorem %s (x : ℝ) (hx : (%d : ℝ) < x)\n"+
			"    (hx' : x ≤ %d) : Chebyshev.theta x < x :=\n"+
			"  Internal.main_proof x hx hx'\n\n"+
			"end %s\n",
		c.Spec.Theorem, loN, hiN, c.Spec.Namespace,
	)
	return b.String()
}
