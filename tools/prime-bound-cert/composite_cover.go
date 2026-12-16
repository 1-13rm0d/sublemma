package main

import (
	"fmt"
	"math/big"
	"strings"
)

const (
	modeCompositeCover             = "composite_cover"
	maxCompositeCoverExponent      = 2048
	maxCompositeCoverMultiplier    = 4096
	maxCompositeCoverSpan          = 4096
	maxCompositeCoverPrimorialCap  = 2000
	maxCompositeCoverSeedDigits    = 1024
	maxCompositeCoverFermatBase    = 1000
	maxCompositeCoverChunkSize     = 256
	defaultCompositeCoverPrimorial = 1000
	defaultCompositeCoverBase      = 3
	defaultCompositeCoverChunk     = 72
)

// CompositeCoverSpec is the parsed, validated spec for mode="composite_cover".
// It certifies that every p(k) = k * 2^n - 1 for k in [KMin, KMax] is composite via
// a hybrid proper-factor GCD check (1 < gcd(seed, p) < p) followed by a base-a Fermat
// check (a^(k * 2^n) mod p != a^2 mod p).
type CompositeCoverSpec struct {
	Exponent         int
	KMin             int
	KMax             int
	SeedPrimorialCap int
	Seed             *big.Int
	FermatBase       int
	ChunkSize        int
}

// CompositeCoverResult holds the deterministic verification breakdown for mode="composite_cover".
type CompositeCoverResult struct {
	Exponent         int `json:"exponent"`
	KMin             int `json:"k_min"`
	KMax             int `json:"k_max"`
	FermatBase       int `json:"fermat_base"`
	SeedPrimorialCap int `json:"seed_primorial_cap,omitempty"`
	SeedDigits       int `json:"seed_digits"`
	TotalMultipliers int `json:"total_multipliers"`
	GCDCount         int `json:"gcd_count"`
	FermatCount      int `json:"fermat_count"`
	UncoveredCount   int `json:"uncovered_count"`
	FirstUncoveredK  int `json:"first_uncovered_k,omitempty"`
	ChunkSize        int `json:"chunk_size"`
	NumBlocks        int `json:"num_blocks"`
}

func computePrimorial(capVal int) *big.Int {
	prod := big.NewInt(1)
	if capVal < 2 {
		return prod
	}
	sieve := make([]bool, capVal+1)
	for i := 2; i <= capVal; i++ {
		if sieve[i] {
			continue
		}
		prod.Mul(prod, big.NewInt(int64(i)))
		for j := i * i; j <= capVal; j += i {
			sieve[j] = true
		}
	}
	return prod
}

func parseCompositeCoverSpec(raw rawSpec) (*CompositeCoverSpec, error) {
	if raw.Exponent == nil || *raw.Exponent < 1 || *raw.Exponent > maxCompositeCoverExponent {
		return nil, fmt.Errorf("composite_cover: exponent must be in [1, %d]", maxCompositeCoverExponent)
	}
	if raw.KMin == nil || raw.KMax == nil {
		return nil, fmt.Errorf("composite_cover: k_min and k_max are required")
	}
	kMin := *raw.KMin
	kMax := *raw.KMax
	if kMin < 1 || kMax < kMin || kMax > maxCompositeCoverMultiplier {
		return nil, fmt.Errorf("composite_cover: require 1 <= k_min <= k_max <= %d (got [%d, %d])", maxCompositeCoverMultiplier, kMin, kMax)
	}
	if kMax-kMin+1 > maxCompositeCoverSpan {
		return nil, fmt.Errorf("composite_cover: multiplier span exceeds %d", maxCompositeCoverSpan)
	}

	fermatBase := defaultCompositeCoverBase
	if raw.FermatBase != nil {
		fermatBase = *raw.FermatBase
	}
	if fermatBase < 2 || fermatBase > maxCompositeCoverFermatBase {
		return nil, fmt.Errorf("composite_cover: fermat_base must be in [2, %d]", maxCompositeCoverFermatBase)
	}

	chunkSize := defaultCompositeCoverChunk
	if raw.ChunkSize != nil {
		chunkSize = *raw.ChunkSize
	}
	if chunkSize < 1 || chunkSize > maxCompositeCoverChunkSize {
		return nil, fmt.Errorf("composite_cover: chunk_size must be in [1, %d]", maxCompositeCoverChunkSize)
	}

	var seed *big.Int
	primorialCap := 0
	if raw.Seed != nil && raw.SeedPrimorialCap != nil {
		return nil, fmt.Errorf("composite_cover: specify at most one of seed or seed_primorial_cap")
	}
	if raw.Seed != nil {
		s := strings.TrimSpace(*raw.Seed)
		if s == "" || len(s) > maxCompositeCoverSeedDigits {
			return nil, fmt.Errorf("composite_cover: seed must be a decimal integer with 1..%d digits", maxCompositeCoverSeedDigits)
		}
		for i := 0; i < len(s); i++ {
			if s[i] < '0' || s[i] > '9' {
				return nil, fmt.Errorf("composite_cover: seed must contain ASCII digits only")
			}
		}
		parsed, ok := new(big.Int).SetString(s, 10)
		if !ok || parsed.Cmp(big.NewInt(1)) <= 0 {
			return nil, fmt.Errorf("composite_cover: seed must be > 1")
		}
		seed = parsed
	} else {
		primorialCap = defaultCompositeCoverPrimorial
		if raw.SeedPrimorialCap != nil {
			primorialCap = *raw.SeedPrimorialCap
		}
		if primorialCap < 2 || primorialCap > maxCompositeCoverPrimorialCap {
			return nil, fmt.Errorf("composite_cover: seed_primorial_cap must be in [2, %d]", maxCompositeCoverPrimorialCap)
		}
		seed = computePrimorial(primorialCap)
	}

	return &CompositeCoverSpec{
		Exponent:         *raw.Exponent,
		KMin:             kMin,
		KMax:             kMax,
		SeedPrimorialCap: primorialCap,
		Seed:             seed,
		FermatBase:       fermatBase,
		ChunkSize:        chunkSize,
	}, nil
}

func verifyCompositeCover(cc *CompositeCoverSpec, res Result) Result {
	if cc == nil {
		res.Reason = "missing_spec"
		res.Detail = "missing composite_cover spec"
		return res
	}

	span := cc.KMax - cc.KMin + 1
	numBlocks := (span + cc.ChunkSize - 1) / cc.ChunkSize
	out := &CompositeCoverResult{
		Exponent:         cc.Exponent,
		KMin:             cc.KMin,
		KMax:             cc.KMax,
		FermatBase:       cc.FermatBase,
		SeedPrimorialCap: cc.SeedPrimorialCap,
		SeedDigits:       len(cc.Seed.String()),
		TotalMultipliers: span,
		ChunkSize:        cc.ChunkSize,
		NumBlocks:        numBlocks,
	}

	twoPowN := new(big.Int).Lsh(big.NewInt(1), uint(cc.Exponent))
	baseBig := big.NewInt(int64(cc.FermatBase))
	baseSq := new(big.Int).Mul(baseBig, baseBig)
	one := big.NewInt(1)

	p := new(big.Int)
	d := new(big.Int)
	exp := new(big.Int)
	lhs := new(big.Int)
	rhs := new(big.Int)

	for k := cc.KMin; k <= cc.KMax; k++ {
		exp.Mul(big.NewInt(int64(k)), twoPowN)
		p.Sub(exp, one)
		if p.Cmp(one) <= 0 {
			res.Reason = "trivial_candidate"
			res.Detail = fmt.Sprintf("composite_cover: k=%d yields trivial candidate p=%s <= 1", k, p.String())
			res.CompositeCover = out
			return res
		}

		// Proper-factor GCD check: strictly require 1 < d < p.
		d.GCD(nil, nil, cc.Seed, p)
		if d.Cmp(one) > 0 && d.Cmp(p) < 0 {
			out.GCDCount++
			continue
		}

		// Base-a Fermat check: for prime p = k*2^n - 1 (with k*2^n >= 2),
		// a^(k*2^n) == a^2 (mod p) holds even when p | a. Inequality certifies compositeness;
		// equality is inconclusive (never accepted).
		lhs.Exp(baseBig, exp, p)
		rhs.Mod(baseSq, p)
		if lhs.Cmp(rhs) != 0 {
			out.FermatCount++
			continue
		}

		out.UncoveredCount++
		if out.FirstUncoveredK == 0 {
			out.FirstUncoveredK = k
		}
	}

	res.CompositeCover = out
	if out.UncoveredCount > 0 {
		res.Reason = "inconclusive"
		res.Detail = fmt.Sprintf(
			"composite_cover inconclusive: %d/%d multipliers uncovered (first uncovered k=%d; gcd=%d, fermat=%d)",
			out.UncoveredCount, out.TotalMultipliers, out.FirstUncoveredK, out.GCDCount, out.FermatCount,
		)
		return res
	}

	res.OK = true
	res.Detail = fmt.Sprintf(
		"verified composite cover for k*%d^%d-1 on k in [%d, %d] (%d total: %d proper-factor GCD, %d base-%d Fermat)",
		2, cc.Exponent, cc.KMin, cc.KMax, out.TotalMultipliers, out.GCDCount, out.FermatCount, cc.FermatBase,
	)
	return res
}

func emitCompositeCoverLean(spec *Spec, res Result) string {
	cc := spec.CompositeCover
	out := res.CompositeCover
	if cc == nil || out == nil || !res.OK {
		return ""
	}

	var b strings.Builder
	fmt.Fprintf(&b, "-- Generated by tools/prime-bound-cert (composite_cover, input sha256: %s)\n", res.InputSHA256)
	fmt.Fprintf(&b, "-- Cover: k * 2^%d - 1 for k in [%d, %d] (%d GCD, %d base-%d Fermat)\n\n",
		cc.Exponent, cc.KMin, cc.KMax, out.GCDCount, out.FermatCount, cc.FermatBase)

	fmt.Fprintf(&b, "private def ccSeed : Nat := %s\n\n", cc.Seed.String())
	b.WriteString("private def ccPowModFuel (m : Nat) : Nat → Nat → Nat → Nat → Nat\n")
	b.WriteString("  | 0, _, _, acc => acc\n")
	b.WriteString("  | f + 1, b, e, acc =>\n")
	b.WriteString("    if e == 0 then acc\n")
	b.WriteString("    else\n")
	b.WriteString("      let acc' := if e % 2 == 1 then (acc * b) % m else acc\n")
	b.WriteString("      ccPowModFuel m f ((b * b) % m) (e / 2) acc'\n\n")

	b.WriteString("private def ccPowMod (base exp m : Nat) : Nat :=\n")
	b.WriteString("  ccPowModFuel m 16 (base % m) exp (1 % m)\n\n")

	b.WriteString("private def ccSr (m : Nat) : Nat → Nat → Nat\n")
	b.WriteString("  | 0, x => x % m\n")
	b.WriteString("  | n + 1, x => ccSr m n ((x * x) % m)\n\n")

	fmt.Fprintf(&b, "private def ccReject (k : Nat) : Bool :=\n")
	fmt.Fprintf(&b, "  let p := k * 2 ^ %d - 1\n", cc.Exponent)
	b.WriteString("  let d := Nat.gcd ccSeed p\n")
	fmt.Fprintf(&b, "  if 1 < d && d < p then true else ccSr p %d (ccPowMod %d k p) != %d %% p\n\n",
		cc.Exponent, cc.FermatBase, cc.FermatBase*cc.FermatBase)

	fmt.Fprintf(&b, "private def ccCheckCell (k : Nat) : Bool :=\n")
	fmt.Fprintf(&b, "  if k ≤ %d then ccReject k else true\n\n", cc.KMax)

	fmt.Fprintf(&b, "private def ccCheckBlock (b : Nat) : Bool :=\n")
	fmt.Fprintf(&b, "  let rec loop (i : Nat) : Bool :=\n")
	b.WriteString("    match i with\n")
	b.WriteString("    | 0 => true\n")
	fmt.Fprintf(&b, "    | j + 1 => ccCheckCell (%d + %d * b + j) && loop j\n", cc.KMin, out.ChunkSize)
	fmt.Fprintf(&b, "  loop %d\n\n", out.ChunkSize)

	b.WriteString("private theorem ccCheckBlock_loop_true (b : Nat) : ∀ m : Nat,\n")
	fmt.Fprintf(&b, "    ccCheckBlock.loop b m = true → ∀ j : Nat, j < m → ccCheckCell (%d + %d * b + j) = true\n", cc.KMin, out.ChunkSize)
	b.WriteString("  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)\n")
	b.WriteString("  | m + 1, h, j, hj => by\n")
	b.WriteString("    simp only [ccCheckBlock.loop, Bool.and_eq_true] at h\n")
	b.WriteString("    by_cases hEq : j = m\n")
	b.WriteString("    · subst hEq; exact h.1\n")
	b.WriteString("    · exact ccCheckBlock_loop_true b m h.2 j (by omega)\n\n")

	fmt.Fprintf(&b, "private def ccCheckAll : Nat → Bool\n")
	b.WriteString("  | 0 => true\n")
	b.WriteString("  | b + 1 => ccCheckBlock b && ccCheckAll b\n\n")

	b.WriteString("private theorem ccCheckAll_true : ∀ nb : Nat,\n")
	b.WriteString("    ccCheckAll nb = true → ∀ b : Nat, b < nb → ccCheckBlock b = true\n")
	b.WriteString("  | 0, _, _, hb => absurd hb (Nat.not_lt_zero _)\n")
	b.WriteString("  | nb + 1, h, b, hb => by\n")
	b.WriteString("    simp only [ccCheckAll, Bool.and_eq_true] at h\n")
	b.WriteString("    by_cases hEq : b = nb\n")
	b.WriteString("    · subst hEq; exact h.1\n")
	b.WriteString("    · exact ccCheckAll_true nb h.2 b (by omega)\n\n")

	fmt.Fprintf(&b, "private theorem ccTable_ok : ccCheckAll %d = true := by\n", out.NumBlocks)
	b.WriteString("  decide +kernel\n\n")

	fmt.Fprintf(&b, "theorem %s (k : Nat) (hlo : %d ≤ k) (hhi : k ≤ %d) :\n", spec.TheoremName, cc.KMin, cc.KMax)
	b.WriteString("    ccReject k = true := by\n")
	fmt.Fprintf(&b, "  have hb : (k - %d) / %d < %d := by omega\n", cc.KMin, out.ChunkSize, out.NumBlocks)
	fmt.Fprintf(&b, "  have hj : (k - %d) %% %d < %d := Nat.mod_lt _ (by decide)\n", cc.KMin, out.ChunkSize, out.ChunkSize)
	fmt.Fprintf(&b, "  have hblk := ccCheckAll_true %d ccTable_ok ((k - %d) / %d) hb\n", out.NumBlocks, cc.KMin, out.ChunkSize)
	fmt.Fprintf(&b, "  have hcell := ccCheckBlock_loop_true ((k - %d) / %d) %d hblk ((k - %d) %% %d) hj\n",
		cc.KMin, out.ChunkSize, out.ChunkSize, cc.KMin, out.ChunkSize)
	fmt.Fprintf(&b, "  have hk : %d + %d * ((k - %d) / %d) + (k - %d) %% %d = k := by\n",
		cc.KMin, out.ChunkSize, cc.KMin, out.ChunkSize, cc.KMin, out.ChunkSize)
	fmt.Fprintf(&b, "    have hdiv := Nat.div_add_mod (k - %d) %d\n", cc.KMin, out.ChunkSize)
	b.WriteString("    omega\n")
	b.WriteString("  rw [hk] at hcell\n")
	b.WriteString("  simp only [ccCheckCell, hhi, ite_true] at hcell\n")
	b.WriteString("  exact hcell\n\n")

	fmt.Fprintf(&b, "theorem %s_witness (k : Nat) (hlo : %d ≤ k) (hhi : k ≤ %d) :\n", spec.TheoremName, cc.KMin, cc.KMax)
	fmt.Fprintf(&b, "    let p := k * 2 ^ %d - 1\n", cc.Exponent)
	fmt.Fprintf(&b, "    (1 < Nat.gcd ccSeed p ∧ Nat.gcd ccSeed p < p ∧ Nat.gcd ccSeed p ∣ p) ∨\n")
	fmt.Fprintf(&b, "    ccSr p %d (ccPowMod %d k p) ≠ %d %% p := by\n", cc.Exponent, cc.FermatBase, cc.FermatBase*cc.FermatBase)
	fmt.Fprintf(&b, "  have h := %s k hlo hhi\n", spec.TheoremName)
	b.WriteString("  dsimp only [ccReject] at h\n")
	b.WriteString("  dsimp only\n")
	fmt.Fprintf(&b, "  by_cases hd : 1 < Nat.gcd ccSeed (k * 2 ^ %d - 1) ∧ Nat.gcd ccSeed (k * 2 ^ %d - 1) < k * 2 ^ %d - 1\n",
		cc.Exponent, cc.Exponent, cc.Exponent)
	fmt.Fprintf(&b, "  · exact Or.inl ⟨hd.1, hd.2, Nat.gcd_dvd_right ccSeed (k * 2 ^ %d - 1)⟩\n", cc.Exponent)
	b.WriteString("  · right\n")
	b.WriteString("    have hcond : (decide (1 < Nat.gcd ccSeed (k * 2 ^ " + fmt.Sprintf("%d", cc.Exponent) + " - 1)) && decide (Nat.gcd ccSeed (k * 2 ^ " + fmt.Sprintf("%d", cc.Exponent) + " - 1) < k * 2 ^ " + fmt.Sprintf("%d", cc.Exponent) + " - 1)) = false := by\n")
	b.WriteString("      cases h1 : decide (1 < Nat.gcd ccSeed (k * 2 ^ " + fmt.Sprintf("%d", cc.Exponent) + " - 1))\n")
	b.WriteString("      · rfl\n")
	b.WriteString("      · cases h2 : decide (Nat.gcd ccSeed (k * 2 ^ " + fmt.Sprintf("%d", cc.Exponent) + " - 1) < k * 2 ^ " + fmt.Sprintf("%d", cc.Exponent) + " - 1)\n")
	b.WriteString("        · rfl\n")
	b.WriteString("        · exact absurd ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩ hd\n")
	b.WriteString("    rw [hcond] at h\n")
	b.WriteString("    simp only [Bool.false_eq_true, ite_false, bne_iff_ne, ne_eq] at h\n")
	b.WriteString("    exact h\n")

	return b.String()
}
