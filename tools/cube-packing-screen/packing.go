package main

import (
	"fmt"
	"math/bits"
	"sort"
	"strings"
)

// Verdict describes the deterministic outcome of the pair-hull packing screen.
type Verdict string

const (
	VerdictCertifiedLower Verdict = "certified_lower_bound"
	VerdictFalsifiedUpper Verdict = "falsified_upper_bound"
	VerdictInconclusive   Verdict = "inconclusive"
)

// ScreenResult is the structured output of ScreenCubeCover.
type ScreenResult struct {
	Vars        int     `json:"vars"`
	Table       uint64  `json:"table"`
	Lo          uint32  `json:"lo"`
	Hi          uint32  `json:"hi"`
	Cap         int     `json:"cap"`
	Mode        string  `json:"mode"`
	Verdict     Verdict `json:"verdict"`
	Packing     []int   `json:"packing,omitempty"`
	PackingSize int     `json:"packing_size"`
	Detail      string  `json:"detail"`
}

// PairHullWitness tests whether positive rows a and b of table are separated by
// at least one zero bit inside their subcube hull { (a & b) | s : s ⊆ (a ^ b) }.
func PairHullWitness(table uint64, a, b int) (separated bool, zeroWitness int) {
	if a == b || a < 0 || b < 0 || a >= 64 || b >= 64 {
		return false, -1
	}
	if ((table>>uint(a))&1) == 0 || ((table>>uint(b))&1) == 0 {
		return false, -1
	}
	base := a & b
	diff := a ^ b
	for sub := diff; ; sub = (sub - 1) & diff {
		z := base | sub
		if ((table >> uint(z)) & 1) == 0 {
			return true, z
		}
		if sub == 0 {
			break
		}
	}
	return false, -1
}

// VerifyPacking checks that points are distinct positive rows in [0, 2^n) and
// that every unordered pair is separated by a zero bit in its subcube hull.
func VerifyPacking(n int, table uint64, points []int) error {
	if n < 1 || n > 6 {
		return fmt.Errorf("vars %d out of range [1, 6]", n)
	}
	maxRow := 1 << uint(n)
	seen := make(map[int]bool, len(points))
	for i, p := range points {
		if p < 0 || p >= maxRow {
			return fmt.Errorf("point[%d]=%d out of range [0, %d)", i, p, maxRow)
		}
		if seen[p] {
			return fmt.Errorf("duplicate packing point %d", p)
		}
		seen[p] = true
		if ((table >> uint(p)) & 1) == 0 {
			return fmt.Errorf("point %d is not a positive bit of table 0x%016x", p, table)
		}
	}
	for i := 0; i < len(points); i++ {
		for j := i + 1; j < len(points); j++ {
			if sep, _ := PairHullWitness(table, points[i], points[j]); !sep {
				return fmt.Errorf("points %d and %d are not pair-hull separated", points[i], points[j])
			}
		}
	}
	return nil
}

// VerifyPackingAgainstAllCubes independently enumerates all 3^n axis-aligned
// subcubes (digits 0, 1, 2=wildcard) wholly contained in table and verifies
// that no valid subcube covers more than one point in points.
func VerifyPackingAgainstAllCubes(n int, table uint64, points []int) error {
	if n < 1 || n > 6 {
		return fmt.Errorf("vars %d out of range [1, 6]", n)
	}
	maxRow := 1 << uint(n)
	var pointMask uint64
	for i, p := range points {
		if p < 0 || p >= maxRow {
			return fmt.Errorf("point[%d]=%d out of range [0, %d)", i, p, maxRow)
		}
		bit := uint64(1) << uint(p)
		if (pointMask & bit) != 0 {
			return fmt.Errorf("duplicate packing point %d", p)
		}
		if (table & bit) == 0 {
			return fmt.Errorf("point %d is not a positive bit of table", p)
		}
		pointMask |= bit
	}

	// Enumerate all 3^n cubes: digit 0 -> fixed 0, 1 -> fixed 1, 2 -> wildcard.
	totalCubes := 1
	for i := 0; i < n; i++ {
		totalCubes *= 3
	}
	for code := 0; code < totalCubes; code++ {
		tmp := code
		fixedMask := 0
		fixedVal := 0
		for bit := 0; bit < n; bit++ {
			d := tmp % 3
			tmp /= 3
			if d == 0 {
				fixedMask |= 1 << uint(bit)
			} else if d == 1 {
				fixedMask |= 1 << uint(bit)
				fixedVal |= 1 << uint(bit)
			}
		}
		var cubeRows uint64
		for r := 0; r < maxRow; r++ {
			if (r & fixedMask) == fixedVal {
				cubeRows |= uint64(1) << uint(r)
			}
		}
		if (cubeRows &^ table) != 0 {
			continue // cube is not contained in table
		}
		if hits := bits.OnesCount64(cubeRows & pointMask); hits > 1 {
			return fmt.Errorf("valid subcube (code=%d) covers %d packing points", code, hits)
		}
	}
	return nil
}

// FindPacking searches for a pair-hull packing of size >= targetSize (or the
// maximum packing when targetSize <= 0) using exact bitset branch-and-bound
// with greedy color-class upper bounds.
func FindPacking(n int, table uint64, targetSize int) []int {
	if n < 1 || n > 6 {
		return nil
	}
	maxRow := 1 << uint(n)
	var posRows []int
	for r := 0; r < maxRow; r++ {
		if ((table >> uint(r)) & 1) != 0 {
			posRows = append(posRows, r)
		}
	}
	m := len(posRows)
	if m == 0 {
		return nil
	}

	// Build incompatibility adjacency bitsets on indices 0..m-1.
	adj := make([]uint64, m)
	for i := 0; i < m; i++ {
		for j := i + 1; j < m; j++ {
			if sep, _ := PairHullWitness(table, posRows[i], posRows[j]); sep {
				adj[i] |= uint64(1) << uint(j)
				adj[j] |= uint64(1) << uint(i)
			}
		}
	}

	// Order vertices by descending degree for tight initial cliques and pruning.
	order := make([]int, m)
	for i := range order {
		order[i] = i
	}
	sort.Slice(order, func(a, b int) bool {
		da := bits.OnesCount64(adj[order[a]])
		db := bits.OnesCount64(adj[order[b]])
		if da != db {
			return da > db
		}
		return posRows[order[a]] < posRows[order[b]]
	})

	// Remap adjacency into degree-sorted index space.
	invOrder := make([]int, m)
	for newIdx, oldIdx := range order {
		invOrder[oldIdx] = newIdx
	}
	sAdj := make([]uint64, m)
	for newIdx, oldIdx := range order {
		mask := adj[oldIdx]
		var mapped uint64
		for mask != 0 {
			j := bits.TrailingZeros64(mask)
			mask &= mask - 1
			mapped |= uint64(1) << uint(invOrder[j])
		}
		sAdj[newIdx] = mapped
	}

	var best []int
	cur := make([]int, 0, m)
	stopEarly := false

	// Greedy sequential coloring produces a valid upper bound on clique size in cand.
	colorSort := func(cand uint64) (verts []int, bounds []int) {
		verts = make([]int, 0, bits.OnesCount64(cand))
		bounds = make([]int, 0, bits.OnesCount64(cand))
		rem := cand
		color := 0
		for rem != 0 {
			color++
			avail := rem
			for avail != 0 {
				v := bits.TrailingZeros64(avail)
				vBit := uint64(1) << uint(v)
				verts = append(verts, v)
				bounds = append(bounds, color)
				rem &^= vBit
				avail &^= vBit | sAdj[v]
			}
		}
		return verts, bounds
	}

	var expand func(cand uint64)
	expand = func(cand uint64) {
		if stopEarly {
			return
		}
		if cand == 0 {
			if len(cur) > len(best) {
				best = append(best[:0], cur...)
				if targetSize > 0 && len(best) >= targetSize {
					stopEarly = true
				}
			}
			return
		}
		verts, bounds := colorSort(cand)
		for idx := len(verts) - 1; idx >= 0; idx-- {
			if stopEarly {
				return
			}
			if len(cur)+bounds[idx] <= len(best) {
				return
			}
			v := verts[idx]
			vBit := uint64(1) << uint(v)
			cur = append(cur, v)
			expand(cand & sAdj[v])
			cur = cur[:len(cur)-1]
			cand &^= vBit
		}
	}

	allMask := ^uint64(0)
	if m < 64 {
		allMask = (uint64(1) << uint(m)) - 1
	}
	expand(allMask)

	out := make([]int, len(best))
	for i, sIdx := range best {
		out[i] = posRows[order[sIdx]]
	}
	sort.Ints(out)
	return out
}

// ScreenCubeCover runs the pair-hull packing screen for a lower-bound ("lower")
// or upper-bound ("upper") subcube-cover draw with gate/cube cap `cap`.
func ScreenCubeCover(n int, table uint64, cap int, mode string) (ScreenResult, error) {
	if n < 1 || n > 6 {
		return ScreenResult{}, fmt.Errorf("vars %d out of range [1, 6]", n)
	}
	if cap < 0 {
		return ScreenResult{}, fmt.Errorf("cap %d must be >= 0", cap)
	}
	if mode != "lower" && mode != "upper" {
		return ScreenResult{}, fmt.Errorf("invalid mode %q (want lower or upper)", mode)
	}
	maxRow := 1 << uint(n)
	if n < 6 && (table>>uint(maxRow)) != 0 {
		return ScreenResult{}, fmt.Errorf("table 0x%x has bits set at or above 2^%d (%d)", table, n, maxRow)
	}

	res := ScreenResult{
		Vars:  n,
		Table: table,
		Lo:    uint32(table & 0xffffffff),
		Hi:    uint32(table >> 32),
		Cap:   cap,
		Mode:  mode,
	}

	if cap >= maxRow {
		packing := FindPacking(n, table, 0)
		if len(packing) > 0 {
			if err := VerifyPacking(n, table, packing); err != nil {
				return ScreenResult{}, fmt.Errorf("internal packing verification failed: %w", err)
			}
		}
		res.PackingSize = len(packing)
		res.Verdict = VerdictInconclusive
		res.Detail = fmt.Sprintf("maximum pair-hull packing size %d <= cap %d (inconclusive)", len(packing), cap)
		return res, nil
	}

	target := cap + 1
	packing := FindPacking(n, table, target)
	if len(packing) > 0 {
		if err := VerifyPacking(n, table, packing); err != nil {
			return ScreenResult{}, fmt.Errorf("internal packing verification failed: %w", err)
		}
	}
	if len(packing) >= target {
		res.Packing = packing[:target]
		res.PackingSize = len(res.Packing)
		if mode == "lower" {
			res.Verdict = VerdictCertifiedLower
			res.Detail = fmt.Sprintf("verified %d-point pair-hull packing (> cap %d)", len(res.Packing), cap)
		} else {
			res.Verdict = VerdictFalsifiedUpper
			res.Detail = fmt.Sprintf("falsified cap %d via verified %d-point pair-hull packing (statement_seems_false)", cap, len(res.Packing))
		}
		return res, nil
	}
	res.PackingSize = len(packing)
	res.Verdict = VerdictInconclusive
	res.Detail = fmt.Sprintf("maximum pair-hull packing size %d <= cap %d (inconclusive)", len(packing), cap)
	return res, nil
}

// EmitPackingCertificateLean emits a self-contained Lean 4 packing certificate
// matching the v4.36.0-verified CubePackingCertificate structure for n=6.
func EmitPackingCertificateLean(lo, hi uint32, cap int, points []int) (string, error) {
	if cap < 0 {
		return "", fmt.Errorf("cap %d must be >= 0", cap)
	}
	table := uint64(lo) | (uint64(hi) << 32)
	if len(points) <= cap {
		return "", fmt.Errorf("packing size %d does not exceed cap %d", len(points), cap)
	}
	if err := VerifyPacking(6, table, points); err != nil {
		return "", err
	}
	sorted := append([]int(nil), points...)
	sort.Ints(sorted)
	parts := make([]string, len(sorted))
	for i, p := range sorted {
		parts[i] = fmt.Sprintf("%d", p)
	}
	var b strings.Builder
	fmt.Fprintf(&b, `import PEqualNP.Defs

namespace CubePackingCertificate

abbrev Word (n : Nat) := Fin n → Bool
abbrev Cube (n : Nat) := Fin n → Fin 3

def matchCube {n : Nat} (cube : Cube n) (a : Word n) : Prop :=
  ∀ i, cube i = 2 ∨ cube i = (if a i then 1 else 0)

def insideHull {n : Nat} (a b z : Word n) : Prop :=
  ∀ i, a i = b i → z i = a i

instance {n : Nat} (a b z : Word n) : Decidable (insideHull a b z) :=
  inferInstanceAs (Decidable (∀ i, a i = b i → z i = a i))

theorem hull_matches {n : Nat} (cube : Cube n) (a b z : Word n)
    (ha : matchCube cube a) (hb : matchCube cube b) (hz : insideHull a b z) :
    matchCube cube z := by
  intro i
  by_cases fixed : cube i = 2
  · exact Or.inl fixed
  have one := (ha i).resolve_left fixed
  have another := (hb i).resolve_left fixed
  have same : a i = b i := by
    have eq := one.symm.trans another
    cases h : a i <;> cases e : b i <;> simp [h, e] at eq ⊢
  exact Or.inr (by rw [hz i same]; exact one)

def exactCover {n : Nat} (f : Word n → Bool) (cover : Finset (Cube n)) : Prop :=
  ∀ x, f x = true ↔ ∃ c ∈ cover, matchCube c x

theorem packing_count {n : Nat} {K : Type} [DecidableEq K]
    (f : Word n → Bool) (cover : Finset (Cube n)) (coverOK : exactCover f cover)
    (points : Finset K) (code : K → Word n)
    (hit : ∀ a ∈ points, f (code a) = true)
    (apart : ∀ a ∈ points, ∀ b ∈ points, a ≠ b →
      ∃ z : Word n, f z = false ∧ insideHull (code a) (code b) z) :
    points.card ≤ cover.card := by
  classical
  have selected (a : ↥points) : ∃ c ∈ cover, matchCube c (code a.val) :=
    (coverOK (code a.val)).mp (hit a.val a.property)
  let fn (a : ↥points) : ↥cover :=
    ⟨Classical.choose (selected a), (Classical.choose_spec (selected a)).1⟩
  have fn_match (a : ↥points) : matchCube (fn a).val (code a.val) :=
    (Classical.choose_spec (selected a)).2
  have injective : Function.Injective fn := by
    intro a b eq
    apply Subtype.ext
    by_contra different
    obtain ⟨z, hz, within⟩ := apart a.val a.property b.val b.property different
    have ma := fn_match a
    have mb := fn_match b
    rw [← eq] at mb
    have mz := hull_matches (fn a).val (code a.val) (code b.val) z ma mb within
    have atZ := (coverOK z).mpr ⟨(fn a).val, (fn a).property, mz⟩
    rw [hz] at atZ
    contradiction
  simpa using Fintype.card_le_of_injective fn injective

def bitPoint (value : Fin 64) (i : Fin 6) : Bool := value.val.testBit i.val

def rowNumber (point : Word 6) : Nat :=
  ∑ i : Fin 6, if point i then 2 ^ (i : Nat) else 0

def table (lo hi : Nat) (point : Word 6) : Bool :=
  Nat.testBit (lo + hi * 4294967296) (rowNumber point)

theorem lifted_rank_certificate (lo hi : Nat) (cover : Finset (Cube 6))
    (coverOK : exactCover (table lo hi) cover) (points : Finset (Fin 64))
    (hit : ∀ a ∈ points, table lo hi (bitPoint a) = true)
    (apart : ∀ a ∈ points, ∀ b ∈ points, a ≠ b →
      ∃ z : Fin 64, table lo hi (bitPoint z) = false ∧
        insideHull (bitPoint a) (bitPoint b) (bitPoint z)) :
    points.card ≤ cover.card := by
  apply packing_count (table lo hi) cover coverOK points bitPoint hit
  intro a ha b hb different
  obtain ⟨z, no, sep⟩ := apart a ha b hb different
  exact ⟨bitPoint z, no, sep⟩

def points : Finset (Fin 64) :=
  {%s}

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem points_pass : ∀ a ∈ points, table %d %d (bitPoint a) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem pairs_pass : ∀ a ∈ points, ∀ b ∈ points, a ≠ b →
    ∃ z : Fin 64, table %d %d (bitPoint z) = false ∧
      insideHull (bitPoint a) (bitPoint b) (bitPoint z) := by
  decide +kernel

theorem lower_bound (cover : Finset (Cube 6))
    (covers : exactCover (table %d %d) cover) : %d ≤ cover.card := by
  have proof := lifted_rank_certificate _ _ cover covers points points_pass pairs_pass
  have exactCard : points.card = %d := by decide +kernel
  rwa [exactCard] at proof

end CubePackingCertificate
`, strings.Join(parts, ", "), lo, hi, lo, hi, lo, hi, len(sorted), len(sorted))
	return b.String(), nil
}
