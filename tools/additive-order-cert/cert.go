// Package main implements deterministic, zero-dependency checkers and
// exact branch-and-bound enumeration for finite additive orders on subsets
// (Erdos Problem #1100: maximizing adjacent disjoint subset pairs).
package main

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"math/bits"
	"sort"
	"strconv"
	"strings"
)

const (
	// MaxWeightDim limits SubsetCount = 1<<k to keep memory/CPU bounded.
	MaxWeightDim = 20
	// MaxAmpDim limits SubsetCount = 1<<m for level-collision verification.
	MaxAmpDim = 20
	// MaxEnumDim limits exact lower-half enumeration to k <= 7 (128 subsets).
	MaxEnumDim = 7
)

type weightPair struct {
	sum  int64
	mask uint32
}

type WeightResult struct {
	K      int    `json:"k"`
	F      int    `json:"F"`
	MinGap int64  `json:"min_gap"`
	Sum    int64  `json:"sum"`
	Tied   bool   `json:"tied"`
	Err    string `json:"error,omitempty"`
}

// parseStrictInt64 parses a canonical base-10 signed int64 value (no leading zeros or '+').
func parseStrictInt64(s string) (int64, error) {
	v, err := strconv.ParseInt(s, 10, 64)
	if err != nil {
		return 0, fmt.Errorf("invalid base-10 integer %q: %w", s, err)
	}
	if strconv.FormatInt(v, 10) != s {
		return 0, fmt.Errorf("non-canonical base-10 integer %q", s)
	}
	return v, nil
}

// ParseInt64CSV parses a comma-separated list of canonical base-10 int64 values.
func ParseInt64CSV(s string) ([]int64, error) {
	s = strings.TrimSpace(s)
	if s == "" {
		return nil, errors.New("empty list")
	}
	parts := strings.Split(s, ",")
	out := make([]int64, len(parts))
	for i, p := range parts {
		p = strings.TrimSpace(p)
		if p == "" {
			return nil, fmt.Errorf("empty element at index %d", i)
		}
		v, err := parseStrictInt64(p)
		if err != nil {
			return nil, fmt.Errorf("element %d: %w", i, err)
		}
		out[i] = v
	}
	return out, nil
}

// checkedAdd64 adds a and b, returning an error on signed int64 overflow.
func checkedAdd64(a, b int64) (int64, error) {
	if (b > 0 && a > math.MaxInt64-b) || (b < 0 && a < math.MinInt64-b) {
		return 0, errors.New("int64 overflow")
	}
	return a + b, nil
}

// EvalWeights computes F(w) for positive integer weights w using incremental
// doubling + merge, verifying strict distinctness of all 2^k subset sums.
func EvalWeights(w []int64) (WeightResult, error) {
	k := len(w)
	if k < 1 || k > MaxWeightDim {
		return WeightResult{}, fmt.Errorf("dimension k=%d out of range [1, %d]", k, MaxWeightDim)
	}
	var total int64
	for i, wi := range w {
		if wi <= 0 {
			return WeightResult{}, fmt.Errorf("weight[%d]=%d must be strictly positive", i, wi)
		}
		var err error
		total, err = checkedAdd64(total, wi)
		if err != nil {
			return WeightResult{}, fmt.Errorf("sum of weights overflows int64: %w", err)
		}
	}

	buf1 := make([]weightPair, 1, 1<<k)
	buf2 := make([]weightPair, 0, 1<<k)
	buf1[0] = weightPair{sum: 0, mask: 0}

	for i, wi := range w {
		bit := uint32(1) << uint(i)
		n := len(buf1)
		buf2 = buf2[:0]
		a, b := 0, 0
		for a < n && b < n {
			sa := buf1[a].sum
			sb := buf1[b].sum + wi
			if sa < sb {
				buf2 = append(buf2, buf1[a])
				a++
			} else if sb < sa {
				buf2 = append(buf2, weightPair{sum: sb, mask: buf1[b].mask | bit})
				b++
			} else {
				return WeightResult{K: k, Tied: true}, fmt.Errorf("tied subset sums at value %d (masks %d and %d)", sa, buf1[a].mask, buf1[b].mask|bit)
			}
		}
		for a < n {
			buf2 = append(buf2, buf1[a])
			a++
		}
		for b < n {
			buf2 = append(buf2, weightPair{sum: buf1[b].sum + wi, mask: buf1[b].mask | bit})
			b++
		}
		buf1, buf2 = buf2, buf1
	}

	minGap := int64(math.MaxInt64)
	f := 0
	for i := 0; i < len(buf1)-1; i++ {
		gap := buf1[i+1].sum - buf1[i].sum
		if gap <= 0 {
			return WeightResult{K: k, Tied: true}, fmt.Errorf("non-increasing subset sums at index %d", i)
		}
		if gap < minGap {
			minGap = gap
		}
		if (buf1[i].mask & buf1[i+1].mask) == 0 {
			f++
		}
	}
	return WeightResult{
		K:      k,
		F:      f,
		MinGap: minGap,
		Sum:    total,
	}, nil
}

type ampTriple struct {
	sa   int64
	se   int64
	mask uint32
}

type AmpResult struct {
	M    int     `json:"m"`
	L    int     `json:"L"`
	CIn  int     `json:"C_in"`
	CBt  int     `json:"C_bt"`
	C    int     `json:"C"`
	Base float64 `json:"base"`
}

// EvalAmplification computes (L, C_in, C_bt, C) for integer vectors a > 0 and eps,
// verifying pairwise distinctness of eps(T) within every level F_s = {T : a(T) = s}.
func EvalAmplification(a, eps []int64) (AmpResult, error) {
	m := len(a)
	if m < 1 || m > MaxAmpDim {
		return AmpResult{}, fmt.Errorf("dimension m=%d out of range [1, %d]", m, MaxAmpDim)
	}
	if len(eps) != m {
		return AmpResult{}, fmt.Errorf("length mismatch: len(a)=%d != len(eps)=%d", m, len(eps))
	}
	var sumA, sumPosE, sumNegE int64
	for i := 0; i < m; i++ {
		if a[i] <= 0 {
			return AmpResult{}, fmt.Errorf("a[%d]=%d must be strictly positive", i, a[i])
		}
		var err error
		sumA, err = checkedAdd64(sumA, a[i])
		if err != nil {
			return AmpResult{}, fmt.Errorf("sum(a) overflows int64: %w", err)
		}
		if eps[i] >= 0 {
			sumPosE, err = checkedAdd64(sumPosE, eps[i])
			if err != nil {
				return AmpResult{}, fmt.Errorf("sum of positive eps overflows int64: %w", err)
			}
		} else {
			sumNegE, err = checkedAdd64(sumNegE, eps[i])
			if err != nil {
				return AmpResult{}, fmt.Errorf("sum of negative eps overflows int64: %w", err)
			}
		}
	}
	_ = sumA
	_ = sumPosE
	_ = sumNegE

	n := 1 << m
	triples := make([]ampTriple, 1, n)
	triples[0] = ampTriple{sa: 0, se: 0, mask: 0}
	for i := 0; i < m; i++ {
		ai, ei := a[i], eps[i]
		bit := uint32(1) << uint(i)
		curLen := len(triples)
		for j := 0; j < curLen; j++ {
			t := triples[j]
			triples = append(triples, ampTriple{
				sa:   t.sa + ai,
				se:   t.se + ei,
				mask: t.mask | bit,
			})
		}
	}
	sort.Slice(triples, func(i, j int) bool {
		if triples[i].sa != triples[j].sa {
			return triples[i].sa < triples[j].sa
		}
		return triples[i].se < triples[j].se
	})

	L, cIn, cBt := 0, 0, 0
	hasPrev := false
	var prevMax uint32

	idx := 0
	for idx < n {
		sa := triples[idx].sa
		start := idx
		idx++
		for idx < n && triples[idx].sa == sa {
			if triples[idx].se == triples[idx-1].se {
				return AmpResult{}, fmt.Errorf("tied eps=%d on level s=%d (masks %d and %d)", triples[idx].se, sa, triples[idx-1].mask, triples[idx].mask)
			}
			idx++
		}
		tmin := triples[start].mask
		tmax := triples[idx-1].mask
		if (tmin & tmax) == 0 {
			L++
		}
		for r := start; r < idx-1; r++ {
			if (triples[r].mask & triples[r+1].mask) == 0 {
				cIn++
			}
		}
		if hasPrev && (prevMax&tmin) == 0 {
			cBt++
		}
		prevMax = tmax
		hasPrev = true
	}

	return AmpResult{
		M:    m,
		L:    L,
		CIn:  cIn,
		CBt:  cBt,
		C:    cIn + cBt,
		Base: math.Pow(float64(L), 1.0/float64(m)),
	}, nil
}

// MDResult holds the verified output of EvalMD.
type MDResult struct {
	H      int     `json:"h"`
	D      int64   `json:"d"`
	Levels int     `json:"levels"`
	MD     int     `json:"M_d"`
	Base   float64 `json:"base"`
}

type levelExt struct {
	s          int64
	minM, maxM uint32
}

// buildLevelExts validates positive int64 weights a and int64 perturbations eps
// (with strict overflow checks) and returns sorted achieved levels requiring
// unique eps-minimum L_s and unique eps-maximum R_s per level (interior ties allowed).
func buildLevelExts(a, eps []int64) ([]levelExt, error) {
	h := len(a)
	if h < 1 || h > MaxAmpDim {
		return nil, fmt.Errorf("dimension h=%d out of range [1, %d]", h, MaxAmpDim)
	}
	if len(eps) != h {
		return nil, fmt.Errorf("length mismatch: len(a)=%d != len(eps)=%d", h, len(eps))
	}
	var sumA, sumPosE, sumNegE int64
	for i := 0; i < h; i++ {
		if a[i] <= 0 {
			return nil, fmt.Errorf("a[%d]=%d must be strictly positive", i, a[i])
		}
		var err error
		sumA, err = checkedAdd64(sumA, a[i])
		if err != nil {
			return nil, fmt.Errorf("sum(a) overflows int64: %w", err)
		}
		if eps[i] >= 0 {
			sumPosE, err = checkedAdd64(sumPosE, eps[i])
			if err != nil {
				return nil, fmt.Errorf("sum of positive eps overflows int64: %w", err)
			}
		} else {
			sumNegE, err = checkedAdd64(sumNegE, eps[i])
			if err != nil {
				return nil, fmt.Errorf("sum of negative eps overflows int64: %w", err)
			}
		}
	}
	_ = sumA
	_ = sumPosE
	_ = sumNegE

	n := 1 << h
	triples := make([]ampTriple, 1, n)
	triples[0] = ampTriple{sa: 0, se: 0, mask: 0}
	for i := 0; i < h; i++ {
		ai, ei := a[i], eps[i]
		bit := uint32(1) << uint(i)
		curLen := len(triples)
		for j := 0; j < curLen; j++ {
			t := triples[j]
			triples = append(triples, ampTriple{
				sa:   t.sa + ai,
				se:   t.se + ei,
				mask: t.mask | bit,
			})
		}
	}
	sort.Slice(triples, func(i, j int) bool {
		if triples[i].sa != triples[j].sa {
			return triples[i].sa < triples[j].sa
		}
		return triples[i].se < triples[j].se
	})

	levels := make([]levelExt, 0, n)
	idx := 0
	for idx < n {
		sa := triples[idx].sa
		start := idx
		idx++
		for idx < n && triples[idx].sa == sa {
			idx++
		}
		if idx-start > 1 {
			if triples[start].se == triples[start+1].se {
				return nil, fmt.Errorf("non-unique minimum eps=%d on level s=%d", triples[start].se, sa)
			}
			if triples[idx-1].se == triples[idx-2].se {
				return nil, fmt.Errorf("non-unique maximum eps=%d on level s=%d", triples[idx-1].se, sa)
			}
		}
		levels = append(levels, levelExt{
			s:    sa,
			minM: triples[start].mask,
			maxM: triples[idx-1].mask,
		})
	}
	return levels, nil
}

// countShiftDisjoint counts achieved levels s such that s+d is achieved and R_s & L_{s+d} == 0.
// Works for both positive and negative int64 shifts d.
func countShiftDisjoint(levels []levelExt, d int64) int {
	md := 0
	ln := len(levels)
	q := 0
	for p := 0; p < ln; p++ {
		target, err := checkedAdd64(levels[p].s, d)
		if err != nil {
			continue
		}
		for q < ln && levels[q].s < target {
			q++
		}
		if q < ln && levels[q].s == target && (levels[p].maxM&levels[q].minM) == 0 {
			md++
		}
	}
	return md
}

// EvalMD computes the nested-collision count M_d(a, eps) for positive int64
// weights a, integer perturbations eps, and positive shift d:
// M_d = #{s achieved : s+d achieved and R_s & L_{s+d} == 0},
// requiring every achieved level F_s = {T : a(T) = s} to have a unique
// eps-minimum L_s and a unique eps-maximum R_s (interior ties are allowed).
func EvalMD(a, eps []int64, d int64) (MDResult, error) {
	if d <= 0 {
		return MDResult{}, fmt.Errorf("shift d=%d must be strictly positive", d)
	}
	levels, err := buildLevelExts(a, eps)
	if err != nil {
		return MDResult{}, err
	}
	md := countShiftDisjoint(levels, d)
	h := len(a)
	return MDResult{
		H:      h,
		D:      d,
		Levels: len(levels),
		MD:     md,
		Base:   math.Pow(float64(md), 1.0/float64(h)),
	}, nil
}

// PairShiftResult holds the verified output of EvalPairShift.
type PairShiftResult struct {
	H              int     `json:"h"`
	C              int64   `json:"c"`
	Levels         int     `json:"levels"`
	MNegC          int     `json:"M_neg_c"`
	MPosC1         int     `json:"M_c_plus_1"`
	PairShiftTotal int     `json:"total"`
	Base           float64 `json:"base"`
}

// EvalPairShift computes M_{-c}(a, eps) + M_{c+1}(a, eps) in exact int64 arithmetic.
func EvalPairShift(a, eps []int64, c int64) (PairShiftResult, error) {
	if c <= 0 {
		return PairShiftResult{}, fmt.Errorf("shift c=%d must be strictly positive", c)
	}
	c1, err := checkedAdd64(c, 1)
	if err != nil {
		return PairShiftResult{}, fmt.Errorf("c+1 overflows int64: %w", err)
	}
	levels, err := buildLevelExts(a, eps)
	if err != nil {
		return PairShiftResult{}, err
	}
	mNeg := countShiftDisjoint(levels, -c)
	mPos := countShiftDisjoint(levels, c1)
	total := mNeg + mPos
	h := len(a)
	return PairShiftResult{
		H:              h,
		C:              c,
		Levels:         len(levels),
		MNegC:          mNeg,
		MPosC1:         mPos,
		PairShiftTotal: total,
		Base:           math.Pow(float64(total), 1.0/float64(h)),
	}, nil
}

// CyclicCountResult holds the verified output of EvalCyclicCount.
type CyclicCountResult struct {
	H        int     `json:"h"`
	M        int64   `json:"m"`
	R        int64   `json:"r"`
	Levels   int     `json:"levels"`
	Complete bool    `json:"complete"`
	C        int     `json:"C_m_r"`
	Base     float64 `json:"base"`
}

// EvalCyclicCount computes the asymmetric cyclic modular-collision count
// C_{m,r}(a, eps) = #{0 <= u < m : R_u & L_{(u+r) mod m} == 0}
// requiring all achieved level sums to lie in [0, m-1] with unique level extrema.
func EvalCyclicCount(a, eps []int64, m, r int64) (CyclicCountResult, error) {
	if m <= 0 {
		return CyclicCountResult{}, fmt.Errorf("modulus m=%d must be strictly positive", m)
	}
	if r < 0 || r >= m {
		return CyclicCountResult{}, fmt.Errorf("shift r=%d out of range [0, %d)", r, m)
	}
	levels, err := buildLevelExts(a, eps)
	if err != nil {
		return CyclicCountResult{}, err
	}
	byResidue := make(map[int64]levelExt, len(levels))
	for _, lv := range levels {
		if lv.s < 0 || lv.s >= m {
			return CyclicCountResult{}, fmt.Errorf("achieved level s=%d out of residue range [0, %d)", lv.s, m)
		}
		byResidue[lv.s] = lv
	}
	count := 0
	for _, lv := range levels {
		u := lv.s
		var target int64
		if u >= m-r {
			target = u - (m - r)
		} else {
			target = u + r
		}
		if rhs, ok := byResidue[target]; ok && (lv.maxM&rhs.minM) == 0 {
			count++
		}
	}
	h := len(a)
	return CyclicCountResult{
		H:        h,
		M:        m,
		R:        r,
		Levels:   len(levels),
		Complete: int64(len(levels)) == m,
		C:        count,
		Base:     math.Pow(float64(count), 1.0/float64(h)),
	}, nil
}

// Fib returns the n-th Fibonacci number (f_0 = 0, f_1 = 1) using big.Int.
func Fib(n int) *big.Int {
	a := big.NewInt(0)
	b := big.NewInt(1)
	for i := 0; i < n; i++ {
		a.Add(a, b)
		a, b = b, a
	}
	return a
}

// BuildBinaryAmplifier returns (a, eps) for the Binary Collision Amplifier at parameter n >= 1:
// q_n = (2^n - (-1)^n) / 3, a = (1, 2, ..., 2^(n-1), 2q_n, q_n), eps = (0, ..., 0, 1, -2).
func BuildBinaryAmplifier(n int) ([]int64, []int64, int64, error) {
	if n < 1 || n > MaxAmpDim-2 {
		return nil, nil, 0, fmt.Errorf("n=%d out of range [1, %d]", n, MaxAmpDim-2)
	}
	sign := int64(1)
	if n%2 == 1 {
		sign = -1
	}
	num := (int64(1) << uint(n)) - sign
	q := num / 3
	if q <= 0 || 3*q != num {
		return nil, nil, 0, fmt.Errorf("internal error computing q_%d", n)
	}
	a := make([]int64, n+2)
	eps := make([]int64, n+2)
	for i := 0; i < n; i++ {
		a[i] = int64(1) << uint(i)
	}
	a[n] = 2 * q
	a[n+1] = q
	eps[n] = 1
	eps[n+1] = -2
	return a, eps, q, nil
}

// b128 is a 128-bit bitset supporting exact lower-half DFS for k <= 7 (2^7 = 128 subsets).
type b128 struct {
	lo, hi uint64
}

func b128Bit(i int) b128 {
	if i < 64 {
		return b128{lo: 1 << uint(i)}
	}
	return b128{hi: 1 << uint(i-64)}
}

func b128All(n int) b128 {
	if n <= 64 {
		if n == 64 {
			return b128{lo: math.MaxUint64}
		}
		return b128{lo: (uint64(1) << uint(n)) - 1}
	}
	if n == 128 {
		return b128{lo: math.MaxUint64, hi: math.MaxUint64}
	}
	return b128{lo: math.MaxUint64, hi: (uint64(1) << uint(n-64)) - 1}
}

func (a b128) isZero() bool    { return (a.lo | a.hi) == 0 }
func (a b128) and(b b128) b128 { return b128{a.lo & b.lo, a.hi & b.hi} }
func (a b128) or(b b128) b128  { return b128{a.lo | b.lo, a.hi | b.hi} }
func (a b128) xor(b b128) b128 { return b128{a.lo ^ b.lo, a.hi ^ b.hi} }
func (a b128) not() b128       { return b128{^a.lo, ^a.hi} }
func (a b128) count() int      { return bits.OnesCount64(a.lo) + bits.OnesCount64(a.hi) }
func (a b128) trailingZeros() int {
	if a.lo != 0 {
		return bits.TrailingZeros64(a.lo)
	}
	return 64 + bits.TrailingZeros64(a.hi)
}
func (a b128) shl(s int) b128 {
	if s == 0 {
		return a
	}
	if s < 64 {
		return b128{a.lo << uint(s), (a.hi << uint(s)) | (a.lo >> uint(64-s))}
	}
	if s == 64 {
		return b128{0, a.lo}
	}
	return b128{0, a.lo << uint(s-64)}
}
func (a b128) shr(s int) b128 {
	if s == 0 {
		return a
	}
	if s < 64 {
		return b128{(a.lo >> uint(s)) | (a.hi << uint(64-s)), a.hi >> uint(s)}
	}
	if s == 64 {
		return b128{a.hi, 0}
	}
	return b128{a.hi >> uint(s-64), 0}
}

type EnumResult struct {
	K        int    `json:"k"`
	Target   int    `json:"target"`
	UseIS    bool   `json:"use_is"`
	Nodes    uint64 `json:"nodes"`
	PrunedIS uint64 `json:"pruned_is"`
	Found    uint64 `json:"found"`
	MaxF     int    `json:"max_F"`
}

func isAdditive(lst []int, k int) bool {
	n := 1 << k
	if len(lst) != n || lst[0] != 0 {
		return false
	}
	rank := make([]int, n)
	seen := make([]bool, n)
	for idx, s := range lst {
		if s < 0 || s >= n || seen[s] {
			return false
		}
		seen[s] = true
		rank[s] = idx
	}
	for i := 0; i < k-1; i++ {
		if rank[1<<i] >= rank[1<<(i+1)] {
			return false
		}
	}
	for i := 0; i < k; i++ {
		bit := 1 << i
		prev := -1
		for _, s := range lst {
			if (s & bit) == 0 {
				r := rank[s|bit]
				if prev >= r {
					return false
				}
				prev = r
			}
		}
	}
	return true
}

// EnumerateAdditive runs exact lower-half DFS with branch-and-bound and optional
// even-k Independent-Set pruning, verifying axioms (a)-(c) on every complete leaf.
func EnumerateAdditive(k, target int, useIS bool) (EnumResult, error) {
	if k < 2 || k > MaxEnumDim {
		return EnumResult{}, fmt.Errorf("k=%d out of range [2, %d]", k, MaxEnumDim)
	}
	if target < 0 {
		return EnumResult{}, fmt.Errorf("target=%d must be non-negative", target)
	}
	n := 1 << k
	half := n / 2
	full := n - 1
	all := b128All(n)
	free := make([]b128, k)
	has := make([]b128, k)
	for i := 0; i < k; i++ {
		var f b128
		for s := 0; s < n; s++ {
			if (s>>uint(i))&1 == 0 {
				f = f.or(b128Bit(s))
			}
		}
		free[i] = f
		has[i] = all.xor(f)
	}
	maxSmall := (k - 1) / 2
	isSmall := make([]bool, n)
	var smallMask b128
	for s := 0; s < n; s++ {
		if bits.OnesCount(uint(s)) <= maxSmall {
			isSmall[s] = true
			smallMask = smallMask.or(b128Bit(s))
		}
	}

	seq := make([]int, 1, half)
	seq[0] = 0
	pos := make([]int, n)
	for i := range pos {
		pos[i] = -1
	}
	pos[0] = 0
	pre := make([]b128, 2, half+1)
	pre[0] = b128{}
	pre[1] = b128Bit(0)
	lst := make([]int, n)

	var res EnumResult
	res.K = k
	res.Target = target
	res.UseIS = useIS

	var rec func(placed, placedComp b128, cur int)
	rec = func(placed, placedComp b128, cur int) {
		res.Nodes++
		m := len(seq)
		if m == half {
			for i, s := range seq {
				lst[i] = s
				lst[n-1-i] = full ^ s
			}
			if isAdditive(lst, k) {
				f := 0
				for i := 0; i < n-1; i++ {
					if (lst[i] & lst[i+1]) == 0 {
						f++
					}
				}
				if f >= target {
					res.Found++
					if f > res.MaxF {
						res.MaxF = f
					}
				}
			}
			return
		}
		rem := half - m
		if 1+cur+rem < target {
			return
		}
		last := seq[m-1]
		if useIS {
			taken := placed.or(placedComp)
			remSmall := smallMask.and(taken.not()).count()
			capEdges := 2 * remSmall
			if isSmall[last] {
				capEdges++
			}
			if capEdges > rem {
				capEdges = rem
			}
			if 1+cur+capEdges < target {
				res.PrunedIS++
				return
			}
		}

		fr := all.xor(placed)
		for i := 0; i < k; i++ {
			fr = fr.and(placed.and(free[i]).shl(1 << i).or(free[i]))
		}
		fr = fr.and(placedComp.not())

		for !fr.isZero() {
			c := fr.trailingZeros()
			low := b128Bit(c)
			fr = fr.xor(low)
			if (c&(c-1)) == 0 && c > 1 && pos[c>>1] < 0 {
				continue
			}
			ok := true
			for i := 0; i < k; i++ {
				if (c>>uint(i))&1 != 0 {
					before := pre[pos[c^(1<<i)]]
					if !before.and(free[i]).shl(1 << i).and(placed.not()).isZero() {
						ok = false
						break
					}
					if !placed.and(has[i]).shr(1 << i).and(before.not()).isZero() {
						ok = false
						break
					}
				}
			}
			if !ok {
				continue
			}
			cur2 := cur
			if (last & c) == 0 {
				cur2++
			}
			if 1+cur2+(rem-1) < target {
				continue
			}
			comp := b128Bit(full ^ c)
			pos[c] = m
			seq = append(seq, c)
			pre = append(pre, placed.or(low))
			rec(placed.or(low), placedComp.or(comp), cur2)
			pre = pre[:len(pre)-1]
			seq = seq[:len(seq)-1]
			pos[c] = -1
		}
	}

	rec(b128Bit(0), b128Bit(full), 0)
	return res, nil
}
