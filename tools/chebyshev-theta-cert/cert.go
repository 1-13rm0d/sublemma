package main

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"math/bits"
	"regexp"
	"sort"
	"strings"
)

const (
	// Maximum supported upper endpoint to bound memory and runtime.
	maxSupportedHi = 1_000_000_000
	// Decimal upper bound on Real.log 2 matching Mathlib's Real.log_two_lt_d9.
	logTwoUBNum = 6_931_471_808
	logTwoUBDen = 10_000_000_000
)

var (
	leanIdentRE   = regexp.MustCompile(`^[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*$`)
	errBoundCheck = errors.New("bound_failed")
)

// Spec describes a Chebyshev theta upper-bound range (lo, hi].
type Spec struct {
	Lo           uint64 `json:"lo"`
	Hi           uint64 `json:"hi"`
	SubW         uint64 `json:"sub_w,omitempty"`
	SubsPerBlock uint64 `json:"subs_per_block,omitempty"`
	Scale        uint64 `json:"scale,omitempty"`
	Namespace    string `json:"namespace,omitempty"`
	Theorem      string `json:"theorem,omitempty"`
}

// Block holds one kernel-verified sieve block covering <= SubsPerBlock sub-blocks of width SubW.
// When Exact is true (leading Phase 1 blocks with blkIdx == 0 || lo < 4*nSub*subW, or all blocks
// when Generate falls back to exact mode on a tight range), Es and Cs hold per-sub-block atanh
// log bounds. When Exact is false (default tangent mode), E0 and C0 hold the single atanh log
// bound at Lo, and sub-blocks use logTanNat(Lo, m, Scale, C0).
type Block struct {
	Lo     uint64
	NSub   uint64
	Exact  bool
	E0     int
	C0     uint64
	Es     []int
	Cs     []uint64
	AccIn  *big.Int
	AccOut *big.Int
}

// Tail holds the final partial sub-block of width < SubW (when non-empty).
type Tail struct {
	Lo     uint64
	Len    uint64
	PopK   uint64
	E      int
	C      uint64
	AccIn  *big.Int
	AccOut *big.Int
}

// Cert holds the fully computed and verified certificate for (Lo, Hi].
type Cert struct {
	Spec         Spec
	SmallBound   uint64
	TDBound      uint64
	SmallPrimes  []uint64
	SmallEs      []int
	SmallCs      []uint64
	AccSmall     *big.Int
	AccLo        *big.Int
	AccHi        *big.Int
	P1Blocks     []Block
	P1Tail       *Tail
	P2Blocks     []Block
	P2Tail       *Tail
	MinMarginNum *big.Int
	MinMarginAt  uint64
	TotalPrimes  int
}

// NormalizeAndValidate applies defaults and rejects invalid specs fail-closed.
func (s *Spec) NormalizeAndValidate() error {
	if s.Lo == 0 {
		return errors.New("lo must be > 0")
	}
	if s.Hi <= s.Lo {
		return errors.New("hi must be > lo")
	}
	if s.Hi > maxSupportedHi {
		return fmt.Errorf("hi (%d) exceeds max supported bound (%d)", s.Hi, maxSupportedHi)
	}
	if s.SubW == 0 {
		s.SubW = 512
	}
	if s.SubW%64 != 0 || s.SubW > 65536 {
		return fmt.Errorf("sub_w (%d) must be a positive multiple of 64 up to 65536", s.SubW)
	}
	if s.SubsPerBlock == 0 {
		s.SubsPerBlock = 128
	}
	if s.SubsPerBlock > 1024 {
		return fmt.Errorf("subs_per_block (%d) exceeds cap 1024", s.SubsPerBlock)
	}
	if s.Scale == 0 {
		s.Scale = 1_000_000
	}
	if s.Scale > 1_000_000_000 {
		return fmt.Errorf("scale (%d) exceeds cap 1_000_000_000", s.Scale)
	}
	if s.Namespace == "" {
		s.Namespace = "ChebyshevThetaCert"
	}
	if !leanIdentRE.MatchString(s.Namespace) {
		return fmt.Errorf("invalid Lean namespace %q", s.Namespace)
	}
	if s.Theorem == "" {
		s.Theorem = fmt.Sprintf("theta_lt_on_%d_%d", s.Lo, s.Hi)
	}
	if !leanIdentRE.MatchString(s.Theorem) || strings.Contains(s.Theorem, ".") {
		return fmt.Errorf("invalid Lean theorem name %q (must be a single identifier)", s.Theorem)
	}
	if s.Theorem == "Internal" {
		return fmt.Errorf("invalid Lean theorem name %q (reserved internal namespace)", s.Theorem)
	}
	if isqrt(s.Hi) >= s.Lo {
		return fmt.Errorf("lo (%d) must exceed floor(sqrt(hi)) (%d) so small primes stay strictly below phase 2", s.Lo, isqrt(s.Hi))
	}
	return nil
}

// isqrt returns floor(sqrt(n)) exactly for all uint64 n.
func isqrt(n uint64) uint64 {
	if n == 0 {
		return 0
	}
	x := uint64(math.Sqrt(float64(n)))
	for (x+1) <= n/(x+1) {
		x++
	}
	for x > n/x {
		x--
	}
	return x
}

// primesUpTo returns all primes <= n using an Eratosthenes sieve.
func primesUpTo(n uint64) []uint64 {
	if n < 2 {
		return nil
	}
	comp := make([]bool, n+1)
	comp[0] = true
	comp[1] = true
	lim := isqrt(n)
	for i := uint64(2); i <= lim; i++ {
		if !comp[i] {
			for j := i * i; j <= n; j += i {
				comp[j] = true
			}
		}
	}
	out := make([]uint64, 0, int(float64(n)/math.Max(1, math.Log(float64(n))))+16)
	for i := uint64(2); i <= n; i++ {
		if !comp[i] {
			out = append(out, i)
		}
	}
	return out
}

// ceilLogScaled computes (e, c) such that 2^e <= m < 2^(e+1) and the exact
// degree-9 atanh rational upper bound satisfies:
//
//	scale * (2 * logUBNum(a,b)/logUBDen(a,b) + e * logTwoUBNum/logTwoUBDen) <= c
//
// matching checkLogUB in core_lemmas.lean.txt.
func ceilLogScaled(m, scale uint64) (int, uint64, error) {
	if m == 0 {
		return 0, 0, errors.New("ceilLogScaled requires m > 0")
	}
	e := bits.Len64(m) - 1
	p := uint64(1) << uint(e)
	a := new(big.Int).SetUint64(m - p)
	b := new(big.Int).SetUint64(m + p)

	a2 := new(big.Int).Mul(a, a)
	a3 := new(big.Int).Mul(a2, a)
	a5 := new(big.Int).Mul(a3, a2)
	a7 := new(big.Int).Mul(a5, a2)
	a9 := new(big.Int).Mul(a7, a2)

	b2 := new(big.Int).Mul(b, b)
	b4 := new(big.Int).Mul(b2, b2)
	b6 := new(big.Int).Mul(b4, b2)
	b7 := new(big.Int).Mul(b6, b)

	d := new(big.Int).Sub(b2, a2)

	t1 := new(big.Int).Mul(big.NewInt(315), a)
	t1.Mul(t1, b6)
	t1.Mul(t1, d)

	t2 := new(big.Int).Mul(big.NewInt(105), a3)
	t2.Mul(t2, b4)
	t2.Mul(t2, d)

	t3 := new(big.Int).Mul(big.NewInt(63), a5)
	t3.Mul(t3, b2)
	t3.Mul(t3, d)

	t4 := new(big.Int).Mul(big.NewInt(45), a7)
	t4.Mul(t4, d)

	t5 := new(big.Int).Mul(big.NewInt(35), a9)

	num := new(big.Int).Add(t1, t2)
	num.Add(num, t3)
	num.Add(num, t4)
	num.Add(num, t5)

	den := new(big.Int).Mul(big.NewInt(315), b7)
	den.Mul(den, d)

	lhs1 := new(big.Int).Mul(big.NewInt(2*logTwoUBDen), num)
	lhs2 := new(big.Int).Mul(big.NewInt(int64(e)*logTwoUBNum), den)
	lhs := new(big.Int).Add(lhs1, lhs2)
	lhs.Mul(lhs, new(big.Int).SetUint64(scale))

	rhsUnit := new(big.Int).Mul(big.NewInt(logTwoUBDen), den)

	cBig := new(big.Int).Add(lhs, rhsUnit)
	cBig.Sub(cBig, big.NewInt(1))
	cBig.Quo(cBig, rhsUnit)
	if !cBig.IsUint64() {
		return 0, 0, fmt.Errorf("scaled log bound overflows uint64 for m=%d", m)
	}
	return e, cBig.Uint64(), nil
}

// logTanNat computes c0 + ceil(scale * (m - lo0) / lo0) matching Lean's
// `c0 + (S * (m - lo0) + lo0 - 1) / lo0` using arbitrary-precision arithmetic.
func logTanNat(lo0, m, scale, c0 uint64) (*big.Int, error) {
	if lo0 == 0 || m < lo0 {
		return nil, fmt.Errorf("invalid logTanNat inputs lo0=%d m=%d", lo0, m)
	}
	num := new(big.Int).Mul(new(big.Int).SetUint64(scale), new(big.Int).SetUint64(m-lo0))
	num.Add(num, new(big.Int).SetUint64(lo0-1))
	num.Quo(num, new(big.Int).SetUint64(lo0))
	num.Add(num, new(big.Int).SetUint64(c0))
	return num, nil
}

// buildPhase splits [loStart, hiEnd] into kernel blocks and an optional tail.
// When useTangent is false, every block uses exact per-sub-block atanh bounds.
// When useTangent is true and leadingExact is true (Phase 1), block 0 and any
// block with lo < 4 * nSub * subW use exact bounds to avoid tangent curvature slack.
func buildPhase(
	loStart, hiEnd uint64,
	ps []uint64,
	subW, subsPerBlock, scale uint64,
	useTangent, leadingExact, checkBound bool,
	accStart *big.Int,
) ([]Block, *Tail, *big.Int, *big.Int, uint64, error) {
	acc := new(big.Int).Set(accStart)
	var minMargin *big.Int
	var minAt uint64
	var blocks []Block

	lo := loStart
	idx := sort.Search(len(ps), func(i int) bool { return ps[i] >= lo })
	blkIdx := 0
	for lo+subW-1 <= hiEnd {
		nSub := (hiEnd - lo + 1) / subW
		if nSub > subsPerBlock {
			nSub = subsPerBlock
		}
		accIn := new(big.Int).Set(acc)
		isExact := !useTangent || (leadingExact && (blkIdx == 0 || lo < 4*nSub*subW))
		if isExact {
			es := make([]int, 0, nSub)
			cs := make([]uint64, 0, nSub)
			for s := uint64(0); s < nSub; s++ {
				a := lo + s*subW
				b := a + subW - 1
				cnt := uint64(0)
				for idx < len(ps) && ps[idx] <= b {
					cnt++
					idx++
				}
				e, c, err := ceilLogScaled(b, scale)
				if err != nil {
					return nil, nil, nil, nil, 0, err
				}
				es = append(es, e)
				cs = append(cs, c)
				term := new(big.Int).Mul(new(big.Int).SetUint64(cnt), new(big.Int).SetUint64(c))
				acc.Add(acc, term)
				if checkBound {
					limit := new(big.Int).Mul(new(big.Int).SetUint64(a), new(big.Int).SetUint64(scale))
					margin := new(big.Int).Sub(limit, acc)
					if margin.Sign() <= 0 {
						return nil, nil, nil, nil, 0, fmt.Errorf(
							"%w at a=%d: scaled_acc=%s >= a*scale=%s (try larger scale or smaller sub_w)",
							errBoundCheck, a, acc.String(), limit.String(),
						)
					}
					if minMargin == nil || margin.Cmp(minMargin) < 0 {
						minMargin = margin
						minAt = a
					}
				}
			}
			blocks = append(blocks, Block{
				Lo:     lo,
				NSub:   nSub,
				Exact:  true,
				Es:     es,
				Cs:     cs,
				AccIn:  accIn,
				AccOut: new(big.Int).Set(acc),
			})
		} else {
			e0, c0, err := ceilLogScaled(lo, scale)
			if err != nil {
				return nil, nil, nil, nil, 0, err
			}
			for s := uint64(0); s < nSub; s++ {
				a := lo + s*subW
				b := a + subW - 1
				cnt := uint64(0)
				for idx < len(ps) && ps[idx] <= b {
					cnt++
					idx++
				}
				cTan, err := logTanNat(lo, b, scale, c0)
				if err != nil {
					return nil, nil, nil, nil, 0, err
				}
				term := new(big.Int).Mul(new(big.Int).SetUint64(cnt), cTan)
				acc.Add(acc, term)
				if checkBound {
					limit := new(big.Int).Mul(new(big.Int).SetUint64(a), new(big.Int).SetUint64(scale))
					margin := new(big.Int).Sub(limit, acc)
					if margin.Sign() <= 0 {
						return nil, nil, nil, nil, 0, fmt.Errorf(
							"%w at a=%d: scaled_acc=%s >= a*scale=%s (try larger scale or smaller sub_w)",
							errBoundCheck, a, acc.String(), limit.String(),
						)
					}
					if minMargin == nil || margin.Cmp(minMargin) < 0 {
						minMargin = margin
						minAt = a
					}
				}
			}
			blocks = append(blocks, Block{
				Lo:     lo,
				NSub:   nSub,
				Exact:  false,
				E0:     e0,
				C0:     c0,
				AccIn:  accIn,
				AccOut: new(big.Int).Set(acc),
			})
		}
		lo += nSub * subW
		blkIdx++
	}

	tailLen := hiEnd - lo + 1
	var tail *Tail
	if tailLen > 0 {
		accIn := new(big.Int).Set(acc)
		cnt := uint64(0)
		for idx < len(ps) && ps[idx] <= hiEnd {
			cnt++
			idx++
		}
		e, c, err := ceilLogScaled(hiEnd, scale)
		if err != nil {
			return nil, nil, nil, nil, 0, err
		}
		term := new(big.Int).Mul(new(big.Int).SetUint64(cnt), new(big.Int).SetUint64(c))
		acc.Add(acc, term)
		if checkBound {
			limit := new(big.Int).Mul(new(big.Int).SetUint64(lo), new(big.Int).SetUint64(scale))
			margin := new(big.Int).Sub(limit, acc)
			if margin.Sign() <= 0 {
				return nil, nil, nil, nil, 0, fmt.Errorf(
					"tail %w at lo=%d: scaled_acc=%s >= lo*scale=%s",
					errBoundCheck, lo, acc.String(), limit.String(),
				)
			}
			if minMargin == nil || margin.Cmp(minMargin) < 0 {
				minMargin = margin
				minAt = lo
			}
		}
		tail = &Tail{
			Lo:     lo,
			Len:    tailLen,
			PopK:   (tailLen + 63) / 64,
			E:      e,
			C:      c,
			AccIn:  accIn,
			AccOut: new(big.Int).Set(acc),
		}
	}

	return blocks, tail, acc, minMargin, minAt, nil
}

func generateWithMode(
	spec Spec,
	ps []uint64,
	smallBound, tdBound uint64,
	smallPrimes []uint64,
	smallEs []int,
	smallCs []uint64,
	accSmall *big.Int,
	useTangent bool,
) (*Cert, error) {
	p1Blocks, p1Tail, accLo, _, _, err := buildPhase(
		smallBound+1, spec.Lo, ps, spec.SubW, spec.SubsPerBlock, spec.Scale, useTangent, true, false, accSmall,
	)
	if err != nil {
		return nil, err
	}
	loLimit := new(big.Int).Mul(new(big.Int).SetUint64(spec.Lo), new(big.Int).SetUint64(spec.Scale))
	if accLo.Cmp(loLimit) >= 0 {
		return nil, fmt.Errorf(
			"endpoint %w at lo=%d: scaled_theta(lo)=%s >= lo*scale=%s",
			errBoundCheck, spec.Lo, accLo.String(), loLimit.String(),
		)
	}

	p2Blocks, p2Tail, accHi, minMargin, minAt, err := buildPhase(
		spec.Lo+1, spec.Hi, ps, spec.SubW, spec.SubsPerBlock, spec.Scale, useTangent, false, true, accLo,
	)
	if err != nil {
		return nil, err
	}

	return &Cert{
		Spec:         spec,
		SmallBound:   smallBound,
		TDBound:      tdBound,
		SmallPrimes:  smallPrimes,
		SmallEs:      smallEs,
		SmallCs:      smallCs,
		AccSmall:     accSmall,
		AccLo:        accLo,
		AccHi:        accHi,
		P1Blocks:     p1Blocks,
		P1Tail:       p1Tail,
		P2Blocks:     p2Blocks,
		P2Tail:       p2Tail,
		MinMarginNum: minMargin,
		MinMarginAt:  minAt,
		TotalPrimes:  len(ps),
	}, nil
}

// Generate computes and verifies a Chebyshev theta upper-bound certificate for (spec.Lo, spec.Hi].
// It uses compact per-block tangent mode by default and automatically falls back to exact
// per-sub-block atanh bounds if tangent slack causes a tight interval to miss the bound.
func Generate(spec Spec) (*Cert, error) {
	if err := spec.NormalizeAndValidate(); err != nil {
		return nil, err
	}
	smallBound := isqrt(spec.Hi)
	tdBound := isqrt(smallBound) + 1
	ps := primesUpTo(spec.Hi)

	var smallPrimes []uint64
	var smallEs []int
	var smallCs []uint64
	accSmall := new(big.Int)
	for _, p := range ps {
		if p > smallBound {
			break
		}
		e, c, err := ceilLogScaled(p, spec.Scale)
		if err != nil {
			return nil, err
		}
		smallPrimes = append(smallPrimes, p)
		smallEs = append(smallEs, e)
		smallCs = append(smallCs, c)
		accSmall.Add(accSmall, new(big.Int).SetUint64(c))
	}

	cert, err := generateWithMode(spec, ps, smallBound, tdBound, smallPrimes, smallEs, smallCs, accSmall, true)
	if err != nil && errors.Is(err, errBoundCheck) {
		return generateWithMode(spec, ps, smallBound, tdBound, smallPrimes, smallEs, smallCs, accSmall, false)
	}
	return cert, err
}
