package main

import (
	"errors"
	"fmt"
	"math/big"
	"sort"
	"strings"
	"time"
)

// FactorPairOutcome distinguishes bounded palette hits, bounded slice exhaustion,
// resource-limit stops, and full declared-domain exhaustion for A282161 witness search.
type FactorPairOutcome string

const (
	OutcomePaletteHit            FactorPairOutcome = "palette_hit"
	OutcomeBoundedSliceExhausted FactorPairOutcome = "bounded_slice_exhausted"
	OutcomeResourceLimit         FactorPairOutcome = "resource_limit"
	OutcomeFullDomainExhausted   FactorPairOutcome = "full_domain_exhausted"
)

// SquareWitness represents one verified A282161 quadruple (x, y, z, w) with
// x = r^2, w > 0, x^2 + y^2 + z^2 + w^2 = n, and (12x)^2 + (5y - 10z)^2 = q^2.
// For x > 0, (U, V) records the ordered positive factor pair of 144*x^2 with
// 10 | (V - U), D = (V - U)/10 = |y - 2z|, and Q = (U + V)/2.
type SquareWitness struct {
	X uint64 `json:"x"`
	Y uint64 `json:"y"`
	Z uint64 `json:"z"`
	W uint64 `json:"w"`
	R uint64 `json:"r"`
	D uint64 `json:"d"`
	Q uint64 `json:"q"`
	U uint64 `json:"u,omitempty"`
	V uint64 `json:"v,omitempty"`
}

// FactorPairCoverage binds optional slice/palette bounds to a FactorPairReceipt.
type FactorPairCoverage struct {
	MaxX        uint64 `json:"max_x"`
	FullDomain  bool   `json:"full_domain"`
	TargetCount int    `json:"target_count,omitempty"`
	MaxSteps    int64  `json:"max_steps,omitempty"`
	StepsUsed   int64  `json:"steps_used"`
}

// FactorPairReceipt binds n, canonical ordered witnesses, coverage bounds, outcome,
// and generation timing (kept separate from Lean kernel verification time).
type FactorPairReceipt struct {
	N                uint64             `json:"n"`
	Outcome          FactorPairOutcome  `json:"outcome"`
	Coverage         FactorPairCoverage `json:"coverage"`
	Witnesses        []SquareWitness    `json:"witnesses"`
	GenerationTimeNS int64              `json:"generation_time_ns"`
}

// FactorPairSearchOptions configures bounded factor-pair search.
type FactorPairSearchOptions struct {
	// MaxX optionally restricts x <= MaxX (if 0 or >= isqrt(n-1), searches full domain).
	MaxX uint64
	// TargetCount stops early with OutcomePaletteHit once this many witnesses are found (0 = find all).
	TargetCount int
	// MaxSteps caps inner norm-search iterations (0 = default cap).
	MaxSteps int64
}

const defaultFactorPairMaxSteps int64 = 50_000_000

func exactSqrtUint64(n uint64) (uint64, bool) {
	r := isqrtUint64(n)
	return r, r*r == n
}

func absDiffUint64(a, b uint64) uint64 {
	if a >= b {
		return a - b
	}
	return b - a
}

func isPossibleSquareMod16(n uint64) bool {
	// Squares mod 16 are {0, 1, 4, 9} -> bitmask 0x0213.
	return (uint64(0x0213)>>(n&15))&1 != 0
}

type primePow64 struct {
	p uint64
	e int
}

// factor144X2 returns the prime factorization of 144 * x^2 = 2^4 * 3^2 * r^4 where x = r^2 > 0.
func factor144X2(r uint64) []primePow64 {
	out := make([]primePow64, 2, 8)
	out[0] = primePow64{p: 2, e: 4}
	out[1] = primePow64{p: 3, e: 2}
	rem := r
	for rem%2 == 0 {
		out[0].e += 4
		rem /= 2
	}
	for rem%3 == 0 {
		out[1].e += 4
		rem /= 3
	}
	for d := uint64(5); d*d <= rem; d += 2 {
		if rem%d == 0 {
			cnt := 0
			for rem%d == 0 {
				cnt += 4
				rem /= d
			}
			out = append(out, primePow64{p: d, e: cnt})
		}
	}
	if rem > 1 {
		out = append(out, primePow64{p: rem, e: 4})
	}
	return out
}

// enumFactorPairs144X2 calls fn(u, v) for every ordered positive divisor pair u <= v
// with u * v = 144 * x^2 and 10 | (v - u), where x = r^2 > 0.
func enumFactorPairs144X2(r uint64, fn func(u, v uint64) bool) {
	x := r * r
	// Fast uint64 path when 144 * x^2 fits in uint64 (x <= 357913941, i.e. r <= 18918).
	if x <= 357913941 {
		m := 144 * x * x
		sqrtM := 12 * x
		factors := factor144X2(r)
		var dfs64 func(idx int, cur uint64) bool
		dfs64 = func(idx int, cur uint64) bool {
			if idx == len(factors) {
				v := m / cur
				if (v-cur)%10 == 0 {
					return fn(cur, v)
				}
				return true
			}
			pf := factors[idx]
			val := cur
			for e := 0; e <= pf.e; e++ {
				if val > sqrtM {
					break
				}
				if !dfs64(idx+1, val) {
					return false
				}
				if e < pf.e {
					if val > sqrtM/pf.p {
						break
					}
					val *= pf.p
				}
			}
			return true
		}
		dfs64(0, 1)
		return
	}

	// Exact big.Int fallback for very large r.
	bigX := new(big.Int).SetUint64(x)
	bigM := new(big.Int).Mul(bigX, bigX)
	bigM.Mul(bigM, big.NewInt(144))
	bigSqrtM := new(big.Int).Mul(big.NewInt(12), bigX)

	factors := factor144X2(r)
	cur := big.NewInt(1)
	vBig := new(big.Int)
	diffBig := new(big.Int)
	remBig := new(big.Int)
	ten := big.NewInt(10)

	var dfs func(idx int) bool
	dfs = func(idx int) bool {
		if idx == len(factors) {
			if cur.Cmp(bigSqrtM) > 0 {
				return true
			}
			vBig.Quo(bigM, cur)
			diffBig.Sub(vBig, cur)
			remBig.Rem(diffBig, ten)
			if remBig.Sign() == 0 && cur.IsUint64() && vBig.IsUint64() {
				return fn(cur.Uint64(), vBig.Uint64())
			}
			return true
		}
		saved := new(big.Int).Set(cur)
		pf := factors[idx]
		pBig := new(big.Int).SetUint64(pf.p)
		for e := 0; e <= pf.e; e++ {
			if cur.Cmp(bigSqrtM) > 0 {
				break
			}
			if !dfs(idx + 1) {
				cur.Set(saved)
				return false
			}
			if e < pf.e {
				cur.Mul(cur, pBig)
			}
		}
		cur.Set(saved)
		return true
	}
	dfs(0)
}

func compareSquareWitness(a, b SquareWitness) int {
	if a.X != b.X {
		if a.X < b.X {
			return -1
		}
		return 1
	}
	if a.Y != b.Y {
		if a.Y < b.Y {
			return -1
		}
		return 1
	}
	if a.Z != b.Z {
		if a.Z < b.Z {
			return -1
		}
		return 1
	}
	if a.W != b.W {
		if a.W < b.W {
			return -1
		}
		return 1
	}
	return 0
}

// inertPrimesNeg5 lists small primes where -5 is a quadratic nonresidue (p ≡ 11, 13, 17, 19 mod 20).
// If p divides U^2 + 5*w^2, then p divides both U and w, so any positive represented norm M must
// have even p-adic valuation at every prime in this list.
var inertPrimesNeg5 = [...]uint64{11, 13, 17, 19, 31, 37, 53, 59}

func hasOddInertNormValuationUint64(m uint64) bool {
	if m == 0 {
		return false
	}
	for _, p := range inertPrimesNeg5 {
		if m%p == 0 {
			odd := false
			for m%p == 0 {
				m /= p
				odd = !odd
			}
			if odd {
				return true
			}
		}
	}
	return false
}

func hasOddInertNormValuationBig(m, scratch, rem, pBig *big.Int) bool {
	if m == nil || m.Sign() <= 0 {
		return false
	}
	scratch.Set(m)
	for _, p := range inertPrimesNeg5 {
		pBig.SetUint64(p)
		odd := false
		for {
			rem.Rem(scratch, pBig)
			if rem.Sign() != 0 {
				break
			}
			scratch.Quo(scratch, pBig)
			odd = !odd
		}
		if odd {
			return true
		}
	}
	return false
}

// canRejectNormPairUint64 returns true when M = 5*remX - d^2 cannot be represented as U^2 + 5*w^2
// (and when d == 0, 5 | U forces remX = 5*(U/5)^2 + w^2 ≡ w^2 (mod 5) ∈ {0, 1, 4}).
func canRejectNormPairUint64(mVal, d, remX uint64) bool {
	if d == 0 {
		mod5 := remX % 5
		if mod5 == 2 || mod5 == 3 {
			return true
		}
	}
	return hasOddInertNormValuationUint64(mVal)
}

func canRejectNormPairBig(bigM *big.Int, d, remX uint64, scratch, rem, pBig *big.Int) bool {
	if d == 0 {
		mod5 := remX % 5
		if mod5 == 2 || mod5 == 3 {
			return true
		}
	}
	return hasOddInertNormValuationBig(bigM, scratch, rem, pBig)
}

// ReflectSquareWitness implements the strictly sufficient reflection shortcut:
// if y - 2z = 5e > 0, replacing (y, z) with (y - 2e, z + 4e) produces a distinct
// second valid witness with identical n, x, w, and auxiliary root q.
func ReflectSquareWitness(w SquareWitness) (SquareWitness, bool) {
	if w.W == 0 || w.Z > w.Y/2 || w.Y == 2*w.Z {
		return SquareWitness{}, false
	}
	diff := w.Y - 2*w.Z
	if diff%5 != 0 {
		return SquareWitness{}, false
	}
	e := diff / 5
	if e == 0 || w.Y < 2*e {
		return SquareWitness{}, false
	}
	ref := SquareWitness{
		X: w.X,
		Y: w.Y - 2*e,
		Z: w.Z + 4*e,
		W: w.W,
		R: w.R,
		D: w.D,
		Q: w.Q,
		U: w.U,
		V: w.V,
	}
	return ref, true
}

// VerifySquareWitnessExact independently verifies one witness tuple (x, y, z, w) for n
// using exact big.Int arithmetic (overflow-free).
func VerifySquareWitnessExact(n uint64, w SquareWitness) error {
	if n == 0 {
		return errors.New("n must be > 0")
	}
	if w.W == 0 {
		return errors.New("w must be > 0")
	}

	bN := new(big.Int).SetUint64(n)
	bX := new(big.Int).SetUint64(w.X)
	bY := new(big.Int).SetUint64(w.Y)
	bZ := new(big.Int).SetUint64(w.Z)
	bW := new(big.Int).SetUint64(w.W)
	bR := new(big.Int).SetUint64(w.R)
	bD := new(big.Int).SetUint64(w.D)
	bQ := new(big.Int).SetUint64(w.Q)

	// 1. x = r^2
	rSq := new(big.Int).Mul(bR, bR)
	if rSq.Cmp(bX) != 0 {
		return fmt.Errorf("x=%d is not r^2 for r=%d", w.X, w.R)
	}

	// 2. x^2 + y^2 + z^2 + w^2 = n
	sum := new(big.Int).Mul(bX, bX)
	sum.Add(sum, new(big.Int).Mul(bY, bY))
	sum.Add(sum, new(big.Int).Mul(bZ, bZ))
	sum.Add(sum, new(big.Int).Mul(bW, bW))
	if sum.Cmp(bN) != 0 {
		return fmt.Errorf("sum of squares %s != n=%d for tuple (%d,%d,%d,%d)", sum.String(), n, w.X, w.Y, w.Z, w.W)
	}

	// 3. d = |y - 2z|
	twoZ := new(big.Int).Lsh(bZ, 1)
	diff := new(big.Int).Sub(bY, twoZ)
	absDiff := new(big.Int).Abs(diff)
	if absDiff.Cmp(bD) != 0 {
		return fmt.Errorf("d=%d != |y-2z|=%s for tuple (%d,%d,%d,%d)", w.D, absDiff.String(), w.X, w.Y, w.Z, w.W)
	}

	// 4. (12x)^2 + (5y - 10z)^2 = q^2
	twelveX := new(big.Int).Mul(big.NewInt(12), bX)
	fiveDiff := new(big.Int).Mul(big.NewInt(5), diff)
	aux := new(big.Int).Mul(twelveX, twelveX)
	aux.Add(aux, new(big.Int).Mul(fiveDiff, fiveDiff))
	qSq := new(big.Int).Mul(bQ, bQ)
	if aux.Cmp(qSq) != 0 {
		return fmt.Errorf("auxiliary sum %s != q^2=%s for q=%d", aux.String(), qSq.String(), w.Q)
	}

	// 5. Factor-pair binding for x > 0 (and zero check for x == 0).
	if w.X == 0 {
		if w.U != 0 || w.V != 0 {
			return fmt.Errorf("x=0 witness must have u=0, v=0 (got u=%d, v=%d)", w.U, w.V)
		}
		return nil
	}
	if w.U == 0 || w.V < w.U {
		return fmt.Errorf("invalid factor pair (u=%d, v=%d) for x=%d", w.U, w.V, w.X)
	}
	bU := new(big.Int).SetUint64(w.U)
	bV := new(big.Int).SetUint64(w.V)
	uv := new(big.Int).Mul(bU, bV)
	rhs := new(big.Int).Mul(twelveX, twelveX)
	if uv.Cmp(rhs) != 0 {
		return fmt.Errorf("u*v=%s != 144*x^2=%s", uv.String(), rhs.String())
	}
	vMinusU := new(big.Int).Sub(bV, bU)
	tenD := new(big.Int).Mul(big.NewInt(10), bD)
	if vMinusU.Cmp(tenD) != 0 {
		return fmt.Errorf("v-u=%s != 10*d=%s", vMinusU.String(), tenD.String())
	}
	uPlusV := new(big.Int).Add(bU, bV)
	twoQ := new(big.Int).Lsh(bQ, 1)
	if uPlusV.Cmp(twoQ) != 0 {
		return fmt.Errorf("u+v=%s != 2*q=%s", uPlusV.String(), twoQ.String())
	}
	return nil
}

// VerifyFactorPairReceipt independently checks n, outcome/coverage consistency,
// strict canonical witness ordering (no duplicates), and every witness tuple.
func VerifyFactorPairReceipt(r FactorPairReceipt) error {
	if r.N == 0 {
		return errors.New("receipt n must be > 0")
	}
	if r.Coverage.TargetCount < 0 || r.Coverage.MaxSteps < 0 || r.Coverage.StepsUsed < 0 || r.GenerationTimeNS < 0 {
		return errors.New("receipt coverage counts and generation_time_ns must be >= 0")
	}
	fullMaxX := isqrtUint64(r.N - 1)

	switch r.Outcome {
	case OutcomePaletteHit:
		if r.Coverage.FullDomain {
			return errors.New("palette_hit outcome cannot claim full_domain=true")
		}
		if r.Coverage.TargetCount <= 0 {
			return fmt.Errorf("palette_hit outcome requires target_count > 0 (got %d)", r.Coverage.TargetCount)
		}
		if len(r.Witnesses) < r.Coverage.TargetCount {
			return fmt.Errorf("palette_hit outcome has %d witnesses < target_count=%d", len(r.Witnesses), r.Coverage.TargetCount)
		}
	case OutcomeBoundedSliceExhausted:
		if r.Coverage.FullDomain || r.Coverage.MaxX >= fullMaxX {
			return fmt.Errorf("bounded_slice_exhausted inconsistent with full domain (max_x=%d, full_max_x=%d)", r.Coverage.MaxX, fullMaxX)
		}
		if r.Coverage.MaxSteps > 0 && r.Coverage.StepsUsed >= r.Coverage.MaxSteps {
			return fmt.Errorf("bounded_slice_exhausted cannot have steps_used=%d >= max_steps=%d (must be resource_limit)", r.Coverage.StepsUsed, r.Coverage.MaxSteps)
		}
		if r.Coverage.TargetCount > 0 && len(r.Witnesses) >= r.Coverage.TargetCount {
			return fmt.Errorf("bounded_slice_exhausted cannot have %d witnesses >= target_count=%d (must be palette_hit)", len(r.Witnesses), r.Coverage.TargetCount)
		}
	case OutcomeResourceLimit:
		if r.Coverage.FullDomain {
			return errors.New("resource_limit outcome cannot claim full_domain=true")
		}
		if r.Coverage.MaxSteps <= 0 || r.Coverage.StepsUsed < r.Coverage.MaxSteps {
			return fmt.Errorf("resource_limit inconsistent with steps_used=%d, max_steps=%d", r.Coverage.StepsUsed, r.Coverage.MaxSteps)
		}
		if r.Coverage.TargetCount > 0 && len(r.Witnesses) >= r.Coverage.TargetCount {
			return fmt.Errorf("resource_limit cannot have %d witnesses >= target_count=%d (must be palette_hit)", len(r.Witnesses), r.Coverage.TargetCount)
		}
	case OutcomeFullDomainExhausted:
		if !r.Coverage.FullDomain || r.Coverage.MaxX < fullMaxX {
			return fmt.Errorf("full_domain_exhausted requires full_domain=true and max_x>=%d (got full_domain=%v, max_x=%d)", fullMaxX, r.Coverage.FullDomain, r.Coverage.MaxX)
		}
		if r.Coverage.MaxSteps > 0 && r.Coverage.StepsUsed >= r.Coverage.MaxSteps {
			return fmt.Errorf("full_domain_exhausted cannot have steps_used=%d >= max_steps=%d (must be resource_limit)", r.Coverage.StepsUsed, r.Coverage.MaxSteps)
		}
		if r.Coverage.TargetCount > 0 && len(r.Witnesses) >= r.Coverage.TargetCount {
			return fmt.Errorf("full_domain_exhausted cannot have %d witnesses >= target_count=%d (must be palette_hit)", len(r.Witnesses), r.Coverage.TargetCount)
		}
	default:
		return fmt.Errorf("unknown receipt outcome %q", r.Outcome)
	}

	if r.Coverage.FullDomain && r.Coverage.MaxX < fullMaxX {
		return fmt.Errorf("coverage claims full_domain=true with max_x=%d < full_max_x=%d", r.Coverage.MaxX, fullMaxX)
	}

	for i, w := range r.Witnesses {
		if w.X > r.Coverage.MaxX {
			return fmt.Errorf("witness[%d] x=%d exceeds receipt coverage max_x=%d", i, w.X, r.Coverage.MaxX)
		}
		if err := VerifySquareWitnessExact(r.N, w); err != nil {
			return fmt.Errorf("witness[%d]: %w", i, err)
		}
		if i > 0 {
			cmp := compareSquareWitness(r.Witnesses[i-1], w)
			if cmp == 0 {
				return fmt.Errorf("duplicate witness at index %d: (%d,%d,%d,%d)", i, w.X, w.Y, w.Z, w.W)
			}
			if cmp > 0 {
				return fmt.Errorf("witnesses not in canonical ascending order at index %d", i)
			}
		}
	}

	// Independently verify exhaustion and resource-limit claims by replaying the declared bounds.
	if r.Outcome == OutcomeFullDomainExhausted ||
		r.Outcome == OutcomeBoundedSliceExhausted ||
		r.Outcome == OutcomeResourceLimit {
		replayOpts := FactorPairSearchOptions{
			MaxX:        r.Coverage.MaxX,
			TargetCount: r.Coverage.TargetCount,
			MaxSteps:    r.Coverage.MaxSteps,
		}
		if r.Outcome == OutcomeFullDomainExhausted {
			replayOpts.MaxX = 0
		}
		replayed, err := SearchSquarePlusSquareFactorPair(r.N, replayOpts)
		if err != nil {
			return fmt.Errorf("outcome replay failed: %w", err)
		}
		if replayed.Outcome != r.Outcome {
			return fmt.Errorf("outcome replay returned %q, receipt claims %q", replayed.Outcome, r.Outcome)
		}
		if replayed.Coverage.StepsUsed != r.Coverage.StepsUsed {
			return fmt.Errorf("outcome replay steps_used=%d does not match receipt steps_used=%d", replayed.Coverage.StepsUsed, r.Coverage.StepsUsed)
		}
		if len(replayed.Witnesses) != len(r.Witnesses) {
			return fmt.Errorf("outcome replay found %d witness(es), receipt claims %d", len(replayed.Witnesses), len(r.Witnesses))
		}
		for i := range replayed.Witnesses {
			if replayed.Witnesses[i] != r.Witnesses[i] {
				return fmt.Errorf("outcome replay witness[%d] mismatch: got %+v, receipt has %+v", i, replayed.Witnesses[i], r.Witnesses[i])
			}
		}
	}
	return nil
}

// SearchSquarePlusSquareFactorPair searches for A282161 witnesses of n > 0 using the
// exact factor-pair + binary-norm method, returning a self-contained receipt with
// distinct outcome classification and independent per-tuple verification.
func SearchSquarePlusSquareFactorPair(n uint64, opts FactorPairSearchOptions) (FactorPairReceipt, error) {
	start := time.Now()
	if n == 0 {
		return FactorPairReceipt{}, errors.New("n must be > 0")
	}

	fullMaxX := isqrtUint64(n - 1)
	maxX := fullMaxX
	fullDomain := true
	if opts.MaxX > 0 && opts.MaxX < fullMaxX {
		maxX = opts.MaxX
		fullDomain = false
	}
	targetCount := opts.TargetCount
	if targetCount < 0 {
		targetCount = 0
	}
	maxSteps := opts.MaxSteps
	if maxSteps <= 0 {
		maxSteps = defaultFactorPairMaxSteps
	}

	var steps int64
	hitLimit := false
	hitTarget := false
	seen := make(map[[4]uint64]struct{})
	var witnesses []SquareWitness

	addWitness := func(w SquareWitness) bool {
		key := [4]uint64{w.X, w.Y, w.Z, w.W}
		if _, dup := seen[key]; dup {
			return true
		}
		if err := VerifySquareWitnessExact(n, w); err != nil {
			return true
		}
		seen[key] = struct{}{}
		witnesses = append(witnesses, w)
		if targetCount > 0 && len(witnesses) >= targetCount {
			hitTarget = true
			return false
		}
		return true
	}

	emitFromURoot := func(uRoot, wVal, x, r, d, q, u, v uint64) bool {
		// Sign +1: y - 2z = +d, U = 5z + 2d => z = (U - 2d)/5, y = 2z + d.
		if uRoot >= 2*d && (uRoot-2*d)%5 == 0 {
			z := (uRoot - 2*d) / 5
			y := 2*z + d
			if !addWitness(SquareWitness{
				X: x, Y: y, Z: z, W: wVal,
				R: r, D: d, Q: q, U: u, V: v,
			}) {
				return false
			}
		}
		// Sign -1 (only when d > 0 to deduplicate d = 0):
		// y - 2z = -d, U = 5z - 2d => z = (U + 2d)/5, y = 2z - d.
		if d > 0 && (uRoot+2*d)%5 == 0 {
			z := (uRoot + 2*d) / 5
			if 2*z >= d {
				y := 2*z - d
				if !addWitness(SquareWitness{
					X: x, Y: y, Z: z, W: wVal,
					R: r, D: d, Q: q, U: u, V: v,
				}) {
					return false
				}
			}
		}
		return true
	}

	// Case 1: x = 0 (always a square 0 = 0^2; (12*0)^2 + (5y-10z)^2 = (5|y-2z|)^2).
	// By Legendre's three-square theorem, n = 4^a*(8b+7) has no x=0 witness.
	// Use y <= z symmetry to halve iterations and emit both (y,z) and (z,y) when y < z.
	canThreeSq := func(v uint64) bool {
		for v > 0 && v%4 == 0 {
			v /= 4
		}
		return v%8 != 7
	}
	if canThreeSq(n) {
		maxY := isqrtUint64((n - 1) / 2)
		for y := uint64(0); y <= maxY && !hitLimit && !hitTarget; y++ {
			remY := n - y*y
			if remY <= y*y {
				break
			}
			maxZ := isqrtUint64(remY - 1)
			walkMod96Asc(y, maxZ, mod96SqMaskK1[remY%96], &steps, maxSteps, &hitLimit, func(z uint64) bool {
				remZ := remY - z*z
				if remZ == 0 {
					return true
				}
				if wVal, ok := exactSqrtUint64(remZ); ok && wVal > 0 {
					d1 := absDiffUint64(y, 2*z)
					if !addWitness(SquareWitness{
						X: 0, Y: y, Z: z, W: wVal,
						R: 0, D: d1, Q: 5 * d1,
					}) {
						return false
					}
					if y < z {
						d2 := absDiffUint64(z, 2*y)
						if !addWitness(SquareWitness{
							X: 0, Y: z, Z: y, W: wVal,
							R: 0, D: d2, Q: 5 * d2,
						}) {
							return false
						}
					}
				}
				return true
			})
		}
	}

	// Case 2: positive squares x = r^2 <= maxX.
	maxR := isqrtUint64(maxX)
	const maxFastN = (uint64(1) << 62) / 5
	bigFive := big.NewInt(5)
	for r := uint64(1); r <= maxR && !hitLimit && !hitTarget; r++ {
		x := r * r
		x2 := x * x
		if x2 >= n {
			break
		}
		remX := n - x2

		enumFactorPairs144X2(r, func(u, v uint64) bool {
			if hitLimit || hitTarget {
				return false
			}
			d := (v - u) / 10

			var mVal uint64
			var bigM *big.Int
			if n <= maxFastN && d <= 3037000499 {
				// Cauchy-Schwarz bound: d^2 <= 5*(n - x^2 - 1).
				dSq := d * d
				if dSq > 5*(remX-1) {
					return true
				}
				mVal = 5*remX - dSq
			} else {
				bD := new(big.Int).SetUint64(d)
				dSq := new(big.Int).Mul(bD, bD)
				csBound := new(big.Int).Mul(bigFive, new(big.Int).SetUint64(remX-1))
				if dSq.Cmp(csBound) > 0 {
					return true
				}
				bigM = new(big.Int).Mul(bigFive, new(big.Int).SetUint64(remX))
				bigM.Sub(bigM, dSq)
				if bigM.Sign() <= 0 {
					return true
				}
				if bigM.IsUint64() {
					mVal = bigM.Uint64()
					bigM = nil
				}
			}

			// Safe after Cauchy-Schwarz: u <= 12*x and d < sqrt(5*remX), so u + 5*d fits in uint64.
			q := u + 5*d

			skipCandidateBlock := func(wCount uint64) bool {
				if wCount == 0 {
					return true
				}
				if steps >= maxSteps || wCount >= uint64(maxSteps-steps) {
					steps = maxSteps
					hitLimit = true
					return false
				}
				steps += int64(wCount)
				return true
			}

			if bigM == nil {
				maxW := isqrtUint64(mVal / 5)
				if canRejectNormPairUint64(mVal, d, remX) {
					return skipCandidateBlock(maxW)
				}
				return walkMod96Desc(maxW, 1, mod96SqMaskK5[mVal%96], &steps, maxSteps, &hitLimit, func(wVal uint64) bool {
					uSq := mVal - 5*wVal*wVal
					uRoot, ok := exactSqrtUint64(uSq)
					if !ok {
						return true
					}
					return emitFromURoot(uRoot, wVal, x, r, d, q, u, v)
				})
			}

			// Exact big.Int norm loop for n > MaxUint64/5 where 5*(n - x^2) - d^2 > MaxUint64.
			// bigM / 5 <= remX < 2^64, so maxW always fits in uint64.
			scratchM := new(big.Int)
			scratchRem := new(big.Int)
			scratchP := new(big.Int)
			maxW := isqrtUint64(scratchM.Quo(bigM, bigFive).Uint64())
			if canRejectNormPairBig(bigM, d, remX, scratchM, scratchRem, scratchP) {
				return skipCandidateBlock(maxW)
			}
			mask := mod96SqMaskK5[bigMod96(bigM, scratchRem)]
			if mask == 0 {
				return skipCandidateBlock(maxW)
			}
			wBig := new(big.Int)
			fiveW2 := new(big.Int)
			uSqBig := new(big.Int)
			uRootBig := new(big.Int)
			uSqCheck := new(big.Int)
			return walkMod96Desc(maxW, 1, mask, &steps, maxSteps, &hitLimit, func(wVal uint64) bool {
				wBig.SetUint64(wVal)
				fiveW2.Mul(wBig, wBig)
				fiveW2.Mul(fiveW2, bigFive)
				uSqBig.Sub(bigM, fiveW2)
				if uSqBig.Sign() < 0 {
					return true
				}
				uRootBig.Sqrt(uSqBig)
				uSqCheck.Mul(uRootBig, uRootBig)
				if uSqCheck.Cmp(uSqBig) != 0 || !uRootBig.IsUint64() {
					return true
				}
				return emitFromURoot(uRootBig.Uint64(), wVal, x, r, d, q, u, v)
			})
		})
	}

	sort.Slice(witnesses, func(i, j int) bool {
		return compareSquareWitness(witnesses[i], witnesses[j]) < 0
	})

	var outcome FactorPairOutcome
	switch {
	case hitTarget:
		outcome = OutcomePaletteHit
	case hitLimit:
		outcome = OutcomeResourceLimit
	case !fullDomain:
		outcome = OutcomeBoundedSliceExhausted
	default:
		outcome = OutcomeFullDomainExhausted
	}

	return FactorPairReceipt{
		N:       n,
		Outcome: outcome,
		Coverage: FactorPairCoverage{
			MaxX:        maxX,
			FullDomain:  fullDomain && !hitLimit && !hitTarget,
			TargetCount: targetCount,
			MaxSteps:    maxSteps,
			StepsUsed:   steps,
		},
		Witnesses:        witnesses,
		GenerationTimeNS: time.Since(start).Nanoseconds(),
	}, nil
}

func exactAuxSqrt(x, d uint64) (uint64, bool) {
	// Fast uint64 path: 144*x^2 <= 9.22e18 and 25*d^2 <= 9.22e18 => sum < 2^64.
	if x <= 253_083_375 && d <= 607_400_099 {
		aux := 144*x*x + 25*d*d
		if !isPossibleSquareMod16(aux) {
			return 0, false
		}
		return exactSqrtUint64(aux)
	}
	bX := new(big.Int).SetUint64(x)
	bD := new(big.Int).SetUint64(d)
	t1 := new(big.Int).Mul(big.NewInt(12), bX)
	t1.Mul(t1, t1)
	t2 := new(big.Int).Mul(big.NewInt(5), bD)
	t2.Mul(t2, t2)
	aux := new(big.Int).Add(t1, t2)
	low4 := uint64(aux.Bit(0) | aux.Bit(1)<<1 | aux.Bit(2)<<2 | aux.Bit(3)<<3)
	if !isPossibleSquareMod16(low4) {
		return 0, false
	}
	q := new(big.Int).Sqrt(aux)
	if new(big.Int).Mul(q, q).Cmp(aux) != 0 || !q.IsUint64() {
		return 0, false
	}
	return q.Uint64(), true
}

// EnumerateSquarePlusSquareDirect directly enumerates all A282161 witnesses of n
// from the original square predicate without using factor pairs or binary norms,
// providing an independent reference oracle for small bounded cross-checks.
func EnumerateSquarePlusSquareDirect(n uint64) []SquareWitness {
	if n == 0 {
		return nil
	}
	var out []SquareWitness
	maxR := isqrtUint64(isqrtUint64(n - 1))
	for r := uint64(0); r <= maxR; r++ {
		x := r * r
		remX := n - x*x
		if remX == 0 {
			continue
		}
		maxY := isqrtUint64(remX - 1)
		for y := uint64(0); y <= maxY; y++ {
			remY := remX - y*y
			if remY == 0 {
				continue
			}
			maxZ := isqrtUint64(remY - 1)
			for z := uint64(0); z <= maxZ; z++ {
				remZ := remY - z*z
				if remZ == 0 || !isPossibleSquareMod16(remZ) {
					continue
				}
				wVal, ok := exactSqrtUint64(remZ)
				if !ok || wVal == 0 {
					continue
				}
				d := absDiffUint64(y, 2*z)
				q, okQ := exactAuxSqrt(x, d)
				if !okQ {
					continue
				}
				var u, v uint64
				if x > 0 {
					u = q - 5*d
					v = q + 5*d
				}
				out = append(out, SquareWitness{
					X: x, Y: y, Z: z, W: wVal,
					R: r, D: d, Q: q, U: u, V: v,
				})
			}
		}
	}
	sort.Slice(out, func(i, j int) bool {
		return compareSquareWitness(out[i], out[j]) < 0
	})
	return out
}

// EmitSquareFactorPairLean emits a standalone, Init-only Lean 4 module proving:
//  1. Both directions of the factor-pair equivalence for (12x)^2 + (5d)^2 = q^2, and
//  2. One-witness and two-witness acceptance on the supplied tiny receipt fixture(s).
//
// Uses only Lean 4 core (Init) tactics and standard axioms.
func EmitSquareFactorPairLean(oneFixture, twoFixture FactorPairReceipt) (string, error) {
	if err := VerifyFactorPairReceipt(oneFixture); err != nil {
		return "", fmt.Errorf("oneFixture invalid: %w", err)
	}
	if len(oneFixture.Witnesses) < 1 {
		return "", errors.New("oneFixture must contain at least 1 witness")
	}
	if err := VerifyFactorPairReceipt(twoFixture); err != nil {
		return "", fmt.Errorf("twoFixture invalid: %w", err)
	}
	if len(twoFixture.Witnesses) < 2 {
		return "", errors.New("twoFixture must contain at least 2 distinct witnesses")
	}

	w0 := oneFixture.Witnesses[0]
	w1 := twoFixture.Witnesses[0]
	w2 := twoFixture.Witnesses[1]

	var b strings.Builder
	b.WriteString("-- Auto-generated by arith-witness (square factor-pair certificate, #1652).\n")
	b.WriteString("-- Standalone Lean 4 (Init-only) proof of factor-pair equivalence and tiny\n")
	b.WriteString("-- one/two-witness acceptance fixtures using standard kernel tactics only.\n\n")
	b.WriteString("namespace ArithWitness.SquareFactorPair\n\n")
	b.WriteString("def isA282161Witness (n x y z w : Nat) : Prop :=\n")
	b.WriteString("  0 < w ∧\n")
	b.WriteString("  x * x + y * y + z * z + w * w = n ∧\n")
	b.WriteString("  (∃ r : Nat, r * r = x) ∧\n")
	b.WriteString("  (∃ q : Nat,\n")
	b.WriteString("    ((12 * (x : Int)) * (12 * (x : Int)) +\n")
	b.WriteString("      (5 * (y : Int) - 10 * (z : Int)) * (5 * (y : Int) - 10 * (z : Int))) =\n")
	b.WriteString("    (q : Int) * (q : Int))\n\n")

	// Factor-pair equivalence (forward + converse).
	b.WriteString("theorem factor_pair_forward (x d u v q : Nat)\n")
	b.WriteString("    (huv : u ≤ v) (hmul : u * v = 144 * (x * x))\n")
	b.WriteString("    (hdiff : v - u = 10 * d) (hsum : u + v = 2 * q) :\n")
	b.WriteString("    (12 * x) * (12 * x) + (5 * d) * (5 * d) = q * q := by\n")
	b.WriteString("  have hv : v = u + 10 * d := by omega\n")
	b.WriteString("  have hq : q = u + 5 * d := by omega\n")
	b.WriteString("  subst hv; subst hq\n")
	b.WriteString("  have h1 : (12 * x) * (12 * x) = 144 * (x * x) := by\n")
	b.WriteString("    calc (12 * x) * (12 * x) = (12 * 12) * (x * x) := by\n")
	b.WriteString("          rw [Nat.mul_assoc, ← Nat.mul_assoc x 12 x, Nat.mul_comm x 12, Nat.mul_assoc 12 x x, ← Nat.mul_assoc]\n")
	b.WriteString("      _ = 144 * (x * x) := rfl\n")
	b.WriteString("  rw [h1, ← hmul]\n")
	b.WriteString("  calc u * (u + 10 * d) + (5 * d) * (5 * d)\n")
	b.WriteString("      = u * u + u * (10 * d) + 25 * (d * d) := by\n")
	b.WriteString("        rw [Nat.mul_add]\n")
	b.WriteString("        have h25 : (5 * d) * (5 * d) = 25 * (d * d) := by\n")
	b.WriteString("          rw [Nat.mul_assoc, ← Nat.mul_assoc d 5 d, Nat.mul_comm d 5, Nat.mul_assoc 5 d d, ← Nat.mul_assoc]\n")
	b.WriteString("        rw [h25]\n")
	b.WriteString("    _ = (u + 5 * d) * (u + 5 * d) := by\n")
	b.WriteString("        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]\n")
	b.WriteString("        have h25 : (5 * d) * (5 * d) = 25 * (d * d) := by\n")
	b.WriteString("          rw [Nat.mul_assoc, ← Nat.mul_assoc d 5 d, Nat.mul_comm d 5, Nat.mul_assoc 5 d d, ← Nat.mul_assoc]\n")
	b.WriteString("        have h10 : u * (5 * d) + (5 * d) * u = u * (10 * d) := by\n")
	b.WriteString("          rw [Nat.mul_comm (5 * d) u, ← Nat.mul_add, ← Nat.add_mul]\n")
	b.WriteString("        rw [h25]\n")
	b.WriteString("        omega\n\n")

	b.WriteString("theorem factor_pair_converse (x d q : Nat)\n")
	b.WriteString("    (heq : (12 * x) * (12 * x) + (5 * d) * (5 * d) = q * q) :\n")
	b.WriteString("    ∃ u v : Nat, u ≤ v ∧ u * v = 144 * (x * x) ∧ v - u = 10 * d ∧ u + v = 2 * q := by\n")
	b.WriteString("  have h5d_le_q : 5 * d ≤ q := Nat.le_of_not_lt fun hgt => by\n")
	b.WriteString("    have hsq : q * q < (5 * d) * (5 * d) := Nat.mul_lt_mul_of_lt_of_lt hgt hgt\n")
	b.WriteString("    omega\n")
	b.WriteString("  refine ⟨q - 5 * d, q + 5 * d, by omega, ?_, by omega, by omega⟩\n")
	b.WriteString("  have h1 : (12 * x) * (12 * x) = 144 * (x * x) := by\n")
	b.WriteString("    rw [Nat.mul_assoc, ← Nat.mul_assoc x 12 x, Nat.mul_comm x 12, Nat.mul_assoc 12 x x, ← Nat.mul_assoc]\n")
	b.WriteString("  have hsub : (q - 5 * d) * (q + 5 * d) + (5 * d) * (5 * d) = q * q := by\n")
	b.WriteString("    have hq : q = (q - 5 * d) + 5 * d := by omega\n")
	b.WriteString("    generalize h_u : q - 5 * d = u at hq ⊢\n")
	b.WriteString("    rw [hq, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]\n")
	b.WriteString("    have hcomm : (5 * d) * u = u * (5 * d) := Nat.mul_comm _ _\n")
	b.WriteString("    omega\n")
	b.WriteString("  omega\n\n")

	// Tiny fixture one-witness and two-witness acceptance theorems.
	fmt.Fprintf(&b, "theorem one_witness_fixture_%d :\n", oneFixture.N)
	fmt.Fprintf(&b, "    isA282161Witness %d %d %d %d %d := by\n", oneFixture.N, w0.X, w0.Y, w0.Z, w0.W)
	fmt.Fprintf(&b, "  refine ⟨by decide, by decide, ⟨%d, by decide⟩, ⟨%d, by decide⟩⟩\n\n", w0.R, w0.Q)

	fmt.Fprintf(&b, "theorem two_witness_fixture_%d :\n", twoFixture.N)
	fmt.Fprintf(&b, "    isA282161Witness %d %d %d %d %d ∧\n", twoFixture.N, w1.X, w1.Y, w1.Z, w1.W)
	fmt.Fprintf(&b, "    isA282161Witness %d %d %d %d %d ∧\n", twoFixture.N, w2.X, w2.Y, w2.Z, w2.W)
	fmt.Fprintf(&b, "    (%d, %d, %d, %d) ≠ (%d, %d, %d, %d) := by\n", w1.X, w1.Y, w1.Z, w1.W, w2.X, w2.Y, w2.Z, w2.W)
	fmt.Fprintf(&b, "  refine ⟨⟨by decide, by decide, ⟨%d, by decide⟩, ⟨%d, by decide⟩⟩,\n", w1.R, w1.Q)
	fmt.Fprintf(&b, "          ⟨by decide, by decide, ⟨%d, by decide⟩, ⟨%d, by decide⟩⟩,\n", w2.R, w2.Q)
	b.WriteString("          by decide⟩\n\n")
	b.WriteString("end ArithWitness.SquareFactorPair\n")

	return b.String(), nil
}
