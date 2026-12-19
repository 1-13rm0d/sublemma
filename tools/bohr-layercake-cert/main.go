package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"math"
	"math/big"
	"os"
	"sort"
	"strconv"
	"strings"
	"time"

	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
)

const (
	floatPrec     = 280 // ~84 decimal digits (exceeds reference 80-digit Decimal)
	qExactMax     = 2500
	defaultK      = 35
	defaultSteps  = 80
	defaultP0     = 283
	maxK          = 1000
	maxSteps      = 10000
	maxB0         = 100_000_000
	gammaExp      = 1.781072417990198
	rsConst       = 2.50637
	e2Plus1       = math.E*math.E + 1.0 + 1e-9
	benkoskiRatio = 2682.0 / 1295.0
)

var (
	scaleInt    *big.Int
	scaleFlt    *big.Float
	phLo        *big.Float
	c1Hi        *big.Float
	fourC1Hi    *big.Float
	piLo        *big.Float
	erfLo       *big.Float
	ln2Hi       *big.Float
	oneFlt      *big.Float
	twoFlt      *big.Float
	fourFlt     *big.Float
	nineHundred *big.Float
	point11     *big.Float
	eps60M      *big.Float
	eps60P      *big.Float
	sqrtHalfFlt *big.Float
	logEpsFlt   *big.Float
	phSqrtPiErf *big.Float
	twoOverPi2  *big.Float
	minLHSFlt   *big.Float
	phiTable    []int
	e2Val       = math.E * math.E
)

func init() {
	scaleInt = new(big.Int).Exp(big.NewInt(10), big.NewInt(40), nil)
	scaleFlt = new(big.Float).SetPrec(floatPrec).SetInt(scaleInt)

	oneFlt = newBF(1)
	twoFlt = newBF(2)
	fourFlt = newBF(4)
	nineHundred = newBF(900)
	point11 = parseBF("1.1")
	eps60M = subBF(oneFlt, parseBF("1e-60"))
	eps60P = addBF(oneFlt, parseBF("1e-60"))
	sqrtHalfFlt = parseBF("0.70710678")
	logEpsFlt = parseBF("1e-78")

	phBase := parseBF(strconv.FormatFloat(math.Cos(2*math.Pi*2.001/30), 'g', -1, 64))
	phLo = mulBF(phBase, subBF(oneFlt, parseBF("1e-12")))
	c1Base := parseBF(strconv.FormatFloat(-math.Log(math.Cos(2*math.Pi/30))*225, 'g', -1, 64))
	c1Hi = mulBF(c1Base, addBF(oneFlt, parseBF("1e-12")))
	fourC1Hi = mulBF(fourFlt, c1Hi)
	piLo = parseBF("3.14159265358979323846264338327950288419")
	erfLo = parseBF("0.9999")
	ln2Hi = parseBF("0.6931471805599453094172321214581765680755001343602552541206800094933936219696947156058633269964186875")
	phSqrtPiErf = mulBF(mulBF(phLo, sqrtBF(piLo)), erfLo)
	twoOverPi2 = mulBF(quoBF(twoFlt, mulBF(piLo, piLo)), eps60P)
	minLHSFlt = mulBF(newBF(9), addBF(oneFlt, parseBF("1e-9")))
	phiTable = phiSieve(qExactMax)
}

func newBF(v int64) *big.Float {
	return new(big.Float).SetPrec(floatPrec).SetInt64(v)
}

func parseBF(s string) *big.Float {
	f, _, err := big.ParseFloat(s, 10, floatPrec, big.ToNearestEven)
	if err != nil {
		panic(fmt.Sprintf("parseBF(%q): %v", s, err))
	}
	return f
}

func addBF(a, b *big.Float) *big.Float {
	return new(big.Float).SetPrec(floatPrec).Add(a, b)
}

func subBF(a, b *big.Float) *big.Float {
	return new(big.Float).SetPrec(floatPrec).Sub(a, b)
}

func mulBF(a, b *big.Float) *big.Float {
	return new(big.Float).SetPrec(floatPrec).Mul(a, b)
}

func quoBF(a, b *big.Float) *big.Float {
	return new(big.Float).SetPrec(floatPrec).Quo(a, b)
}

func sqrtBF(a *big.Float) *big.Float {
	return new(big.Float).SetPrec(floatPrec).Sqrt(a)
}

// bigLog computes ln(z) for positive z at floatPrec using binary exponent
// reduction, two square roots to shrink |t|, and the rapidly converging atanh series:
//
//	ln(y) = 2 * sum_{j>=0} ((y-1)/(y+1))^(2j+1) / (2j+1).
func bigLog(z *big.Float) (*big.Float, error) {
	if z.Sign() <= 0 {
		return nil, fmt.Errorf("bigLog requires positive argument")
	}
	mant := new(big.Float).SetPrec(floatPrec)
	exp := z.MantExp(mant)
	if mant.Cmp(sqrtHalfFlt) < 0 {
		mant.Mul(mant, twoFlt)
		exp--
	}
	// Two square roots shrink |mant-1| by ~4x, so t^2 drops by ~16x (~12 terms for 280 bits).
	mant.Sqrt(mant)
	mant.Sqrt(mant)

	num := new(big.Float).SetPrec(floatPrec).Sub(mant, oneFlt)
	den := new(big.Float).SetPrec(floatPrec).Add(mant, oneFlt)
	t := new(big.Float).SetPrec(floatPrec).Quo(num, den)
	t2 := new(big.Float).SetPrec(floatPrec).Mul(t, t)
	term := new(big.Float).SetPrec(floatPrec).Set(t)
	sum := new(big.Float).SetPrec(floatPrec).Set(t)
	delta := new(big.Float).SetPrec(floatPrec)
	absDelta := new(big.Float).SetPrec(floatPrec)
	kF := new(big.Float).SetPrec(floatPrec)
	for k := int64(3); k < 200; k += 2 {
		term.Mul(term, t2)
		kF.SetInt64(k)
		delta.Quo(term, kF)
		sum.Add(sum, delta)
		absDelta.Abs(delta)
		if absDelta.Cmp(logEpsFlt) < 0 {
			break
		}
	}
	// Multiply by 2 * 4 = 8 to undo the two square roots and the atanh factor of 2.
	sum.Mul(sum, newBF(8))
	if exp != 0 {
		kF.SetInt64(int64(exp))
		kF.Mul(kF, ln2Hi)
		sum.Add(sum, kF)
	}
	return sum, nil
}

// sHiScaled computes a conservative ceiling upper bound on S(x, m) * 10^40.
func sHiScaled(x, m *big.Int) (*big.Int, error) {
	mF := new(big.Float).SetPrec(floatPrec).SetInt(m)
	xF := new(big.Float).SetPrec(floatPrec).SetInt(x)
	fourC1M := new(big.Float).SetPrec(floatPrec).Mul(fourC1Hi, mF)
	lhs := new(big.Float).SetPrec(floatPrec).Quo(fourC1M, nineHundred)
	if lhs.Cmp(minLHSFlt) < 0 {
		return nil, fmt.Errorf("asymptotic erf guard failed for m=%s", m.String())
	}
	fourC1M.Sqrt(fourC1M)
	fourC1M.Mul(fourC1M, xF)
	i0Lo := new(big.Float).SetPrec(floatPrec).Quo(phSqrtPiErf, fourC1M)
	i0Lo.Mul(i0Lo, eps60M)
	arg := new(big.Float).SetPrec(floatPrec).Quo(point11, i0Lo)
	lnVal, err := bigLog(arg)
	if err != nil {
		return nil, err
	}
	lnVal.Mul(lnVal, twoOverPi2)
	lnVal.Mul(lnVal, scaleFlt)
	// Ceiling rounding into *big.Int + 1 matches reference Decimal ROUND_CEILING + 1.
	ceilInt := new(big.Int)
	_, acc := lnVal.Int(ceilInt)
	if acc == big.Below {
		ceilInt.Add(ceilInt, big.NewInt(1))
	}
	ceilInt.Add(ceilInt, big.NewInt(1))
	return ceilInt, nil
}

// icbrt returns ceil(n^(1/3)) + 1 for non-negative n (matching reference icbrt).
func icbrt(n *big.Int) *big.Int {
	if n.Sign() <= 0 {
		return big.NewInt(1)
	}
	r := new(big.Int).Lsh(big.NewInt(1), uint((n.BitLen()+2)/3))
	two := big.NewInt(2)
	three := big.NewInt(3)
	r2 := new(big.Int)
	r3 := new(big.Int)
	q := new(big.Int)
	for {
		r2.Mul(r, r)
		r3.Mul(r2, r)
		if r3.Cmp(n) <= 0 {
			break
		}
		q.Quo(n, r2)
		r.Mul(two, r)
		r.Add(r, q)
		r.Quo(r, three)
	}
	rp1 := new(big.Int)
	for {
		rp1.Add(r, big.NewInt(1))
		r2.Mul(rp1, rp1)
		r3.Mul(r2, rp1)
		if r3.Cmp(n) > 0 {
			break
		}
		r.Set(rp1)
	}
	return new(big.Int).Add(r, big.NewInt(1))
}

func phiSieve(n int) []int {
	ph := make([]int, n+1)
	for i := 0; i <= n; i++ {
		ph[i] = i
	}
	for i := 2; i <= n; i++ {
		if ph[i] == i {
			for j := i; j <= n; j += i {
				ph[j] -= ph[j] / i
			}
		}
	}
	return ph
}

func qOverPhiRS(qHi, qLo int64) float64 {
	return gammaExp*math.Log(math.Log(float64(qHi))) + rsConst/math.Log(math.Log(float64(qLo)))
}

func cntUpperBetaLt1(x, q, invQ, qOverPhi, t float64) float64 {
	s := t * q
	sumL := 4.0 * s
	if cand := 2.0*s + 1.0; cand < sumL {
		sumL = cand
	}
	if s <= 0.5 && 1.0 < sumL {
		sumL = 1.0
	}
	nk := math.Floor(2.0*s + 2.0)
	bInt := x*invQ*sumL + nk
	if s < 0.5 {
		if alt := 4.0*t*x + 2.0; alt < bInt {
			bInt = alt
		}
	}
	wTot := x * sumL
	if nk >= 1 && wTot > e2Val*nk*q {
		bBT := e2Plus1*nk + 2.0*qOverPhi*(wTot*invQ)/math.Log(wTot/(nk*q))
		if bBT < bInt {
			return bBT * (1.0 + 1e-12)
		}
	}
	return bInt * (1.0 + 1e-12)
}

func cntUpperBetaBox(x, q, invQ, qOverPhi, t, invBLo, bHi float64) float64 {
	s := t * q
	sumL := 2.0*s + 1.0
	if cand := 2.0 * s * (1.0 + (1.0+2.0*s)*invBLo); cand < sumL {
		sumL = cand
	}
	if s <= 0.5 && 1.0 < sumL {
		sumL = 1.0
	}
	nk := math.Floor(bHi + 2.0*s + 1.0)
	bInt := x*invQ*sumL + nk
	wTot := x * sumL
	if nk >= 1 && wTot > e2Val*nk*q {
		bBT := e2Plus1*nk + 2.0*qOverPhi*(wTot*invQ)/math.Log(wTot/(nk*q))
		if bBT < bInt {
			return bBT * (1.0 + 1e-12)
		}
	}
	return bInt * (1.0 + 1e-12)
}

func lowerRiemann(x, m float64, q int64, qOverPhi float64, k int, sBound float64, steps int) bool {
	if steps < 2 {
		return false
	}
	const (
		hiPad = 1.0 + 1e-12
		loPad = 1.0 - 1e-10
	)
	if q == 1 && (1.0/30.0)*(1.0/30.0)*(m-1.0)*loPad < sBound {
		return false
	}
	qf := float64(q)
	invQ := 1.0 / qf
	tMax := 1.5 * m / x
	if tMax > 0.5 {
		tMax = 0.5
	}
	dt := (tMax / float64(steps)) * (1.0 - 1e-12)
	twoDt := 2.0 * dt
	mMinus1 := m - 1.0
	// Check tightest beta boxes first so failing m values reject immediately.
	boxes := [][2]float64{
		{16, float64(k)}, {8, 16}, {4, 8}, {2, 4}, {1, 2}, {0, 1},
	}
	for _, box := range boxes {
		isLt1 := box[0] == 0
		if !isLt1 && box[0] >= box[1] {
			continue
		}
		var invBLo float64
		if !isLt1 {
			invBLo = 1.0 / box[0]
		}
		bHi := box[1]
		val := 0.0
		for i := 0; i < steps; i++ {
			tLo := float64(i) * dt
			tHi := float64(i+1) * (tMax / float64(steps)) * hiPad
			var cnt float64
			if isLt1 {
				cnt = cntUpperBetaLt1(x, qf, invQ, qOverPhi, tHi)
			} else {
				cnt = cntUpperBetaBox(x, qf, invQ, qOverPhi, tHi, invBLo, bHi)
			}
			rem := mMinus1 - cnt
			if rem > 0 {
				val += twoDt * tLo * rem
			} else {
				break
			}
		}
		if val*loPad < sBound {
			return false
		}
	}
	return true
}

func cntUpperBetaLt1Interval(x, qLo, qHi, qOverPhi, t float64) float64 {
	sLo := t * qLo
	sHi := t * qHi
	sumLLo := 4.0 * sLo
	if cand := 2.0*sLo + 1.0; cand < sumLLo {
		sumLLo = cand
	}
	if sHi <= 0.5 && 1.0 < sumLLo {
		sumLLo = 1.0
	}
	sumLHi := 4.0 * sHi
	if cand := 2.0*sHi + 1.0; cand < sumLHi {
		sumLHi = cand
	}
	if sHi <= 0.5 && 1.0 < sumLHi {
		sumLHi = 1.0
	}
	nkHi := math.Floor(2.0*sHi + 2.0)
	bInt := (x/qLo)*sumLHi + nkHi
	if sHi < 0.5 {
		if alt := 4.0*t*x + 2.0; alt < bInt {
			bInt = alt
		}
	}
	wLo := x * sumLLo
	wHi := x * sumLHi
	if nkHi >= 1 && wLo > e2Val*nkHi*qHi {
		// On [qLo, qHi], numerator w/q <= wHi/qLo and denominator ln(w/(N_k*q)) >= ln(wLo/(nkHi*qHi)) > 2.
		bBT := e2Plus1*nkHi + 2.0*qOverPhi*(wHi/qLo)/math.Log(wLo/(nkHi*qHi))
		if bBT < bInt {
			return bBT * (1.0 + 1e-12)
		}
	}
	return bInt * (1.0 + 1e-12)
}

func cntUpperBetaBoxInterval(x, qLo, qHi, qOverPhi, t, invBLo, bHi float64) float64 {
	sLo := t * qLo
	sHi := t * qHi
	sumLLo := 2.0*sLo + 1.0
	if cand := 2.0 * sLo * (1.0 + (1.0+2.0*sLo)*invBLo); cand < sumLLo {
		sumLLo = cand
	}
	if sHi <= 0.5 && 1.0 < sumLLo {
		sumLLo = 1.0
	}
	sumLHi := 2.0*sHi + 1.0
	if cand := 2.0 * sHi * (1.0 + (1.0+2.0*sHi)*invBLo); cand < sumLHi {
		sumLHi = cand
	}
	if sHi <= 0.5 && 1.0 < sumLHi {
		sumLHi = 1.0
	}
	nkHi := math.Floor(bHi + 2.0*sHi + 1.0)
	bInt := (x/qLo)*sumLHi + nkHi
	wLo := x * sumLLo
	wHi := x * sumLHi
	if nkHi >= 1 && wLo > e2Val*nkHi*qHi {
		bBT := e2Plus1*nkHi + 2.0*qOverPhi*(wHi/qLo)/math.Log(wLo/(nkHi*qHi))
		if bBT < bInt {
			return bBT * (1.0 + 1e-12)
		}
	}
	return bInt * (1.0 + 1e-12)
}

func lowerRiemannInterval(x, m float64, qLo, qHi int64, qOverPhi float64, k int, sBound float64, steps int) bool {
	if steps < 2 || qLo < 1 || qHi < qLo {
		return false
	}
	const (
		hiPad = 1.0 + 1e-12
		loPad = 1.0 - 1e-10
	)
	if qLo == 1 && (1.0/30.0)*(1.0/30.0)*(m-1.0)*loPad < sBound {
		return false
	}
	qLoF := float64(qLo)
	qHiF := float64(qHi)
	tMax := 1.5 * m / x
	if tMax > 0.5 {
		tMax = 0.5
	}
	dt := (tMax / float64(steps)) * (1.0 - 1e-12)
	twoDt := 2.0 * dt
	mMinus1 := m - 1.0
	// Check tightest beta boxes first so failing m values reject immediately.
	boxes := [][2]float64{
		{16, float64(k)}, {8, 16}, {4, 8}, {2, 4}, {1, 2}, {0, 1},
	}
	for _, box := range boxes {
		isLt1 := box[0] == 0
		if !isLt1 && box[0] >= box[1] {
			continue
		}
		var invBLo float64
		if !isLt1 {
			invBLo = 1.0 / box[0]
		}
		bHi := box[1]
		val := 0.0
		for i := 0; i < steps; i++ {
			tLo := float64(i) * dt
			tHi := float64(i+1) * (tMax / float64(steps)) * hiPad
			var cnt float64
			if isLt1 {
				cnt = cntUpperBetaLt1Interval(x, qLoF, qHiF, qOverPhi, tHi)
			} else {
				cnt = cntUpperBetaBoxInterval(x, qLoF, qHiF, qOverPhi, tHi, invBLo, bHi)
			}
			rem := mMinus1 - cnt
			if rem > 0 {
				val += twoDt * tLo * rem
			} else {
				break
			}
		}
		if val*loPad < sBound {
			return false
		}
	}
	return true
}

func smallQOK(x, m float64, qInt int64, k int, sBound float64, steps int) bool {
	if steps < 2 || qInt < 2 {
		return false
	}
	limit := qInt
	if limit > qExactMax+1 {
		limit = qExactMax + 1
	}
	for q := int64(1); q < limit; q++ {
		if !lowerRiemann(x, m, q, float64(q)/float64(phiTable[q]), k, sBound, steps) {
			return false
		}
	}
	if qInt-1 > qExactMax {
		qop := qOverPhiRS(qInt-1, qExactMax+1)
		qa := int64(qExactMax + 1)
		for qa < qInt {
			qb := int64(float64(qa) * 1.01)
			if qb < qa {
				qb = qa
			}
			if qb > qInt-1 {
				qb = qInt - 1
			}
			if !lowerRiemannInterval(x, m, qa, qb, qop, k, sBound, steps) {
				return false
			}
			qa = qb + 1
		}
	}
	return true
}

func scaledToFloat(sSc *big.Int) float64 {
	f := new(big.Float).SetPrec(floatPrec).SetInt(sSc)
	f.Quo(f, scaleFlt)
	v, _ := f.Float64()
	return v * (1.0 + 1e-12)
}

func mstarV2(x *big.Int, k, steps int, cache map[string]*big.Int) (*big.Int, error) {
	key := x.String()
	if cached, ok := cache[key]; ok {
		return new(big.Int).Set(cached), nil
	}
	kBig := big.NewInt(int64(k))
	kPlus1 := big.NewInt(int64(k + 1))
	aBig := new(big.Int).Mul(big.NewInt(2), x)
	aBig.Mul(aBig, kPlus1)
	aBig.Quo(aBig, kBig)

	sqrtX := new(big.Int).Sqrt(x)
	initM := new(big.Int).Mul(big.NewInt(2), sqrtX)
	if initM.Cmp(big.NewInt(1000)) < 0 {
		initM = big.NewInt(1000)
	}
	sSc, err := sHiScaled(x, initM)
	if err != nil {
		return nil, err
	}
	tmp := new(big.Int).Mul(big.NewInt(3), aBig)
	tmp.Mul(tmp, aBig)
	tmp.Mul(tmp, sSc)
	tmp.Quo(tmp, scaleInt)
	g := icbrt(tmp)
	g.Add(g, big.NewInt(int64(k+10)))

	lo := new(big.Int).Quo(g, big.NewInt(2))
	if lo.Cmp(big.NewInt(1000)) < 0 {
		lo = big.NewInt(1000)
	}
	hi := new(big.Int).Mul(g, big.NewInt(2))
	maxHi := new(big.Int).Mul(big.NewInt(2), x)
	maxHi.Quo(maxHi, big.NewInt(30))
	if hi.Cmp(maxHi) > 0 {
		hi = maxHi
	}

	hundred := big.NewInt(100)
	four := big.NewInt(4)
	thirty := big.NewInt(30)
	three := big.NewInt(3)
	kPlus2 := big.NewInt(int64(k + 2))
	a2x3 := new(big.Int).Mul(aBig, aBig)
	a2x3.Mul(a2x3, three)

	mid := new(big.Int)
	d := new(big.Int)
	d4 := new(big.Int)
	lhs := new(big.Int)
	rhs := new(big.Int)
	okWithS := func(cand, sBound *big.Int) bool {
		d4.Mul(cand, four)
		d4.Quo(d4, hundred)
		d.Sub(cand, big.NewInt(1))
		d.Sub(d, d4)
		d.Sub(d, kPlus2)
		if d.Sign() <= 0 || new(big.Int).Mul(thirty, d).Cmp(aBig) > 0 {
			return false
		}
		lhs.Mul(d, d)
		lhs.Mul(lhs, d)
		lhs.Mul(lhs, scaleInt)
		rhs.Mul(a2x3, sBound)
		return lhs.Cmp(rhs) >= 0
	}

	// Fast exact bracket: 4 fixed-point icbrt iterations put m* within a tiny window,
	// avoiding ~650 calls to sHiScaled per doubling of x. If unbracketed, fall back
	// to expanding the bracket until okWithS(hi) holds (or fail closed at maxHi).
	minLo := big.NewInt(1000)
	if lo.Cmp(minLo) < 0 {
		lo.Set(minLo)
	}
	ninetySix := big.NewInt(96)
	bracketed := false
	mEst := new(big.Int).Set(g)
	for iter := 0; iter < 4; iter++ {
		sEst, err := sHiScaled(x, mEst)
		if err != nil {
			mEst = nil
			break
		}
		target := new(big.Int).Mul(a2x3, sEst)
		target.Quo(target, scaleInt)
		dT := icbrt(target)
		nextM := new(big.Int).Mul(dT, hundred)
		nextM.Quo(nextM, ninetySix)
		nextM.Add(nextM, big.NewInt(int64(k+6)))
		if nextM.Cmp(mEst) == 0 {
			break
		}
		mEst.Set(nextM)
	}
	if mEst != nil {
		pad := new(big.Int).Rsh(mEst, 40)
		pad.Add(pad, big.NewInt(1024))
		candLo := new(big.Int).Sub(mEst, pad)
		if candLo.Cmp(minLo) < 0 {
			candLo.Set(minLo)
		}
		candHi := new(big.Int).Add(mEst, pad)
		if candHi.Cmp(maxHi) > 0 {
			candHi.Set(maxHi)
		}
		sCandLo, errLo := sHiScaled(x, candLo)
		sCandHi, errHi := sHiScaled(x, candHi)
		if errLo == nil && errHi == nil && !okWithS(candLo, sCandLo) && okWithS(candHi, sCandHi) {
			lo.Set(candLo)
			hi.Set(candHi)
			bracketed = true
		}
	}
	if !bracketed {
		if hi.Cmp(lo) < 0 {
			hi.Set(lo)
		}
		two := big.NewInt(2)
		for lo.Cmp(minLo) > 0 {
			sLo, err := sHiScaled(x, lo)
			if err != nil {
				return nil, err
			}
			if !okWithS(lo, sLo) {
				break
			}
			lo.Quo(lo, two)
			if lo.Cmp(minLo) < 0 {
				lo.Set(minLo)
			}
		}
		sLoInit, err := sHiScaled(x, lo)
		if err != nil {
			return nil, err
		}
		if okWithS(lo, sLoInit) {
			hi.Set(lo)
		} else {
			for {
				sHi, err := sHiScaled(x, hi)
				if err != nil {
					return nil, err
				}
				if okWithS(hi, sHi) {
					break
				}
				if hi.Cmp(maxHi) >= 0 {
					return nil, fmt.Errorf("failed to bracket valid m* up to maxHi=%s for x=%s", maxHi.String(), x.String())
				}
				lo.Set(hi)
				hi.Mul(hi, two)
				if hi.Cmp(maxHi) > 0 {
					hi.Set(maxHi)
				}
			}
		}
	}

	diff := new(big.Int)
	tol := new(big.Int)
	for lo.Cmp(hi) < 0 {
		diff.Sub(hi, lo)
		tol.Rsh(hi, 50)
		if diff.Cmp(tol) <= 0 {
			// Verify hi is sound and return the tight sound upper bound.
			sHi, err := sHiScaled(x, hi)
			if err != nil {
				return nil, err
			}
			if okWithS(hi, sHi) {
				lo.Set(hi)
				break
			}
		}
		mid.Add(lo, hi)
		mid.Quo(mid, big.NewInt(2))
		sMid, err := sHiScaled(x, mid)
		if err != nil {
			return nil, err
		}
		if okWithS(mid, sMid) {
			hi.Set(mid)
		} else {
			lo.Add(mid, big.NewInt(1))
		}
	}

	m := new(big.Int).Set(hi)
	sFinal, err := sHiScaled(x, m)
	if err != nil {
		return nil, err
	}
	if !okWithS(m, sFinal) {
		return nil, fmt.Errorf("m=%s failed okWithS soundness check for x=%s", m.String(), x.String())
	}
	pow10_14 := new(big.Int).Exp(big.NewInt(10), big.NewInt(14), nil)
	if x.Cmp(pow10_14) < 0 {
		xf, _ := new(big.Float).SetInt(x).Float64()
		for {
			sCur, err := sHiScaled(x, m)
			if err != nil {
				return nil, err
			}
			if !okWithS(m, sCur) {
				return nil, fmt.Errorf("m=%s failed okWithS soundness check during small-q refinement for x=%s", m.String(), x.String())
			}
			sVal := scaledToFloat(sCur)
			denom := new(big.Int).Mul(m, four)
			denom.Quo(denom, hundred)
			if denom.Cmp(big.NewInt(1)) < 0 {
				denom = big.NewInt(1)
			}
			qIntBig := new(big.Int).Quo(x, denom)
			qIntBig.Add(qIntBig, big.NewInt(1))
			mf, _ := new(big.Float).SetInt(m).Float64()
			if smallQOK(xf, mf, qIntBig.Int64(), k, sVal, steps) {
				break
			}
			m.Mul(m, big.NewInt(101))
			m.Quo(m, hundred)
			m.Add(m, big.NewInt(1))
		}
	}
	cache[key] = new(big.Int).Set(m)
	return m, nil
}

func smallPrimeData(nMax, p0 int, checkpoints []int) (map[int]float64, float64) {
	isComp := make([]bool, nMax+1)
	limit := int(math.Sqrt(float64(nMax)))
	for i := 2; i <= limit; i++ {
		if !isComp[i] {
			for j := i * i; j <= nMax; j += i {
				isComp[j] = true
			}
		}
	}
	cps := append([]int(nil), checkpoints...)
	sort.Ints(cps)
	ci := 0
	lSum := 0.0
	best := -1.0
	sq := 0.0
	rawOut := make(map[int]float64, len(cps))
	for p := p0 + 1; p <= nMax; p++ {
		for ci < len(cps) && cps[ci] < p {
			rawOut[cps[ci]] = best
			ci++
		}
		if !isComp[p] {
			inv := 1.0 / float64(p)
			lSum += math.Log1p(inv)
			if cand := lSum + inv; cand > best {
				best = cand
			}
			sq += -math.Log1p(-inv * inv)
		}
	}
	for ci < len(cps) {
		rawOut[cps[ci]] = best
		ci++
	}
	infl := 1.0 + 1e-9
	mOut := make(map[int]float64, len(rawOut))
	for b, v := range rawOut {
		mOut[b] = math.Exp(v * infl)
	}
	tVal := math.Exp((sq + 1.0/float64(nMax-1)) * infl)
	return mOut, tVal
}

// lemmaBGeneralCheck runs a finite deterministic sample check (LCG seed) of the
// generalized Lemma B inequalities using exact scaled integer arithmetic
// (common denominator 1000) on sampled (beta, s) pairs; it is a regression
// spot-check, not a universal proof over the continuous domain.
func lemmaBGeneralCheck(trials, k int, seed uint64) error {
	// Simple deterministic LCG so output matches regardless of Go version.
	state := seed
	nextRand := func(n int64) int64 {
		state = state*6364136223846793005 + 1442695040888963407
		return int64((state >> 33) % uint64(n))
	}
	const denom int64 = 1000
	for i := 0; i < trials; i++ {
		beta := nextRand(int64(k*100)) * 10 // beta = beta/1000
		s := 1 + nextRand(3999)             // s = s/1000
		var lamNum int64                    // lam = lamNum / beta (or lamNum / 1000 when beta == 0)
		var nCount int64
		for kk := int64(-10); kk < int64(2*k+15); kk++ {
			if kk == 0 {
				continue
			}
			kScaled := kk * denom
			if beta == 0 {
				absK := kScaled
				if absK < 0 {
					absK = -absK
				}
				if absK < s {
					lamNum += denom
					nCount++
				}
				continue
			}
			left := kScaled - s
			right := kScaled + s
			lo := beta
			if left > lo {
				lo = left
			}
			hi := 2 * beta
			if right < hi {
				hi = right
			}
			if hi > lo || (hi == lo && left < lo && lo < right) {
				lamNum += hi - lo
				nCount++
			}
		}
		if nCount*denom > beta+2*s+denom {
			return fmt.Errorf("lemmaB N bound failed at trial %d", i)
		}
		lamDen := beta
		if beta == 0 {
			lamDen = denom
		}
		if s <= 500 && lamNum > lamDen {
			return fmt.Errorf("lemmaB s<=1/2 bound failed at trial %d", i)
		}
		if lamNum*denom > (2*s+denom)*lamDen {
			return fmt.Errorf("lemmaB 2s+1 bound failed at trial %d", i)
		}
		if beta < denom {
			ub1 := 4 * s
			ub2 := 2*s + denom
			if ub2 < ub1 {
				ub1 = ub2
			}
			if lamNum*denom > ub1*lamDen {
				return fmt.Errorf("lemmaB beta<1 bound failed at trial %d", i)
			}
		} else {
			// lam <= 2s * (1 + (1 + 2s)/beta)  <=>  lamNum * 1000 <= 2*s * (beta + 1000 + 2*s)
			if lamNum*denom > 2*s*(beta+denom+2*s) {
				return fmt.Errorf("lemmaB beta>=1 bound failed at trial %d", i)
			}
		}
	}
	return nil
}

type FirstPair struct {
	X int64  `json:"x"`
	M string `json:"m"`
}

type B0Result struct {
	K     int         `json:"k"`
	B0    int         `json:"b0"`
	Steps int         `json:"steps"`
	First []FirstPair `json:"first"`
	Theta float64     `json:"theta"`
	M     float64     `json:"m"`
	T     float64     `json:"t"`
	C     float64     `json:"c"`
}

type Report struct {
	Tool             string     `json:"tool"`
	Status           string     `json:"status"`
	LemmaBSamplePass bool       `json:"lemma_b_sample_pass"`
	LemmaBTrials     int        `json:"lemma_b_trials"`
	Results          []B0Result `json:"results"`
	Best             *B0Result  `json:"best,omitempty"`
	DurationSeconds  float64    `json:"duration_seconds"`
}

func runSweep(k, steps int, b0s []int, trials int) (Report, error) {
	start := time.Now()
	if err := lemmaBGeneralCheck(trials, k, 7); err != nil {
		return Report{}, err
	}
	maxB := 0
	for _, b := range b0s {
		if b > maxB {
			maxB = b
		}
	}
	mMap, tVal := smallPrimeData(maxB, defaultP0, b0s)
	cache := make(map[string]*big.Int)
	limitX := new(big.Int).Exp(big.NewInt(10), big.NewInt(300), nil)
	two := big.NewInt(2)
	logInfl := 1.0 - 1e-12

	var results []B0Result
	var best *B0Result
	for _, b0 := range b0s {
		x := big.NewInt(int64(b0))
		th := new(big.Rat)
		var first []FirstPair
		for x.Cmp(limitX) <= 0 {
			ms, err := mstarV2(x, k, steps, cache)
			if err != nil {
				return Report{}, err
			}
			r1 := new(big.Rat).SetFrac(ms, x)
			xf, _ := new(big.Float).SetInt(x).Float64()
			r2 := new(big.Rat).SetFloat64(2.0 / (math.Log(xf) * logInfl))
			if r2 != nil && r2.Cmp(r1) < 0 {
				th.Add(th, r2)
			} else {
				th.Add(th, r1)
			}
			if len(first) < 2 {
				first = append(first, FirstPair{X: x.Int64(), M: ms.String()})
			}
			x.Mul(x, two)
		}
		thF, _ := th.Float64()
		thF = thF*(1.0+1e-12) + 1e-70
		mVal := mMap[b0]
		mEff := mVal
		if mEff < 2.0 {
			mEff = 2.0
		}
		cVal := benkoskiRatio * math.Exp(thF+2.01/float64(b0)+1e-9) * mEff * tVal
		row := B0Result{
			K:     k,
			B0:    b0,
			Steps: steps,
			First: first,
			Theta: thF,
			M:     mVal,
			T:     tVal,
			C:     cVal,
		}
		results = append(results, row)
		if best == nil || row.C < best.C {
			rCopy := row
			best = &rCopy
		}
	}
	return Report{
		Tool:             "bohr-layercake-cert",
		Status:           "ok",
		LemmaBSamplePass: true,
		LemmaBTrials:     trials,
		Results:          results,
		Best:             best,
		DurationSeconds:  time.Since(start).Seconds(),
	}, nil
}

func parseIntList(raw string, minVal, maxVal int) ([]int, error) {
	parts := strings.Split(raw, ",")
	out := make([]int, 0, len(parts))
	for _, p := range parts {
		s := strings.TrimSpace(p)
		if s == "" {
			return nil, fmt.Errorf("empty entry in list %q", raw)
		}
		v, err := strconv.Atoi(s)
		if err != nil || v < minVal || v > maxVal {
			return nil, fmt.Errorf("value %q out of range [%d, %d]", s, minVal, maxVal)
		}
		out = append(out, v)
	}
	if len(out) == 0 {
		return nil, fmt.Errorf("list cannot be empty")
	}
	return out, nil
}

func run(args []string, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("bohr-layercake-cert", flag.ContinueOnError)
	fs.SetOutput(stderr)
	kFlag := fs.Int("k", defaultK, "Dirichlet denominator parameter K (1..1000)")
	sweepK := fs.String("sweep-k", "", "Comma-separated list of K values to sweep")
	stepsFlag := fs.Int("steps", defaultSteps, "Lower-Riemann grid steps per beta box (2..10000)")
	b0Flag := fs.String("b0", "500000,1000000,2000000,3000000,4000000", "Comma-separated B0 checkpoints")
	trialsFlag := fs.Int("lemma-b-trials", 10000, "Deterministic rational Lemma B trials (1..100000)")
	format := fs.String("format", "json", "Output format: json or markdown")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if fs.NArg() != 0 {
		fmt.Fprintf(stderr, "unexpected positional arguments: %s\n", safefile.EscapeTerminalText(strings.Join(fs.Args(), " ")))
		return 2
	}
	if *format != "json" && *format != "markdown" {
		fmt.Fprintf(stderr, "invalid -format %q (expected json or markdown)\n", safefile.EscapeTerminalText(*format))
		return 2
	}
	if *stepsFlag < 2 || *stepsFlag > maxSteps {
		fmt.Fprintf(stderr, "-steps must be in [2, %d]\n", maxSteps)
		return 2
	}
	if *trialsFlag < 1 || *trialsFlag > 100000 {
		fmt.Fprintf(stderr, "-lemma-b-trials must be in [1, 100000]\n")
		return 2
	}
	b0s, err := parseIntList(*b0Flag, 500000, maxB0)
	if err != nil {
		fmt.Fprintf(stderr, "invalid -b0: %s\n", safefile.EscapeTerminalText(err.Error()))
		return 2
	}
	var ks []int
	if strings.TrimSpace(*sweepK) != "" {
		ks, err = parseIntList(*sweepK, 1, maxK)
		if err != nil {
			fmt.Fprintf(stderr, "invalid -sweep-k: %s\n", safefile.EscapeTerminalText(err.Error()))
			return 2
		}
	} else {
		if *kFlag < 1 || *kFlag > maxK {
			fmt.Fprintf(stderr, "-k must be in [1, %d]\n", maxK)
			return 2
		}
		ks = []int{*kFlag}
	}

	start := time.Now()
	combined := Report{
		Tool:             "bohr-layercake-cert",
		Status:           "ok",
		LemmaBSamplePass: true,
		LemmaBTrials:     *trialsFlag,
	}
	for _, k := range ks {
		rep, err := runSweep(k, *stepsFlag, b0s, *trialsFlag)
		if err != nil {
			fmt.Fprintf(stderr, "error at K=%d: %s\n", k, safefile.EscapeTerminalText(err.Error()))
			return 1
		}
		combined.Results = append(combined.Results, rep.Results...)
		for _, r := range rep.Results {
			if combined.Best == nil || r.C < combined.Best.C {
				rc := r
				combined.Best = &rc
			}
		}
	}
	combined.DurationSeconds = time.Since(start).Seconds()

	if *format == "markdown" {
		for _, r := range combined.Results {
			if _, err := fmt.Fprintf(stdout, "- K=%d B0=%d steps=%d theta=%.6f M=%.5f C=%.4f\n",
				r.K, r.B0, r.Steps, r.Theta, r.M, r.C); err != nil {
				return 1
			}
		}
		if combined.Best != nil {
			if _, err := fmt.Fprintf(stdout, "- best: K=%d B0=%d C=%.6f (%.3fs)\n",
				combined.Best.K, combined.Best.B0, combined.Best.C, combined.DurationSeconds); err != nil {
				return 1
			}
		}
		return 0
	}

	enc := json.NewEncoder(stdout)
	enc.SetIndent("", "  ")
	if err := enc.Encode(combined); err != nil {
		fmt.Fprintf(stderr, "encode json: %v\n", err)
		return 1
	}
	return 0
}

func main() {
	os.Exit(run(os.Args[1:], os.Stdout, os.Stderr))
}
