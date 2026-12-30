package main

import (
	"errors"
	"fmt"
	"math/big"
	"strings"
)

const (
	modeBernsteinPositivity  = "bernstein_positivity"
	maxBernsteinDegree       = 64
	maxBernsteinSubintervals = 256
	maxBernsteinWork         = 500_000
	maxBernsteinRatBits      = 4096
)

// BernsteinDomainSpec defines the closed exact rational interval [Lower, Upper].
type BernsteinDomainSpec struct {
	Lower string `json:"lower"`
	Upper string `json:"upper"`
}

// BernsteinSubintervalSpec defines one subinterval of a Bernstein partition.
type BernsteinSubintervalSpec struct {
	Lower           string   `json:"lower"`
	Upper           string   `json:"upper"`
	BernsteinCoeffs []string `json:"bernstein_coeffs,omitempty"`
}

// BernsteinSubintervalResult records exact Bernstein basis verification on one subinterval.
type BernsteinSubintervalResult struct {
	Index             int      `json:"index"`
	Lower             string   `json:"lower"`
	Upper             string   `json:"upper"`
	BernsteinCoeffs   []string `json:"bernstein_coeffs"`
	MinBernsteinCoeff string   `json:"min_bernstein_coeff"`
	OK                bool     `json:"ok"`
	Reason            string   `json:"reason,omitempty"`
}

func checkBernsteinRatBits(r *big.Rat, label string) (*big.Rat, error) {
	if r == nil {
		return nil, fmt.Errorf("%s is nil", label)
	}
	if r.Num().BitLen() > maxBernsteinRatBits || r.Denom().BitLen() > maxBernsteinRatBits {
		return nil, fmt.Errorf("%s exceeds %d-bit exact rational cap", label, maxBernsteinRatBits)
	}
	return r, nil
}

func parseStrictExactRat(s, field string) (*big.Rat, error) {
	if len(s) == 0 || len(s) > 2*(maxBernsteinRatBits+4) {
		return nil, fmt.Errorf("%s: invalid exact rational %q", field, s)
	}
	parts := strings.Split(s, "/")
	if len(parts) > 2 {
		return nil, fmt.Errorf("%s: invalid exact rational %q", field, s)
	}
	if !decimalRE.MatchString(parts[0]) {
		return nil, fmt.Errorf("%s: invalid numerator in %q", field, s)
	}
	num, ok := new(big.Int).SetString(parts[0], 10)
	if !ok {
		return nil, fmt.Errorf("%s: invalid numerator in %q", field, s)
	}
	den := big.NewInt(1)
	if len(parts) == 2 {
		if !decimalRE.MatchString(parts[1]) {
			return nil, fmt.Errorf("%s: invalid denominator in %q", field, s)
		}
		var ok2 bool
		den, ok2 = new(big.Int).SetString(parts[1], 10)
		if !ok2 || den.Sign() <= 0 {
			return nil, fmt.Errorf("%s: denominator must be positive in %q", field, s)
		}
	}
	if num.BitLen() > maxBernsteinRatBits || den.BitLen() > maxBernsteinRatBits {
		return nil, fmt.Errorf("%s: rational %q exceeds %d-bit cap", field, s, maxBernsteinRatBits)
	}
	r := new(big.Rat).SetFrac(num, den)
	return checkBernsteinRatBits(r, field)
}

func ratPowExact(base *big.Rat, exp int) (*big.Rat, error) {
	res := big.NewRat(1, 1)
	cur := new(big.Rat).Set(base)
	for e := exp; e > 0; e >>= 1 {
		if e&1 == 1 {
			if _, err := checkBernsteinRatBits(res.Mul(res, cur), "Bernstein power"); err != nil {
				return nil, err
			}
		}
		if e > 1 {
			if _, err := checkBernsteinRatBits(cur.Mul(cur, cur), "Bernstein power square"); err != nil {
				return nil, err
			}
		}
	}
	return res, nil
}

// Check the product before adding, even when cancellation would hide overflow.
// dst may alias x or y, but must not alias z.
func bernsteinMulAdd(dst, x, y, z *big.Rat) error {
	if _, err := checkBernsteinRatBits(dst.Mul(x, y), "Bernstein product"); err != nil {
		return err
	}
	_, err := checkBernsteinRatBits(dst.Add(dst, z), "Bernstein sum")
	return err
}

func powerToBernstein(p []*big.Rat, l, width *big.Rat) ([]*big.Rat, error) {
	d := len(p) - 1
	a := make([]big.Rat, d+1)
	a[0].Set(p[d])
	var term big.Rat
	for i := d - 1; i >= 0; i-- {
		for j := d - i; j > 0; j-- {
			if _, err := checkBernsteinRatBits(term.Mul(width, &a[j-1]), "affine product"); err != nil {
				return nil, err
			}
			if err := bernsteinMulAdd(&a[j], &a[j], l, &term); err != nil {
				return nil, err
			}
		}
		if err := bernsteinMulAdd(&a[0], &a[0], l, p[i]); err != nil {
			return nil, err
		}
	}
	b := make([]*big.Rat, d+1)
	for k := range b {
		b[k] = new(big.Rat)
		for j := 0; j <= k; j++ {
			ratio := new(big.Rat).SetFrac(
				new(big.Int).Binomial(int64(k), int64(j)),
				new(big.Int).Binomial(int64(d), int64(j)),
			)
			if err := bernsteinMulAdd(&term, &a[j], ratio, b[k]); err != nil {
				return nil, err
			}
			b[k].Set(&term)
		}
	}
	return b, nil
}

// Agreement at d+1 distinct nodes determines a polynomial of degree at most d.
// Uses O(d) Horner evaluation per node for both power and Bernstein forms (O(d^2) total).
func crossCheckBernstein(p, b []*big.Rat, l, width *big.Rat) error {
	d := len(p) - 1
	scaled := make([]*big.Rat, d+1)
	for k := 0; k <= d; k++ {
		binom := new(big.Rat).SetInt(new(big.Int).Binomial(int64(d), int64(k)))
		var err error
		scaled[k], err = checkBernsteinRatBits(new(big.Rat).Mul(b[k], binom), "scaled Bernstein coefficient")
		if err != nil {
			return err
		}
	}
	var x, value, bernVal big.Rat
	for m := 0; m <= d; m++ {
		t := big.NewRat(int64(m), int64(max(1, d)))
		if err := bernsteinMulAdd(&x, width, t, l); err != nil {
			return err
		}
		value.Set(p[d])
		for j := d - 1; j >= 0; j-- {
			if err := bernsteinMulAdd(&value, &value, &x, p[j]); err != nil {
				return err
			}
		}
		switch {
		case m == 0:
			bernVal.Set(b[0])
		case m == d:
			bernVal.Set(b[d])
		default:
			u := big.NewRat(int64(d-m), int64(d))
			s := big.NewRat(int64(m), int64(d-m))
			bernVal.Set(scaled[d])
			for k := d - 1; k >= 0; k-- {
				if err := bernsteinMulAdd(&bernVal, &bernVal, s, scaled[k]); err != nil {
					return err
				}
			}
			ud, err := ratPowExact(u, d)
			if err != nil {
				return err
			}
			if _, err := checkBernsteinRatBits(bernVal.Mul(&bernVal, ud), "Bernstein evaluation"); err != nil {
				return err
			}
		}
		if value.Cmp(&bernVal) != 0 {
			return fmt.Errorf("Bernstein cross-check failed at t=%s", t.RatString())
		}
	}
	return nil
}

// VerifyBernstein validates and verifies an exact-rational Bernstein positivity certificate.
func VerifyBernstein(s Spec) (CertResult, error) {
	if err := checkFields(s); err != nil {
		return CertResult{}, err
	}
	if s.Scale != "" || s.Domain.Q != nil || s.Domain.R != nil || s.Domain.H != nil ||
		s.HornerCoeffs != nil || s.Seed != "" || s.Terms != nil || s.Sense != "" ||
		s.Strict || s.Target != "" || s.KDeg != 0 || s.MinKDeg != 0 || s.MaxDepth != 0 ||
		s.MaxLeaves != 0 || s.MaxLeavesPerChunk != 0 || s.MaxChunksPerBand != 0 ||
		s.Namespace != "" || s.Theorem != "" {
		return CertResult{}, errors.New("bernstein_positivity mode does not accept horner/terms/lean fields")
	}
	id := s.ID
	if id == "" {
		id = "interval-horner-cert"
	}
	if !problemIDRE.MatchString(id) {
		return CertResult{}, fmt.Errorf("invalid id %q", id)
	}
	if s.Relation != ">" && s.Relation != ">=" {
		return CertResult{}, fmt.Errorf("relation must be > or >=, got %q", s.Relation)
	}
	if len(s.Coeffs) == 0 || len(s.Coeffs) > maxBernsteinDegree+1 {
		return CertResult{}, fmt.Errorf("coeffs must have 1 to %d entries", maxBernsteinDegree+1)
	}
	powerCoeffs := make([]*big.Rat, len(s.Coeffs))
	for i, raw := range s.Coeffs {
		r, err := parseStrictExactRat(raw, fmt.Sprintf("coeffs[%d]", i))
		if err != nil {
			return CertResult{}, err
		}
		powerCoeffs[i] = r
	}
	d := len(powerCoeffs) - 1
	if d > 0 && powerCoeffs[d].Sign() == 0 {
		return CertResult{}, errors.New("leading coefficient must be nonzero")
	}
	if s.Degree != nil {
		if *s.Degree < 0 || *s.Degree > maxBernsteinDegree || *s.Degree != d {
			return CertResult{}, fmt.Errorf("degree must equal len(coeffs)-1 (%d)", d)
		}
	}
	if s.BernsteinDomain == nil {
		return CertResult{}, errors.New("bernstein_domain is required")
	}
	domLower, err := parseStrictExactRat(s.BernsteinDomain.Lower, "bernstein_domain.lower")
	if err != nil {
		return CertResult{}, err
	}
	domUpper, err := parseStrictExactRat(s.BernsteinDomain.Upper, "bernstein_domain.upper")
	if err != nil {
		return CertResult{}, err
	}
	if domLower.Cmp(domUpper) >= 0 {
		return CertResult{}, errors.New("bernstein_domain.lower must be less than upper")
	}
	if len(s.Subintervals) == 0 || len(s.Subintervals) > maxBernsteinSubintervals {
		return CertResult{}, fmt.Errorf("subintervals must have 1 to %d entries", maxBernsteinSubintervals)
	}
	if int64(len(s.Subintervals))*int64(d+1)*int64(d+1) > maxBernsteinWork {
		return CertResult{}, fmt.Errorf("combined Bernstein workload len(subintervals)*(degree+1)^2 exceeds %d", maxBernsteinWork)
	}

	type parsedSub struct {
		lower, upper *big.Rat
		expected     []*big.Rat
	}
	subs := make([]parsedSub, len(s.Subintervals))
	next := domLower
	for i, raw := range s.Subintervals {
		lo, err := parseStrictExactRat(raw.Lower, fmt.Sprintf("subintervals[%d].lower", i))
		if err != nil {
			return CertResult{}, err
		}
		hi, err := parseStrictExactRat(raw.Upper, fmt.Sprintf("subintervals[%d].upper", i))
		if err != nil {
			return CertResult{}, err
		}
		if lo.Cmp(hi) >= 0 {
			return CertResult{}, fmt.Errorf("subintervals[%d].lower must be less than upper", i)
		}
		if lo.Cmp(next) != 0 {
			return CertResult{}, fmt.Errorf("coverage mismatch at subintervals[%d].lower: expected %s", i, next.RatString())
		}
		next = hi
		var exp []*big.Rat
		if raw.BernsteinCoeffs != nil {
			if len(raw.BernsteinCoeffs) != d+1 {
				return CertResult{}, fmt.Errorf("subintervals[%d].bernstein_coeffs must have %d entries", i, d+1)
			}
			exp = make([]*big.Rat, len(raw.BernsteinCoeffs))
			for k, cv := range raw.BernsteinCoeffs {
				r, err := parseStrictExactRat(cv, fmt.Sprintf("subintervals[%d].bernstein_coeffs[%d]", i, k))
				if err != nil {
					return CertResult{}, err
				}
				exp[k] = r
			}
		}
		subs[i] = parsedSub{lower: lo, upper: hi, expected: exp}
	}
	if next.Cmp(domUpper) != 0 {
		return CertResult{}, errors.New("coverage mismatch at bernstein_domain.upper")
	}

	computed := make([][]*big.Rat, len(subs))
	for i, sub := range subs {
		width, err := checkBernsteinRatBits(new(big.Rat).Sub(sub.upper, sub.lower), "interval width")
		if err == nil {
			computed[i], err = powerToBernstein(powerCoeffs, sub.lower, width)
		}
		if err == nil {
			err = crossCheckBernstein(powerCoeffs, computed[i], sub.lower, width)
		}
		if err != nil {
			return CertResult{}, fmt.Errorf("subintervals[%d]: %w", i, err)
		}
		for k, v := range sub.expected {
			if v.Cmp(computed[i][k]) != 0 {
				return CertResult{}, fmt.Errorf("subintervals[%d].bernstein_coeffs[%d] mismatch", i, k)
			}
		}
	}

	deg := d
	res := CertResult{
		OK:          true,
		ID:          id,
		Mode:        modeBernsteinPositivity,
		Relation:    s.Relation,
		Target:      "0",
		Degree:      &deg,
		DomainLower: domLower.RatString(),
		DomainUpper: domUpper.RatString(),
		CoverageOK:  true,
	}
	globalMin := computed[0][0]
	for i, b := range computed {
		sub := subs[i]
		row := BernsteinSubintervalResult{
			Index: i,
			Lower: sub.lower.RatString(),
			Upper: sub.upper.RatString(),
		}
		minimum := b[0]
		for _, v := range b {
			row.BernsteinCoeffs = append(row.BernsteinCoeffs, v.RatString())
			if v.Cmp(minimum) < 0 {
				minimum = v
			}
		}
		if minimum.Cmp(globalMin) < 0 {
			globalMin = minimum
		}
		row.MinBernsteinCoeff = minimum.RatString()
		row.OK = minimum.Sign() > 0 || (s.Relation == ">=" && minimum.Sign() == 0)
		if row.OK {
			res.VerifiedCount++
		} else {
			row.Reason = fmt.Sprintf("minimum coefficient does not satisfy %s 0", s.Relation)
			res.OK = false
			res.Reason = "Bernstein coefficients do not establish the requested relation"
		}
		res.BernsteinSubintervals = append(res.BernsteinSubintervals, row)
	}
	res.MinBernsteinCoeff = globalMin.RatString()
	return res, nil
}
