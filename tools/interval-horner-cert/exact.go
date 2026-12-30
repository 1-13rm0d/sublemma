package main

import (
	"fmt"
	"math/big"
	"reflect"
	"strings"
)

const (
	exactBitLimit = min(maxTaylorRatBits, maxPolyaRatBits)
	modeTaylor    = "taylor_positivity"
	modePolya     = "polya_bernstein"
)

func (s Spec) hasField(tag string) bool {
	for k := range s.present {
		if strings.EqualFold(k, tag) {
			return true
		}
	}
	return false
}

// Preserve presence even for explicitly empty/zero JSON fields. Also check
// nonzero fields of programmatically built specs.
func checkFields(s Spec) error {
	v := reflect.ValueOf(s)
	for i := 0; i < v.NumField(); i++ {
		k, _, _ := strings.Cut(v.Type().Field(i).Tag.Get("json"), ",")
		if k == "" || k == "mode" || k == "id" || (!s.hasField(k) && v.Field(i).IsZero()) {
			continue
		}
		allowed := false
		switch {
		case strings.HasPrefix(k, "polya_"):
			allowed = s.Mode == modePolya
		case strings.HasPrefix(k, "taylor_") || k == "max_boxes":
			allowed = s.Mode == modeTaylor
		case k == "max_depth":
			allowed = s.Mode == "" || s.Mode == modeTaylor
		case k == "relation":
			allowed = s.Mode != ""
		case k == "coeffs":
			allowed = s.Mode == modePolya || s.Mode == modeBernsteinPositivity
		case k == "degree" || k == "bernstein_domain" || k == "subintervals":
			allowed = s.Mode == modeBernsteinPositivity
		default:
			allowed = s.Mode == ""
		}
		if !allowed {
			return fmt.Errorf("field %s incompatible with mode %q", k, s.Mode)
		}
	}
	if s.Mode == "" && (s.HornerCoeffs != nil && s.Terms != nil || s.Terms != nil && s.hasField("seed")) {
		return fmt.Errorf("mixed horner and terms fields")
	}
	return nil
}

// Only unwind known arithmetic/validation failures at the certificate boundary.
// No partial result survives an exceeded bit budget.
type rejection string

func require(ok bool, msg string) {
	if !ok {
		panic(rejection(msg))
	}
}

func verifyExact(s Spec) (result CertResult, err error) {
	defer func() {
		if x := recover(); x != nil {
			if reason, ok := x.(rejection); ok {
				result = CertResult{}
				err = fmt.Errorf("%s", reason)
			} else {
				panic(x)
			}
		}
	}()
	if err = checkFields(s); err != nil {
		return
	}
	if s.ID == "" {
		s.ID = "interval-horner-cert"
	}
	if s.Relation == "" && !s.hasField("relation") {
		s.Relation = ">"
	}
	require(problemIDRE.MatchString(s.ID) && (s.Relation == ">" || s.Relation == ">="), "invalid id or relation")
	result = CertResult{ID: s.ID, Mode: s.Mode, Relation: s.Relation, Target: "0"}
	switch s.Mode {
	case modeTaylor:
		verifyTaylor(s, &result)
	case modePolya:
		verifyPolya(s, &result)
	default:
		panic(rejection("invalid mode"))
	}
	return
}

func accepts(x *big.Rat, rel string) bool { return x.Sign() > 0 || rel == ">=" && x.Sign() == 0 }

func bounded(p *int, def, low, high int) int {
	if p == nil {
		return def
	}
	require(*p >= low && *p <= high, "integer outside allowed range")
	return *p
}

func rational(s string) *big.Rat {
	x, e := parseStrictExactRat(s, "rational")
	require(e == nil, "invalid or oversized rational")
	return x
}

func checked(x *big.Rat) *big.Rat {
	require(x.Num().BitLen() <= exactBitLimit && x.Denom().BitLen() <= exactBitLimit, "rational bit cap exceeded")
	return x
}

func integer(n int) *big.Rat { return big.NewRat(int64(n), 1) }

func plus(a, b *big.Rat) *big.Rat { return checked(new(big.Rat).Add(a, b)) }

func minus(a, b *big.Rat) *big.Rat { return checked(new(big.Rat).Sub(a, b)) }

func times(a, b *big.Rat) *big.Rat { return checked(new(big.Rat).Mul(a, b)) }

func quotient(a, b *big.Rat) *big.Rat {
	require(b.Sign() != 0, "DIV_CONTAINS_ZERO")
	return checked(new(big.Rat).Quo(a, b))
}

func absRat(a *big.Rat) *big.Rat { return new(big.Rat).Abs(a) }

func power(a *big.Rat, n int) *big.Rat {
	require(n >= 0, "negative power")
	x, e := ratPowExact(a, n)
	require(e == nil, "power bit cap exceeded")
	return x
}
