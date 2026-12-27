package main

import (
	"math/big"
	"testing"
)

func frac(a, b int64) *big.Rat { return new(big.Rat).SetFrac64(a, b) }
func TestNonnegativeAndWitness(t *testing.T) {
	cases := []struct {
		p   upoly
		ok  bool
		why string
	}{
		{nil, true, "ZERO"}, {upoly{rat(2)}, true, "POSITIVE_CONST"}, {upoly{rat(-2)}, false, "NEGATIVE_LEADING_COEFF"}, {upoly{rat(1), rat(1)}, false, "ODD_DEGREE"}, {upoly{rat(1), rat(0), rat(-1)}, false, "NEGATIVE_LEADING_COEFF"},
		{upoly{rat(0), rat(0), rat(1)}, true, "NONNEG_CERTIFIED"}, {upoly{frac(2, 10000), frac(-3, 100), rat(1)}, false, "ODD_MULTIPLICITY_REAL_ROOT"}, {upoly{rat(0), rat(-1), rat(1)}, false, "ODD_MULTIPLICITY_REAL_ROOT"},
	}
	for _, c := range cases {
		ok, why := upolyIsGloballyNonneg(c.p)
		if ok != c.ok || why != c.why {
			t.Fatalf("%v: got %v %s", c.p, ok, why)
		}
		w := findNegativeRational(c.p)
		if !ok && (w == nil || upolyEval(c.p, w).Sign() >= 0) {
			t.Fatalf("invalid witness %v", w)
		}
		if ok && w != nil {
			t.Fatalf("unexpected witness %v", w)
		}
	}
}

func TestRootsAndDecomposition(t *testing.T) {
	a := upoly{rat(-1), rat(1)}
	b := upoly{rat(2), rat(1)}
	p := upolyMul(upolyMul(a, a), upolyMul(upolyMul(b, b), b))
	d := upolySquareFreeDecomp(p)
	if len(d) != 2 || upolyDeg(d[2]) != 1 || upolyDeg(d[3]) != 1 {
		t.Fatal(d)
	}
	if sturmRealRootCount(p) != 2 {
		t.Fatal("root count")
	}
	if sturmRootsInHalfOpen(p, rat(-2), rat(1)) != 1 {
		t.Fatal("half-open endpoints")
	}
}
