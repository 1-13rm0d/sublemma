package main

import (
	"math/big"
	"testing"

	"github.com/1-13rm0d/sublemma/tools/internal/leancore"
)

func TestEmitLean(t *testing.T) {
	vc := VerifiedCert{}
	if _, err := vc.EmitLean(); err == nil {
		t.Fatal("refuted certificate emitted")
	}
	zero, half, one, two := big.NewRat(0, 1), big.NewRat(1, 2), big.NewRat(1, 1), big.NewRat(2, 1)
	vc = VerifiedCert{
		Result:  Result{OK: true, Mode: "schur_split", Namespace: "ExampleCert", Theorem: "verified"},
		Q:       [][]*big.Rat{{two, one}, {one, half}},
		Factors: []Factor{{D: two, V: []*big.Rat{one, half}}},
		Alpha:   []*big.Rat{one, zero}, Beta: []*big.Rat{zero, one},
		A: []*big.Rat{two, one}, B: []*big.Rat{one, half},
		R: []*big.Rat{half, two, two}, F: []*big.Rat{half, two, two, zero, one}, UTilde: []*big.Rat{zero, zero, zero, zero, one},
	}
	src, err := vc.EmitLean()
	if err != nil {
		t.Fatal(err)
	}
	leancore.Verify(t, "Split.lean", src)
	g := leancore.NewTamperGroup(src)
	g.AssertRejected(t, "[[8, 4]", "[[9, 4]")
	g.AssertRejected(t, "(2, [2, 1])", "(0, [2, 1])")
	g.AssertRejected(t, "[(2, [2, 1])]", "[(2, [2, 1]), (0, [0, 0])]")
	g.AssertRejected(t, "alpha : List Int := [4, 0]", "alpha : List Int := [5, 0]")
	g.AssertRejected(t, "(2, [2, 1])", "(2, [2, 3])")
	g.AssertRejected(t, "r : List Int := [2, 8, 8]", "r : List Int := [2, 7, 8]")
	g.AssertRejected(t, "[0, 0, 0, 0, 4]", "[0, 0, 0, 0, 3]")
	vc.Result.Mode = "quadratic"
	vc.Alpha, vc.A = []*big.Rat{zero, zero}, []*big.Rat{zero, zero}
	vc.F, vc.R, vc.UTilde = []*big.Rat{half}, []*big.Rat{half}, nil
	src, err = vc.EmitLean()
	if err != nil {
		t.Fatal(err)
	}
	leancore.Verify(t, "Quadratic.lean", src)
}

func TestEmitConstant(t *testing.T) {
	vc := VerifiedCert{Result: Result{Mode: "quadratic", OK: true, Namespace: "Sublemma.Cert.LDLTSOS", Theorem: "certified_sos"}, F: []*big.Rat{big.NewRat(1, 2)}}
	vc.UTilde = vc.F
	src, err := vc.EmitLean()
	if err != nil {
		t.Fatal(err)
	}
	leancore.Verify(t, "Constant.lean", src)
	leancore.NewTamperGroup(src).AssertRejected(t, "f : List Int := [1]\ndef r : List Int := []\ndef uTilde : List Int := [1]", "f : List Int := [-1]\ndef r : List Int := []\ndef uTilde : List Int := [-1]")
}

func TestEmitLimits(t *testing.T) {
	vc := VerifiedCert{Result: Result{OK: true}}
	for _, bits := range []uint{maxScaleBits, maxScaleBits - 1} {
		x := new(big.Rat).SetFrac(big.NewInt(1), new(big.Int).Lsh(big.NewInt(1), bits))
		vc.F = []*big.Rat{x}
		if bits < maxScaleBits {
			vc.F = make([]*big.Rat, 1000)
			for i := range vc.F {
				vc.F[i] = x
			}
		}
		if _, err := vc.EmitLean(); err == nil {
			t.Fatal("oversized certificate emitted")
		}
	}
}
