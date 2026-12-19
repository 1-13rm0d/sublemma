package main

import (
	"math/big"
	"testing"
)

func TestPhiSmallAnd15015(t *testing.T) {
	p3, err := phi(3)
	if err != nil {
		t.Fatalf("phi(3): %v", err)
	}
	want3 := []int64{1, 1, 1}
	if len(p3) != len(want3) || p3[0] != 1 || p3[1] != 1 || p3[2] != 1 {
		t.Fatalf("phi(3) = %v, want %v", p3, want3)
	}

	p15015, err := phi(15015)
	if err != nil {
		t.Fatalf("phi(15015): %v", err)
	}
	if len(p15015) != 5761 {
		t.Fatalf("deg Phi_15015 = %d, want 5760", len(p15015)-1)
	}
	var maxAbs int64
	var sumAll, sumAlt int64
	for i, c := range p15015 {
		if c != p15015[len(p15015)-1-i] {
			t.Fatalf("reciprocity failed at %d", i)
		}
		if c < 0 {
			if -c > maxAbs {
				maxAbs = -c
			}
		} else if c > maxAbs {
			maxAbs = c
		}
		sumAll += c
		if i%2 == 0 {
			sumAlt += c
		} else {
			sumAlt -= c
		}
	}
	if maxAbs != 23 {
		t.Fatalf("max |coeff| Phi_15015 = %d, want 23", maxAbs)
	}
	if sumAll != 1 || sumAlt != 1 {
		t.Fatalf("Phi_15015(1)=%d, Phi_15015(-1)=%d, want 1, 1", sumAll, sumAlt)
	}

	// Verify the two negative candidates that reach big.Int in [3, 2^29) are nonresidues mod 223.
	for _, tc := range []struct {
		x    int64
		want int64
	}{
		{-62440041, 204},
		{-487829113, 193},
	} {
		got := evalMod(p15015, tc.x, 223)
		if got != tc.want {
			t.Fatalf("Phi_15015(%d) mod 223 = %d, want %d", tc.x, got, tc.want)
		}
		if isQR(got, 223) {
			t.Fatalf("expected %d to be a quadratic nonresidue mod 223", got)
		}
	}
}

func TestPhiRejectsInvalidInputs(t *testing.T) {
	for _, d := range []int{-3, 0, 1, 2, 4, 9, 25, 45} {
		if _, err := phi(d); err == nil {
			t.Errorf("phi(%d) succeeded, expected error", d)
		}
	}
}

func TestIsQR(t *testing.T) {
	if !isQR(0, 7) || !isQR(1, 7) || !isQR(2, 7) || !isQR(4, 7) {
		t.Fatal("expected 0,1,2,4 to be QR mod 7")
	}
	if isQR(3, 7) || isQR(5, 7) || isQR(6, 7) || isQR(-1, 7) {
		t.Fatal("expected 3,5,6,-1 to be non-QR mod 7")
	}
}

func TestSweepDetectsNagellLjunggrenSquare(t *testing.T) {
	// Phi_5(3) = 1 + 3 + 9 + 27 + 81 = 121 = 11^2 MUST be detected as a survivor.
	res, err := sweep(5, 10)
	if err != nil {
		t.Fatalf("sweep(5, 10): %v", err)
	}
	if len(res.Survivors) != 1 || res.Survivors[0] != 3 {
		t.Fatalf("sweep(5, 10) survivors = %v, want [3]", res.Survivors)
	}
}

func TestSweepCleanSmall(t *testing.T) {
	// For d=15, no signed odd 3 <= |x| < 1024 yields a square.
	res, err := sweep(15, 10)
	if err != nil {
		t.Fatalf("sweep(15, 10): %v", err)
	}
	if len(res.Survivors) != 0 {
		t.Fatalf("sweep(15, 10) survivors = %v, want none", res.Survivors)
	}
	if !isPerfectSquare(big.NewInt(121)) || isPerfectSquare(big.NewInt(-121)) || isPerfectSquare(big.NewInt(122)) {
		t.Fatal("isPerfectSquare sanity failed")
	}
}
