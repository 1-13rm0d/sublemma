package ratinterval

import (
	"math/big"
	"sync"
	"testing"
)

func mustLn(t *testing.T, x *big.Rat, p int) Interval {
	t.Helper()
	v, err := Ln(x, p)
	if err != nil {
		t.Fatal(err)
	}
	return v
}

func equal(a, b Interval) bool {
	return a.Lo().Cmp(b.Lo()) == 0 && a.Hi().Cmp(b.Hi()) == 0
}

func TestLn(t *testing.T) {
	one := mustLn(t, big.NewRat(1, 1), 64)
	if one.Lo().Sign() != 0 || one.Hi().Sign() != 0 || one.Width().Sign() != 0 {
		t.Fatal("ln(1) must be exactly zero")
	}
	two := mustLn(t, big.NewRat(2, 1), 64)
	if two.Lo().Cmp(big.NewRat(693147, 1000000)) <= 0 || two.Hi().Cmp(big.NewRat(693148, 1000000)) >= 0 {
		t.Fatal("ln(2) outside expected range")
	}
	half := mustLn(t, big.NewRat(1, 2), 64)
	lo, hi := half.Bounds()
	if lo.Cmp(hi) >= 0 || hi.Sign() >= 0 || new(big.Rat).Neg(hi).Cmp(two.Lo()) != 0 || new(big.Rat).Neg(lo).Cmp(two.Hi()) != 0 {
		t.Fatal("ln(1/2) must reverse and negate ln(2) bounds")
	}
	// A negative exponent with a nonzero reduced logarithm.
	threeQuarters := mustLn(t, big.NewRat(3, 4), 64)
	if threeQuarters.Lo().Cmp(big.NewRat(-288, 1000)) <= 0 || threeQuarters.Hi().Cmp(big.NewRat(-287, 1000)) >= 0 {
		t.Fatal("ln(3/4) outside expected range")
	}
}

func TestFrontier100(t *testing.T) {
	two := mustLn(t, big.NewRat(2, 1), 64)
	ratio := mustLn(t, big.NewRat(8, 7), 64)
	if ratio.Lo().Sign() <= 0 {
		t.Fatal("expected positive ln(8/7)")
	}
	lo := new(big.Rat).Quo(two.Lo(), ratio.Hi())
	hi := new(big.Rat).Quo(two.Hi(), ratio.Lo())
	if lo.Cmp(big.NewRat(5190, 1000)) <= 0 || hi.Cmp(big.NewRat(5192, 1000)) >= 0 {
		t.Fatalf("unexpected threshold [%s, %s]", lo, hi)
	}
}

func TestWidthAndCacheParity(t *testing.T) {
	cache := NewLnCache()
	large := new(big.Rat).SetInt(new(big.Int).Lsh(big.NewInt(1), 100))
	for _, p := range []int{1, 16, 64, 128, 256} {
		limit := new(big.Rat).SetFrac(big.NewInt(1), new(big.Int).Lsh(big.NewInt(1), uint(p)))
		for _, x := range []*big.Rat{big.NewRat(1, 2), big.NewRat(2, 3), big.NewRat(8, 7), big.NewRat(2, 1), big.NewRat(19, 5), large, new(big.Rat).Inv(large)} {
			want := mustLn(t, x, p)
			got, err := cache.Ln(x, p)
			if err != nil || !equal(got, want) {
				t.Fatalf("cache mismatch x=%s p=%d err=%v", x, p, err)
			}
			w := got.Width()
			if w.Sign() <= 0 || w.Cmp(limit) >= 0 || w.Cmp(new(big.Rat).Sub(got.Hi(), got.Lo())) != 0 {
				t.Fatalf("x=%s p=%d width=%s", x, p, w)
			}
		}
	}
}

func TestIndependentBounds(t *testing.T) {
	cache := NewLnCache()
	x := big.NewRat(2, 1)
	want := mustLn(t, x, 64)
	v, err := cache.Ln(x, 64)
	if err != nil {
		t.Fatal(err)
	}
	lo, hi := v.Bounds()
	for _, r := range []*big.Rat{lo, hi, v.Lo(), v.Hi(), v.Width()} {
		r.SetInt64(42)
	}
	again, err := cache.Ln(x, 64)
	if err != nil || !equal(v, want) || !equal(again, want) || v.Width().Cmp(want.Width()) != 0 {
		t.Fatal("mutation escaped accessor")
	}
}

func TestConcurrentCache(t *testing.T) {
	var cache LnCache
	var wg sync.WaitGroup
	for i := range 16 {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for _, p := range []int{64, 128, 64} {
				x := big.NewRat(int64(i+2), 1)
				got, err := cache.Ln(x, p)
				if err != nil || !equal(got, mustLn(t, x, p)) {
					t.Errorf("cache mismatch x=%s p=%d err=%v", x, p, err)
				}
				got.Lo().SetInt64(0)
			}
		}()
	}
	wg.Wait()
	if len(cache.byTerms) != 2 {
		t.Errorf("got %d cache entries, want 2", len(cache.byTerms))
	}
}

func TestInvalidLn(t *testing.T) {
	for _, x := range []*big.Rat{nil, new(big.Rat), big.NewRat(-1, 2)} {
		if _, err := Ln(x, 64); err == nil {
			t.Errorf("accepted x=%v", x)
		}
	}
	for _, p := range []int{-1, 0, 1<<16 + 1, int(^uint(0) >> 1)} {
		if _, err := Ln(big.NewRat(1, 1), p); err == nil {
			t.Errorf("accepted precision %d", p)
		}
	}
}
