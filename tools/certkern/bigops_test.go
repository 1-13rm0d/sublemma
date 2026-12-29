package certkern

import (
	"math"
	"math/big"
	"math/rand"
	"testing"
)

func TestBigOpsFastPathsEquivalence(t *testing.T) {
	t.Parallel()
	rng := rand.New(rand.NewSource(1337))
	samples := []*big.Int{
		big.NewInt(0),
		big.NewInt(1),
		big.NewInt(2),
		big.NewInt(3),
		big.NewInt(31),
		new(big.Int).SetUint64(math.MaxUint32),
		new(big.Int).SetUint64(1 << 32),
		new(big.Int).SetUint64(math.MaxUint64),
		new(big.Int).Lsh(big.NewInt(1), 64),
		new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 96), big.NewInt(1)),
		new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 104), big.NewInt(1)),
		new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 128), big.NewInt(1)),
		new(big.Int).Lsh(big.NewInt(1), 320),
	}
	for _, nbits := range []int{12, 32, 48, 63, 64, 65, 96, 104, 128, 192, 320, 513} {
		for range 4 {
			limit := new(big.Int).Lsh(big.NewInt(1), uint(nbits))
			samples = append(samples, new(big.Int).Rand(rng, limit))
		}
	}

	// 1. modUint64 & modPow2 & mod vs reference big.Int.Mod
	moduli := []uint64{1, 2, 3, 7, 16, 31, 64, 1009, 65536, 1<<32 - 1, 1 << 32, 1<<63 - 1, math.MaxUint64}
	for _, x := range samples {
		for _, m := range moduli {
			got := modUint64(x, m)
			want := new(big.Int).Mod(x, new(big.Int).SetUint64(m)).Uint64()
			if got != want {
				t.Fatalf("modUint64(%s, %d) = %d, want %d", x, m, got, want)
			}
			gotM := mod(x, new(big.Int).SetUint64(m))
			if gotM.Uint64() != want {
				t.Fatalf("mod(%s, %d) = %s, want %d", x, m, gotM, want)
			}
		}
		var dst big.Int
		if mod(x, zero).Cmp(x) != 0 {
			t.Fatalf("mod(%s, 0) != x", x)
		}
		modInto(&dst, x, zero)
		if dst.Cmp(x) != 0 {
			t.Fatalf("modInto(%s, 0) = %s, want %s", x, &dst, x)
		}
		modInto(&dst, big.NewInt(-5), big.NewInt(3))
		if dst.Cmp(big.NewInt(1)) != 0 {
			t.Fatalf("modInto(-5, 3) = %s, want 1", &dst)
		}
		for _, k := range []uint{0, 1, 12, 31, 32, 33, 63, 64, 65, 128, 257, 1024, 1025} {
			p := pow2(k)
			wantP := new(big.Int).Lsh(big.NewInt(1), k)
			if p.Cmp(wantP) != 0 {
				t.Fatalf("pow2(%d) mismatch", k)
			}
			got := modPow2(x, k)
			want := new(big.Int).Mod(x, wantP)
			if got.Cmp(want) != 0 {
				t.Fatalf("modPow2(%s, %d) = %s, want %s", x, k, got, want)
			}
			modInto(&dst, x, p)
			if dst.Cmp(want) != 0 {
				t.Fatalf("modInto(%s, 2^%d) = %s, want %s", x, k, &dst, want)
			}
		}
	}

	// 2. mu, f12, f13 vs textbook shift/or/and definitions
	refF12 := func(w *big.Int) *big.Int {
		a := new(big.Int).Or(w, new(big.Int).Rsh(w, 48))
		b := new(big.Int).Or(a, new(big.Int).Rsh(a, 24))
		c := new(big.Int).Or(b, new(big.Int).Rsh(b, 12))
		return c.And(c, big.NewInt(4095))
	}
	refF13 := func(w *big.Int) *big.Int {
		a := new(big.Int).Or(w, new(big.Int).Rsh(w, 52))
		b := new(big.Int).Or(a, new(big.Int).Rsh(a, 26))
		c := new(big.Int).Or(b, new(big.Int).Rsh(b, 13))
		return c.And(c, big.NewInt(4095))
	}
	for _, x := range samples {
		if got, want := mu(x), new(big.Int).Mul(big.NewInt(31), x); got.Cmp(want) != 0 {
			t.Fatalf("mu(%s) = %s, want %s", x, got, want)
		}
		if got, want := f12(x), refF12(x); got.Cmp(want) != 0 {
			t.Fatalf("f12(%s) = %s, want %s", x, got, want)
		}
		if got, want := f13(x), refF13(x); got.Cmp(want) != 0 {
			t.Fatalf("f13(%s) = %s, want %s", x, got, want)
		}
	}

	// 3. Zero-alloc bit predicates vs reference big.Int operations
	for i := 0; i < 20; i++ {
		a := samples[i%len(samples)]
		for j := 0; j < 20; j++ {
			b := samples[(i+j)%len(samples)]
			c := samples[(i*3+j+1)%len(samples)]
			d := samples[(i+j*2+3)%len(samples)]
			if got, want := andIsZero(a, b), new(big.Int).And(a, b).Sign() == 0; got != want {
				t.Fatalf("andIsZero(%s, %s) = %v, want %v", a, b, got, want)
			}
			if got, want := hasAllBits(a, b), new(big.Int).And(a, b).Cmp(b) == 0; got != want {
				t.Fatalf("hasAllBits(%s, %s) = %v, want %v", a, b, got, want)
			}
			if got, want := orEquals(a, b, c), new(big.Int).Or(a, b).Cmp(c) == 0; got != want {
				t.Fatalf("orEquals(%s, %s, %s) = %v, want %v", a, b, c, got, want)
			}
			if got, want := orEqualsOr(a, b, c, d), new(big.Int).Or(a, b).Cmp(new(big.Int).Or(c, d)) == 0; got != want {
				t.Fatalf("orEqualsOr mismatch: got %v, want %v", got, want)
			}
			ref3 := new(big.Int).And(new(big.Int).And(a, b), c).Sign() != 0
			if got := and3NonZero(a, b, c); got != ref3 {
				t.Fatalf("and3NonZero mismatch: got %v, want %v", got, ref3)
			}
		}
	}

	// 4. hb and forb edge cases (including MM == 0, fm == 0, nil H/fh)
	H := new(big.Int).SetBit(new(big.Int), 5, 1)
	if !hb(H, big.NewInt(17), 12) || hb(H, big.NewInt(16), 12) {
		t.Fatal("hb uint modulus mismatch")
	}
	if !hb(H, big.NewInt(5), 0) || hb(nil, big.NewInt(5), 12) {
		t.Fatal("hb zero/nil edge case mismatch")
	}
	if !forb(big.NewInt(12), H, big.NewInt(17)) || forb(big.NewInt(12), nil, big.NewInt(17)) || !forb(zero, H, big.NewInt(5)) {
		t.Fatal("forb edge case mismatch")
	}
}

func TestModIntoBufferReuse(t *testing.T) {
	t.Parallel()
	buf := make([]big.Word, 16)
	buf[0] = 1
	basePtr := &buf[0]
	var dst big.Int
	dst.SetBits(buf)

	a := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 320), big.NewInt(1))
	for _, k := range []uint{128, 130, 257} {
		p := pow2(k)
		want := new(big.Int).Mod(a, p)
		modInto(&dst, a, p)
		if dst.Cmp(want) != 0 {
			t.Fatalf("modInto(2^320-1, 2^%d) = %s, want %s", k, &dst, want)
		}
		gotBits := dst.Bits()
		if len(gotBits) == 0 || &gotBits[0] != basePtr {
			t.Fatalf("modInto(2^320-1, 2^%d) did not reuse dst backing storage", k)
		}
	}

	// Also verify a < b fast path reuses backing storage.
	small := new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 100), big.NewInt(1))
	modInto(&dst, small, pow2(130))
	if dst.Cmp(small) != 0 {
		t.Fatalf("modInto(small, 2^130) = %s, want %s", &dst, small)
	}
	if gotBits := dst.Bits(); len(gotBits) == 0 || &gotBits[0] != basePtr {
		t.Fatal("modInto(small, 2^130) did not reuse dst backing storage")
	}
}
