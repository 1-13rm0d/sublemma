// Command cyclotomic-square-sweep exhaustively tests whether the cyclotomic
// polynomial Phi_d(x) takes a perfect-square value at any signed odd integer
// x with 3 <= |x| < 2^k, using a modular quadratic-residue sieve followed by
// exact math/big integer square-root checks on every surviving candidate.
package main

import (
	"flag"
	"fmt"
	"math/big"
	"os"
	"time"
)

var (
	primarySievePrimes = []int64{17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131}
	extraSievePrimes   = []int64{137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 223}
)

// distinctPrimeFactors returns the distinct prime factors of n >= 1.
func distinctPrimeFactors(n int) []int {
	var ps []int
	for d := 2; d*d <= n; d++ {
		if n%d == 0 {
			ps = append(ps, d)
			for n%d == 0 {
				n /= d
			}
		}
	}
	if n > 1 {
		ps = append(ps, n)
	}
	return ps
}

// phi computes the exact integer coefficients of the cyclotomic polynomial
// Phi_d(x) (ascending degree) for any squarefree odd integer d >= 3.
func phi(d int) ([]int64, error) {
	if d < 3 || d%2 == 0 {
		return nil, fmt.Errorf("d must be an odd integer >= 3, got %d", d)
	}
	primes := distinctPrimeFactors(d)
	prod := 1
	for _, p := range primes {
		prod *= p
	}
	if prod != d {
		return nil, fmt.Errorf("d=%d is not squarefree", d)
	}

	type term struct{ a, b int }
	ds := []term{{1, 1}}
	for _, q := range primes {
		next := make([]term, 0, len(ds)*2)
		for _, t := range ds {
			next = append(next, term{t.a, -t.b})
		}
		for _, t := range ds {
			next = append(next, term{t.a * q, t.b})
		}
		ds = next
	}
	deg := 0
	for _, t := range ds {
		deg += t.a * t.b
	}
	f := make([]int64, deg+1)
	f[0] = 1
	for _, t := range ds {
		if t.b == 1 {
			for i := deg; i >= t.a; i-- {
				f[i] -= f[i-t.a]
			}
		} else {
			for i := t.a; i <= deg; i++ {
				f[i] += f[i-t.a]
			}
		}
	}
	return f, nil
}

// isQR reports whether a is a quadratic residue (or 0) modulo odd prime p.
func isQR(a, p int64) bool {
	a %= p
	if a < 0 {
		a += p
	}
	if a == 0 {
		return true
	}
	exp := (p - 1) / 2
	res := int64(1)
	base := a
	for exp > 0 {
		if exp&1 == 1 {
			res = (res * base) % p
		}
		base = (base * base) % p
		exp >>= 1
	}
	return res == 1
}

// evalMod evaluates polynomial f (ascending degree) at x modulo odd prime p.
func evalMod(f []int64, x, p int64) int64 {
	x %= p
	if x < 0 {
		x += p
	}
	var acc int64
	for i := len(f) - 1; i >= 0; i-- {
		acc = (acc*x + f[i]) % p
	}
	if acc < 0 {
		acc += p
	}
	return acc
}

// evalExact evaluates polynomial f (ascending degree) at x exactly.
func evalExact(f []int64, x int64) *big.Int {
	bx := big.NewInt(x)
	val := new(big.Int)
	coeff := new(big.Int)
	for i := len(f) - 1; i >= 0; i-- {
		val.Mul(val, bx)
		if f[i] != 0 {
			coeff.SetInt64(f[i])
			val.Add(val, coeff)
		}
	}
	return val
}

func isPerfectSquare(val *big.Int) bool {
	if val.Sign() < 0 {
		return false
	}
	rt := new(big.Int).Sqrt(val)
	return new(big.Int).Mul(rt, rt).Cmp(val) == 0
}

type SweepResult struct {
	Degree        int
	Limit         int64
	PosBigChecked int
	NegBigChecked int
	Survivors     []int64
}

func buildTables(f []int64, sign int64, primes []int64) [][]bool {
	tables := make([][]bool, len(primes))
	for i, p := range primes {
		tb := make([]bool, p)
		for r := int64(0); r < p; r++ {
			tb[r] = isQR(evalMod(f, sign*r, p), p)
		}
		tables[i] = tb
	}
	return tables
}

// sweep checks all signed odd integers x with 3 <= |x| < 2^k for Phi_d(x) = y^2.
func sweep(d, k int) (SweepResult, error) {
	if k < 2 || k > 62 {
		return SweepResult{}, fmt.Errorf("k must be in [2, 62], got %d", k)
	}
	f, err := phi(d)
	if err != nil {
		return SweepResult{}, err
	}
	limit := int64(1) << uint(k)
	res := SweepResult{Degree: len(f) - 1, Limit: limit}

	for _, sign := range []int64{1, -1} {
		tables := buildTables(f, sign, primarySievePrimes)
		extraTables := buildTables(f, sign, extraSievePrimes)
		bigChecked := 0
		for x := int64(3); x < limit; x += 2 {
			ok := true
			for i, p := range primarySievePrimes {
				if !tables[i][x%p] {
					ok = false
					break
				}
			}
			if !ok {
				continue
			}
			for i, p := range extraSievePrimes {
				if !extraTables[i][x%p] {
					ok = false
					break
				}
			}
			if !ok {
				continue
			}
			bigChecked++
			if isPerfectSquare(evalExact(f, sign*x)) {
				res.Survivors = append(res.Survivors, sign*x)
			}
		}
		if sign == 1 {
			res.PosBigChecked = bigChecked
		} else {
			res.NegBigChecked = bigChecked
		}
	}
	return res, nil
}

func main() {
	d := flag.Int("d", 0, "squarefree odd cyclotomic index >= 3")
	k := flag.Int("k", 0, "sweep exponent bound: check odd 3 <= |x| < 2^k (2 <= k <= 62)")
	flag.Parse()
	if *d == 0 || *k == 0 {
		fmt.Fprintln(os.Stderr, "usage: cyclotomic-square-sweep -d <odd-squarefree-int>=3> -k <exp>")
		os.Exit(2)
	}

	t0 := time.Now()
	res, err := sweep(*d, *k)
	if err != nil {
		fmt.Fprintf(os.Stderr, "error: %v\n", err)
		os.Exit(1)
	}
	fmt.Printf("d=%d deg=%d limit=2^%d=%d pos_big=%d neg_big=%d survivors=%v elapsed=%.2fs\n",
		*d, res.Degree, *k, res.Limit, res.PosBigChecked, res.NegBigChecked, res.Survivors, time.Since(t0).Seconds())
	if len(res.Survivors) > 0 {
		os.Exit(1)
	}
}
