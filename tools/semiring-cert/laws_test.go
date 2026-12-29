package main

import (
	"encoding/json"
	"fmt"
	"math/big"
	"slices"
	"testing"
)

func must(t *testing.T, mode, input string) object {
	t.Helper()
	o, err := process(mode, []byte(input))
	if err != nil {
		t.Fatalf("%s: %v", mode, err)
	}
	return o
}
func wire(t *testing.T, v any) string {
	t.Helper()
	b, err := json.Marshal(v)
	if err != nil {
		t.Fatal(err)
	}
	return string(b)
}
func replay(t *testing.T, trace object) string {
	t.Helper()
	return wire(t, must(t, "verify", wire(t, trace))["poly"])
}
func request(domain string, n int, goal, steps string) string {
	return fmt.Sprintf(`{"version":1,"mode":"normalize","domain":"%s","n":%d,"goal":"%s","steps":[%s]}`, domain, n, goal, steps)
}
func step(op string, args ...int) string {
	return fmt.Sprintf(`{"op":"%s","args":%s}`, op, mustInts(args))
}
func mustInts(a []int) string { b, _ := json.Marshal(a); return string(b) }

func TestSemiring(t *testing.T) {
	for _, domain := range []string{"N", "B"} {
		e := engine{n: 3, boolean: domain == "B"}
		x, y, z := e.emit("var", 0), e.emit("var", 1), e.emit("var", 2)
		zero, one := e.emit("const", 0), e.emit("const", 1)
		add := func(i, j int) int { return e.emit("add", i, j) }
		mul := func(i, j int) int { return e.emit("mul", i, j) }
		a, b, c := add(x, y), add(y, z), add(x, one)
		for _, tc := range [][2]int{
			{add(a, b), add(b, a)}, {mul(a, b), mul(b, a)},
			{add(a, add(b, c)), add(add(a, b), c)}, {mul(a, mul(b, c)), mul(mul(a, b), c)},
			{mul(a, add(b, c)), add(mul(a, b), mul(a, c))},
			{add(a, zero), a}, {mul(a, one), a}, {mul(a, zero), zero},
		} {
			if !equal(e.values[tc[0]], e.values[tc[1]]) {
				t.Fatal(domain, tc)
			}
		}
		if domain == "B" {
			for _, i := range []int{a, b, c, mul(a, b)} {
				if !equal(e.values[mul(i, i)], e.values[i]) || len(e.values[add(i, i)]) != 0 {
					t.Fatal(i)
				}
			}
		}
	}
	for _, width := range []int{65, 4096} {
		v := new(big.Int).Lsh(big.NewInt(1), uint(width-1))
		input := request("N", 0, "value", fmt.Sprintf(`{"op":"const","args":[%s]},`, v)+step("const", 1)+","+step("add", 0, 1)+","+step("mul", 2, 1))
		tr := must(t, "normalize", input)
		if replay(t, tr) != "[[[],"+new(big.Int).Add(v, big.NewInt(1)).String()+"]]" {
			t.Fatal(width)
		}
	}
}

func TestCube(t *testing.T) {
	for n := 0; n <= 5; n++ {
		count := 256
		if n <= 3 {
			count = 1 << (1 << n)
		}
		for k := 0; k < count; k++ {
			a := make([]bool, 1<<n)
			for i := range a {
				a[i] = k&(1<<i) != 0
				if n > 3 {
					a[i] = (k*37+i*13+i*k)%23 < 11
				}
			}
			f := Phi(a)
			for i, v := range f {
				want := false
				for j, b := range a {
					if j&i == j {
						want = want != b
					}
				}
				if want != v {
					t.Fatal(n, k, i)
				}
			}
			if !slices.Equal(Psi(f), a) || !slices.Equal(Phi(Psi(a)), a) {
				t.Fatal(n, k)
			}
		}
	}
}

func TestFactored(t *testing.T) {
	for n := 1; n <= 12; n++ {
		for _, zero := range []bool{true, false} {
			e := engine{n: n, record: true}
			one := e.emit("const", 1)
			root := one
			if zero {
				root = e.emit("const", 0)
			}
			for i := 0; i < n; i++ {
				root = e.emit("mul", root, e.emit("add", one, e.emit("var", i)))
			}
			if zero {
				e.emit("assert_eq", root, 1)
				terms := 0
				for _, p := range e.values {
					terms += len(p)
				}
				if len(e.steps) != 3*n+3 || terms != 3*n+1 || e.products != 0 || replay(t, e.certificate("equal")) != "[]" {
					t.Fatal(n)
				}
			} else {
				p := e.values[root]
				if len(p) != 1<<n {
					t.Fatal(n)
				}
				for i, v := range p {
					if v.c.Cmp(big.NewInt(1)) != 0 {
						t.Fatal(n, i)
					}
					for k, x := range v.m[:n] {
						if int(x) != ((len(p)-1-i)>>(n-1-k))&1 {
							t.Fatal(n, i, k)
						}
					}
				}
				replay(t, e.certificate("value"))
			}
		}
	}
}

func TestNecessaryHypotheses(t *testing.T) {
	type matrix [2][2]int
	for _, mod := range []int{0, 2} {
		mul := func(a, b matrix) (c matrix) {
			for i := range c {
				for j := range c[i] {
					c[i][j] = a[i][0]*b[0][j] + a[i][1]*b[1][j]
					if mod != 0 {
						c[i][j] %= mod
					}
				}
			}
			return
		}
		a, b := matrix{{0, 1}}, matrix{{}, {1, 0}}
		if mul(a, b) != (matrix{{1, 0}}) || mul(b, a) != (matrix{{}, {0, 1}}) {
			t.Fatal(mod)
		}
	}
	add := func(a, b int) int { return min(2, a+b) }
	mul := func(a, b int) int {
		if a == 2 && b == 2 {
			return 1
		}
		return a * b
	}
	if mul(2, add(1, 1)) != 1 || add(mul(2, 1), mul(2, 1)) != 2 {
		t.Fatal("expected failure of distributivity")
	}
	// Formal coefficients indexed by degree, before multilinear reduction.
	coeff := [3]int{0, 1, 1}
	for _, x := range []int{0, 1} {
		if coeff == [3]int{} || (coeff[2]*x*x+coeff[1]*x+coeff[0])%2 != 0 {
			t.Fatal(x)
		}
	}
}
