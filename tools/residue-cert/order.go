package main

import (
	"fmt"
	"math/big"
	"strings"
)

// One million trial divisors suffices for every input up to 10^12.
const maxOrderModulus uint64 = 1_000_000_000_000
const maxOrderPrime uint64 = 1_000_000

type orderSpec struct {
	Mode          string   `json:"mode"`
	Base          *big.Int `json:"base"`
	Modulus       *big.Int `json:"modulus"`
	ExpectedOrder *big.Int `json:"expected_order"`
}
type orderFactor struct {
	Prime    uint64 `json:"prime"`
	Exponent int    `json:"exponent"`
	Residue  uint64 `json:"residue"`
}
type orderResult struct {
	Base          *big.Int      `json:"base"`
	CanonicalBase uint64        `json:"canonical_base"`
	Modulus       uint64        `json:"modulus"`
	Totient       uint64        `json:"totient"`
	Order         uint64        `json:"order"`
	Factors       []orderFactor `json:"factors"`
}

func factorOrder(n uint64) []orderFactor {
	out := make([]orderFactor, 0)
	for p := uint64(2); p <= n/p; p++ {
		if n%p != 0 {
			continue
		}
		f := orderFactor{Prime: p}
		for n%p == 0 {
			n /= p
			f.Exponent++
		}
		out = append(out, f)
	}
	if n > 1 {
		out = append(out, orderFactor{Prime: n, Exponent: 1})
	}
	return out
}
func orderPow(a, e, m uint64) uint64 {
	return new(big.Int).Exp(new(big.Int).SetUint64(a), new(big.Int).SetUint64(e), new(big.Int).SetUint64(m)).Uint64()
}
func checkOrder(s *orderSpec) (report, error) {
	if s.Modulus == nil {
		return report{}, invalid("modulus is required")
	}
	if s.Modulus.Cmp(big.NewInt(2)) < 0 {
		return report{}, invalid("modulus must be at least 2")
	}
	if err := checkInteger(s.Base, "base"); err != nil {
		return report{}, err
	}
	if err := checkInteger(s.Modulus, "modulus"); err != nil {
		return report{}, err
	}
	if s.ExpectedOrder != nil {
		if s.ExpectedOrder.Sign() <= 0 {
			return report{}, invalid("expected_order must be positive")
		}
		if err := checkInteger(s.ExpectedOrder, "expected_order"); err != nil {
			return report{}, err
		}
	}
	if !s.Modulus.IsUint64() || s.Modulus.Uint64() > maxOrderModulus {
		return report{}, budget("order modulus exceeds 1000000000000")
	}
	m := s.Modulus.Uint64()
	base := new(big.Int).Mod(s.Base, s.Modulus).Uint64()
	if new(big.Int).GCD(nil, nil, new(big.Int).SetUint64(base), s.Modulus).Cmp(big.NewInt(1)) != 0 {
		return report{}, invalid("base and modulus must be coprime")
	}
	phi := m
	for _, f := range factorOrder(m) {
		phi = phi / f.Prime * (f.Prime - 1)
	}
	d := phi
	for _, f := range factorOrder(phi) {
		for d%f.Prime == 0 && orderPow(base, d/f.Prime, m) == 1 {
			d /= f.Prime
		}
	}
	if s.ExpectedOrder != nil && s.ExpectedOrder.Cmp(new(big.Int).SetUint64(d)) != 0 {
		return report{}, invalid("expected_order does not match computed order")
	}
	factors := factorOrder(d)
	for i := range factors {
		if factors[i].Prime > maxOrderPrime {
			return report{}, budget("order prime factor exceeds 1000000")
		}
		factors[i].Residue = orderPow(base, d/factors[i].Prime, m)
	}
	return report{Mode: "order", Status: "order", Order: &orderResult{Base: new(big.Int).Set(s.Base), CanonicalBase: base, Modulus: m, Totient: phi, Order: d, Factors: factors}}, nil
}

func renderOrder(out *strings.Builder, r *orderResult, name string) {
	base, m, d := r.Base, r.Modulus, r.Order
	fmt.Fprintf(out, "set_option maxRecDepth 100000\n\n")
	fmt.Fprintf(out, "private theorem orderPow : (((%s : ℤ) : ZMod %d) ^ %d) = 1 := by\n", base, m, d)
	fmt.Fprintf(out, "  change ((((%s : ℤ) ^ %d : ℤ) : ZMod %d) = ((1 : ℤ) : ZMod %d))\n", base, d, m, m)
	out.WriteString("  simp only [ZMod.intCast_eq_intCast_iff', ← modPower_eq]\n  decide +kernel\n\n")
	for _, f := range r.Factors {
		fmt.Fprintf(out, "private theorem orderPow%d : (((%s : ℤ) : ZMod %d) ^ (%d / %d)) ≠ 1 := by\n", f.Prime, base, m, d, f.Prime)
		fmt.Fprintf(out, "  change ((((%s : ℤ) ^ (%d / %d) : ℤ) : ZMod %d) ≠ ((1 : ℤ) : ZMod %d))\n", base, d, f.Prime, m, m)
		out.WriteString("  simp only [ne_eq, ZMod.intCast_eq_intCast_iff', ← modPower_eq]\n  decide +kernel\n\n")
	}
	fmt.Fprintf(out, "theorem %s : orderOf (((%s : ℤ) : ZMod %d)) = %d := by\n", name, base, m, d)
	out.WriteString("  apply orderOf_eq_of_pow_and_pow_div_prime (by decide) orderPow\n  intro p hp hd\n")
	if d == 1 {
		out.WriteString("  exact (hp.not_dvd_one hd).elim\n")
		return
	}
	var factors []uint64
	for _, f := range r.Factors {
		for i := 0; i < f.Exponent; i++ {
			factors = append(factors, f.Prime)
		}
	}
	terms := make([]string, len(factors))
	for i, p := range factors {
		terms[i] = fmt.Sprint(p)
	}
	fmt.Fprintf(out, "  have hd' : p ∣ %s := by norm_num at hd ⊢; exact hd\n", strings.Join(terms, " * "))
	if len(factors) > 1 {
		out.WriteString("  simp only [hp.dvd_mul] at hd'\n")
	}
	// Multiplication is left associative, and the resulting disjunction has the same shape.
	pattern := "h"
	for range factors[1:] {
		pattern = "(" + pattern + " | h)"
	}
	if len(factors) == 1 {
		p := factors[0]
		fmt.Fprintf(out, "  have : p = %d := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hd'; subst p; exact orderPow%d\n", p, p)
	} else {
		fmt.Fprintf(out, "  rcases hd' with %s\n", pattern)
		for _, p := range factors {
			fmt.Fprintf(out, "  · have : p = %d := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h; subst p; exact orderPow%d\n", p, p)
		}
	}
}
