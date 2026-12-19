package main

import (
	"context"
	"errors"
	"fmt"
	"math/big"
)

var (
	zero      = big.NewInt(0)
	one       = big.NewInt(1)
	two       = big.NewInt(2)
	errBudget = errors.New("resource budget exceeded")
)

type budget struct {
	ctx  context.Context
	left uint64
}

func (b *budget) tick() error {
	if b.left == 0 || b.ctx.Err() != nil {
		return errBudget
	}
	b.left--
	return nil
}

type evaluation struct {
	*budget
	spec      *spec
	values    []*big.Int
	divisors  map[string]string
	supplied  map[string]*big.Int
	primality map[string]bool
}

func (e *evaluation) bounded(z *big.Int) (*big.Int, error) {
	if z.BitLen() > e.spec.MaxBits {
		return nil, fmt.Errorf("result exceeds max_bits (%d)", e.spec.MaxBits)
	}
	return z, nil
}

func (e *evaluation) power(base, exp, mod *big.Int) (*big.Int, error) {
	if exp.Sign() < 0 || exp.BitLen() > 32 {
		return nil, fmt.Errorf("exponent must be in [0, 4294967295]")
	}
	if mod != nil && mod.Sign() <= 0 {
		return nil, fmt.Errorf("powmod modulus must be positive")
	}
	result := new(big.Int).Set(one)
	factor := new(big.Int).Set(base)
	if mod != nil {
		result.Mod(result, mod)
		factor.Mod(factor, mod)
	}
	for n := exp.Uint64(); n != 0; n >>= 1 {
		if err := e.tick(); err != nil {
			return nil, err
		}
		if n&1 != 0 {
			result.Mul(result, factor)
			if mod != nil {
				result.Mod(result, mod)
			} else if _, err := e.bounded(result); err != nil {
				return nil, err
			}
		}
		if n > 1 {
			factor.Mul(factor, factor)
			if mod != nil {
				factor.Mod(factor, mod)
			} else if _, err := e.bounded(factor); err != nil {
				return nil, err
			}
		}
	}
	return result, nil
}

func (e *evaluation) num(x *expr) (*big.Int, error) {
	if err := e.tick(); err != nil {
		return nil, err
	}
	switch x.op {
	case "literal":
		return x.val, nil
	case "var":
		return e.values[x.index], nil
	}
	args := make([]*big.Int, len(x.args))
	for i, arg := range x.args {
		z, err := e.num(arg)
		if err != nil {
			return nil, err
		}
		args[i] = z
	}
	a := args[0]
	z := new(big.Int)
	switch x.op {
	case "lookup":
		table := e.spec.tables[x.table]
		if a.Sign() < 0 || !a.IsUint64() || a.Uint64() >= uint64(len(table)) {
			return nil, fmt.Errorf("index out of range for table %s", x.table)
		}
		return table[a.Uint64()], nil
	case "factorial":
		if a.Sign() < 0 || a.BitLen() > 32 {
			return nil, fmt.Errorf("factorial argument must be in [0, 4294967295]")
		}
		z.Set(one)
		factor := new(big.Int)
		for n := uint64(2); n <= a.Uint64(); n++ {
			if err := e.tick(); err != nil {
				return nil, err
			}
			z.Mul(z, factor.SetUint64(n))
			if _, err := e.bounded(z); err != nil {
				return nil, err
			}
		}
	case "isqrt":
		if a.Sign() < 0 {
			return nil, fmt.Errorf("isqrt requires a nonnegative integer")
		}
		z.Sqrt(a)
	case "pow":
		return e.power(a, args[1], nil)
	case "powmod":
		return e.power(a, args[1], args[2])
	default:
		b := args[1]
		switch x.op {
		case "+":
			z.Add(a, b)
		case "-", "int_sub":
			z.Sub(a, b)
		case "nat_sub":
			if a.Sign() < 0 || b.Sign() < 0 {
				return nil, fmt.Errorf("nat_sub requires nonnegative operands")
			}
			z.Sub(a, b)
			if z.Sign() < 0 {
				z.SetInt64(0)
			}
		case "*":
			z.Mul(a, b)
		case "div", "div_euclid", "div_trunc", "mod", "mod_trunc":
			if b.Sign() == 0 {
				return nil, fmt.Errorf("%s by zero", x.op)
			}
			switch x.op {
			case "div", "div_euclid":
				z.Div(a, b)
			case "div_trunc":
				z.Quo(a, b)
			case "mod":
				z.Mod(a, b)
			case "mod_trunc":
				z.Rem(a, b)
			}
		case "gcd":
			z.GCD(nil, nil, a, b)
		case "lcm":
			if a.Sign() != 0 && b.Sign() != 0 {
				z.GCD(nil, nil, a, b)
				z.Quo(a, z).Mul(z, b).Abs(z)
			}
		}
	}
	return e.bounded(z)
}

func (e *evaluation) truth(x *expr) (bool, error) {
	if err := e.tick(); err != nil {
		return false, err
	}
	switch x.op {
	case "true":
		return true, nil
	case "false":
		return false, nil
	case "and", "or":
		conjunction := x.op == "and"
		for _, arg := range x.args {
			ok, err := e.truth(arg)
			if err != nil || ok != conjunction {
				return ok, err
			}
		}
		return conjunction, nil
	case "not", "implies":
		ok, err := e.truth(x.args[0])
		if err != nil {
			return false, err
		}
		if x.op == "not" || !ok {
			return !ok, nil
		}
		return e.truth(x.args[1])
	}
	a, err := e.num(x.args[0])
	if err != nil {
		return false, err
	}
	switch x.op {
	case "prime", "composite":
		p, err := e.prime(a)
		if x.op == "prime" || err != nil {
			return p, err
		}
		return a.Cmp(two) >= 0 && !p, nil
	case "is_square":
		if a.Sign() < 0 {
			return false, nil
		}
		z := new(big.Int).Sqrt(a)
		return z.Mul(z, z).Cmp(a) == 0, nil
	}
	b, err := e.num(x.args[1])
	if err != nil {
		return false, err
	}
	cmp := a.Cmp(b)
	switch x.op {
	case "=":
		return cmp == 0, nil
	case "!=":
		return cmp != 0, nil
	case "<":
		return cmp < 0, nil
	case "<=":
		return cmp <= 0, nil
	case ">":
		return cmp > 0, nil
	case ">=":
		return cmp >= 0, nil
	case "dvd":
		if a.Sign() == 0 {
			return b.Sign() == 0, nil
		}
		return new(big.Int).Rem(b, a).Sign() == 0, nil
	}
	return false, fmt.Errorf("unsupported predicate %q", x.op)
}

func properDivisor(n, d *big.Int) bool {
	return d.Cmp(two) >= 0 && d.Cmp(n) < 0 && new(big.Int).Rem(n, d).Sign() == 0
}

func (e *evaluation) prime(n *big.Int) (bool, error) {
	if n.Cmp(two) < 0 {
		return false, nil
	}
	key := n.String()
	if prime, ok := e.primality[key]; ok {
		return prime, nil
	}
	if d := e.supplied[key]; d != nil {
		if !properDivisor(n, d) {
			return false, fmt.Errorf("%s is not a proper divisor of %s", d, n)
		}
		e.divisors[key] = d.String()
		e.primality[key] = false
		return false, nil
	}
	prime, err := e.testPrime(n, key)
	if err == nil {
		e.primality[key] = prime
	}
	return prime, err
}

func (e *evaluation) testPrime(n *big.Int, key string) (bool, error) {
	if n.Cmp(two) == 0 {
		return true, nil
	}
	if n.Bit(0) == 0 {
		e.divisors[key] = "2"
		return false, nil
	}
	if n.IsUint64() {
		prime, err := millerRabin64(e.budget, n)
		if prime || err != nil {
			return prime, err
		}
	}
	// Above 64 bits use exact trial division. At every size a known
	// compositeness result must still yield a proper divisor within budget.
	limit := new(big.Int).Sqrt(n)
	if new(big.Int).Mul(limit, limit).Cmp(n) == 0 {
		e.divisors[key] = limit.String()
		return false, nil
	}
	remainder := new(big.Int)
	for d := big.NewInt(3); d.Cmp(limit) <= 0; d.Add(d, two) {
		if err := e.tick(); err != nil {
			return false, err
		}
		if remainder.Rem(n, d).Sign() == 0 {
			e.divisors[key] = d.String()
			return false, nil
		}
	}
	return true, nil
}

func millerRabin64(b *budget, n *big.Int) (bool, error) {
	nMinusOne := new(big.Int).Sub(n, one)
	shifts := nMinusOne.TrailingZeroBits()
	odd := new(big.Int).Rsh(nMinusOne, shifts)
	base, x := new(big.Int), new(big.Int)
	// Sinclair's seven bases cover all unsigned 64-bit inputs.
	// https://miller-rabin.appspot.com/
	for _, a := range [...]uint64{2, 325, 9375, 28178, 450775, 9780504, 1795265022} {
		if err := b.tick(); err != nil {
			return false, err
		}
		base.Mod(base.SetUint64(a), n)
		if base.Sign() == 0 {
			continue
		}
		x.Exp(base, odd, n)
		if x.Cmp(one) == 0 || x.Cmp(nMinusOne) == 0 {
			continue
		}
		for i := uint(1); i < shifts && x.Cmp(nMinusOne) != 0; i++ {
			x.Mul(x, x).Mod(x, n)
		}
		if x.Cmp(nMinusOne) != 0 {
			return false, nil
		}
	}
	return true, nil
}
