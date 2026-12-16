package main

import (
	"errors"
	"math/big"
)

var (
	errBits   = errors.New("max_bits")
	errPow    = errors.New("pow exponent limit")
	errFactor = errors.New("factorization work limit")
)

type state []*big.Int // newest term first

func (s *spec) checkBits(n *big.Int) (*big.Int, error) {
	if n.BitLen() > s.maxBits {
		return nil, errBits
	}
	return n, nil
}

func (s *spec) eval(e *expression, x state) (*big.Int, error) {
	switch e.op {
	case "literal":
		return s.checkBits(e.num)
	case "state":
		return x[e.lag], nil
	case "if":
		ok, err := s.test(e.args[0], x)
		if err != nil {
			return nil, err
		}
		if ok {
			return s.eval(e.args[1], x)
		}
		return s.eval(e.args[2], x)
	}

	a, err := s.eval(e.args[0], x)
	if err != nil {
		return nil, err
	}
	var b *big.Int
	if len(e.args) == 2 {
		b, err = s.eval(e.args[1], x)
		if err != nil {
			return nil, err
		}
	}
	n := new(big.Int)
	switch e.op {
	case "+":
		n.Add(a, b)
	case "nat_sub":
		n.Sub(a, b)
		if n.Sign() < 0 {
			n.SetInt64(0)
		}
	case "int_sub", "-":
		n.Sub(a, b)
	case "*":
		n.Mul(a, b)
	case "div":
		if b.Sign() != 0 {
			n.Div(a, b)
		}
	case "mod":
		n.Set(a)
		if b.Sign() != 0 {
			n.Mod(a, b)
		}
	case "pow":
		return s.power(a, b)
	case "gcd":
		n.GCD(nil, nil, a, b)
	case "isqrt":
		if a.Sign() >= 0 {
			n.Sqrt(a)
		}
	case "digit_sum", "digit_prod", "digit_len", "reverse_digits":
		n = digitValue(e.op, a, b)
	default:
		n, err = factorValue(e.op, a)
		if err != nil {
			return nil, err
		}
	}
	return s.checkBits(n)
}

func (s *spec) power(base, exponent *big.Int) (*big.Int, error) {
	n := big.NewInt(1)
	if exponent.Sign() <= 0 {
		return n, nil
	}
	if !exponent.IsUint64() || exponent.Uint64() > maxCount {
		return nil, errPow
	}
	for k := exponent.Uint64(); k != 0; k >>= 1 {
		if k&1 == 1 {
			n.Mul(n, base)
			if n.BitLen() > s.maxBits {
				return nil, errBits
			}
		}
		if k > 1 {
			base = new(big.Int).Mul(base, base)
			if base.BitLen() > s.maxBits {
				return nil, errBits
			}
		}
	}
	return n, nil
}

func (s *spec) test(e *expression, x state) (bool, error) {
	switch e.op {
	case "true":
		return true, nil
	case "false":
		return false, nil
	case "not", "and", "or":
		left, err := s.test(e.args[0], x)
		if err != nil {
			return false, err
		}
		if e.op == "not" {
			return !left, nil
		}
		if (e.op == "and" && !left) || (e.op == "or" && left) {
			return left, nil
		}
		return s.test(e.args[1], x)
	}

	a, err := s.eval(e.args[0], x)
	if err != nil {
		return false, err
	}
	switch e.op {
	case "prime", "composite":
		if a.Cmp(big.NewInt(2)) < 0 {
			return false, nil
		}
		factors, err := factor(a, true)
		if err != nil {
			return false, err
		}
		prime := factors[0] == a.Uint64()
		return prime == (e.op == "prime"), nil
	case "is_square":
		if a.Sign() < 0 {
			return false, nil
		}
		root := new(big.Int).Sqrt(a)
		return root.Mul(root, root).Cmp(a) == 0, nil
	}

	b, err := s.eval(e.args[1], x)
	if err != nil {
		return false, err
	}
	order := a.Cmp(b)
	switch e.op {
	case "=":
		return order == 0, nil
	case "!=":
		return order != 0, nil
	case "<":
		return order < 0, nil
	case "<=":
		return order <= 0, nil
	case ">":
		return order > 0, nil
	case ">=":
		return order >= 0, nil
	case "dvd":
		if a.Sign() == 0 {
			return b.Sign() == 0, nil
		}
		return new(big.Int).Mod(b, a).Sign() == 0, nil
	default:
		panic("unvalidated predicate")
	}
}

func digitValue(op string, value, base *big.Int) *big.Int {
	baseOK := base.Cmp(big.NewInt(2)) >= 0
	remaining := new(big.Int).Abs(value)
	digit, result := new(big.Int), new(big.Int)
	one := big.NewInt(1)
	if op == "digit_prod" {
		result.Set(one)
	}
	for remaining.Sign() > 0 {
		if baseOK {
			remaining.QuoRem(remaining, base, digit)
		} else {
			digit.Set(remaining)
			remaining.SetInt64(0)
		}
		switch op {
		case "digit_sum":
			result.Add(result, digit)
		case "digit_prod":
			result.Mul(result, digit)
		case "digit_len":
			result.Add(result, one)
		case "reverse_digits":
			if baseOK {
				result.Mul(result, base)
			}
			result.Add(result, digit)
		}
	}
	return result
}

// Dividing candidates only through sqrt(remaining) makes the final remainder
// a proven prime. Stop before guessing when the exact trial budget runs out.
func factor(value *big.Int, firstOnly bool) ([]uint64, error) {
	n := new(big.Int).Abs(value)
	if !n.IsUint64() {
		return nil, errFactor
	}
	remaining := n.Uint64()
	var factors []uint64
	for p := uint64(2); p <= remaining/p; {
		if p > 2*maxCount+1 {
			return nil, errFactor
		}
		for remaining%p == 0 {
			factors = append(factors, p)
			if firstOnly {
				return factors, nil
			}
			remaining /= p
		}
		if p == 2 {
			p = 3
		} else {
			p += 2
		}
	}
	if remaining > 1 {
		factors = append(factors, remaining)
	}
	return factors, nil
}

func factorValue(op string, value *big.Int) (*big.Int, error) {
	factors, err := factor(value, op == "smallest_prime_factor")
	if err != nil {
		return nil, err
	}
	n := new(big.Int)
	switch op {
	case "smallest_prime_factor":
		if len(factors) > 0 {
			n.SetUint64(factors[0])
		}
	case "largest_prime_factor":
		if len(factors) > 0 {
			n.SetUint64(factors[len(factors)-1])
		}
	case "big_omega":
		n.SetUint64(uint64(len(factors)))
	case "omega_distinct", "phi", "sigma1":
		if op == "phi" {
			n.Abs(value)
		}
		if op == "sigma1" && value.Sign() != 0 {
			n.SetInt64(1)
		}
		for i := 0; i < len(factors); {
			p := new(big.Int).SetUint64(factors[i])
			one := big.NewInt(1)
			j := i + 1
			for j < len(factors) && factors[j] == factors[i] {
				j++
			}
			switch op {
			case "omega_distinct":
				n.Add(n, one)
			case "phi":
				n.Div(n, p).Mul(n, new(big.Int).Sub(p, one))
			case "sigma1":
				power, sum := big.NewInt(1), big.NewInt(1)
				for k := i; k < j; k++ {
					power.Mul(power, p)
					sum.Add(sum, power)
				}
				n.Mul(n, sum)
			}
			i = j
		}
	default:
		panic("unvalidated arithmetic operator")
	}
	return n, nil
}
