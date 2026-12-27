package main

import "math/big"

type squareStep struct {
	Factor      *big.Int `json:"factor"`
	Multiply    bool     `json:"multiply"`
	Accumulator *big.Int `json:"accumulator"`
}

type powerCheck struct {
	Candidate *big.Int     `json:"candidate"`
	Modulus   *big.Int     `json:"modulus"`
	Exponent  *big.Int     `json:"exponent"`
	Residue   *big.Int     `json:"residue"`
	Target    *big.Int     `json:"target"`
	Factor    int          `json:"proper_factor,omitempty"`
	Steps     []squareStep `json:"steps"`
}

type powerResult struct {
	Base    *big.Int     `json:"base"`
	Lift    int64        `json:"lift"`
	Filter  string       `json:"filter"`
	Checked []powerCheck `json:"checked"`
	Hits    []int        `json:"hits"`
}

func checkPower(s *powerSpec) (report, error) {
	if (s.Candidates == nil) == (s.Range == nil) {
		return report{}, invalid("provide exactly one of candidates and range")
	}
	if s.Exponent != nil && s.ExponentOffset != nil {
		return report{}, invalid("exponent and exponent_offset are mutually exclusive")
	}
	if s.Exponent != nil && s.Exponent.Sign() < 0 {
		return report{}, invalid("exponent must be nonnegative")
	}
	if err := checkInteger(s.Base, "base"); err != nil {
		return report{}, err
	}
	for _, value := range []*big.Int{s.Exponent, s.ExponentOffset, s.Target} {
		if value != nil && value.BitLen() > maxIntegerBits {
			return report{}, budget("power parameter integer size")
		}
	}
	filter := s.Filter
	if filter == "" {
		filter = "all"
	}
	if filter != "all" && filter != "primes" && filter != "composites" {
		return report{}, invalid("filter must be all, primes or composites")
	}
	lift := int64(1)
	if s.Lift != nil {
		lift = *s.Lift
	}
	if lift <= 0 {
		return report{}, invalid("lift must be positive")
	}
	if lift > maxIntegerBits {
		return report{}, budget("lift exponent")
	}
	target := s.Target
	if target == nil {
		target = big.NewInt(1)
	}
	offset := s.ExponentOffset
	if offset == nil {
		offset = big.NewInt(-1)
	}

	candidates := s.Candidates
	if r := s.Range; r != nil {
		if r.Min < 2 || r.Max < r.Min {
			return report{}, invalid("range requires 2 <= min <= max")
		}
		if r.Max > maxRangeEnd || r.Max-r.Min+1 > maxTable {
			return report{}, budget("candidate range")
		}
		candidates = make([]*big.Int, 0, r.Max-r.Min+1)
		for n := r.Min; n <= r.Max; n++ {
			candidates = append(candidates, big.NewInt(n))
		}
	}
	if len(candidates) == 0 {
		return report{}, invalid("candidates must be nonempty")
	}
	if len(candidates) > maxTable {
		return report{}, budget("candidate list")
	}
	sieveEnd := 0
	seen := make(map[string]bool)
	for _, n := range candidates {
		if n == nil || n.Cmp(big.NewInt(2)) < 0 {
			return report{}, invalid("candidate must be at least 2")
		}
		if err := checkInteger(n, "candidate"); err != nil {
			return report{}, err
		}
		key := n.String()
		if seen[key] {
			return report{}, invalid("duplicate candidate %s", key)
		}
		seen[key] = true
		if filter != "all" {
			if !n.IsInt64() || n.Int64() > maxRangeEnd {
				return report{}, budget("exact prime or composite filtering")
			}
			sieveEnd = max(sieveEnd, int(n.Int64()))
		}
	}

	factors := smallestFactors(sieveEnd)
	res := &powerResult{Base: s.Base, Lift: lift, Filter: filter, Checked: []powerCheck{}, Hits: []int{}}
	stepsLeft := maxTable
	for _, n := range candidates {
		factor := 0
		if filter != "all" {
			factor = factors[int(n.Int64())]
			if (factor == 0) != (filter == "primes") {
				continue
			}
		}
		exponent := s.Exponent
		if exponent == nil {
			exponent = new(big.Int).Add(n, offset)
		}
		if exponent.Sign() < 0 {
			return report{}, invalid("candidate %s produces a negative exponent", n)
		}
		if exponent.BitLen() > maxIntegerBits || exponent.BitLen() > stepsLeft {
			return report{}, budget("power transcript")
		}
		stepsLeft -= exponent.BitLen()
		if int64(n.BitLen()-1)*lift >= maxIntegerBits {
			return report{}, budget("lift modulus integer size")
		}
		modulus := new(big.Int).Exp(n, big.NewInt(lift), nil)
		if modulus.BitLen() > maxIntegerBits {
			return report{}, budget("lift modulus integer size")
		}
		residue, steps := square(s.Base, exponent, modulus)
		reducedTarget := new(big.Int).Mod(target, modulus)
		if residue.Cmp(reducedTarget) == 0 {
			res.Hits = append(res.Hits, len(res.Checked))
		}
		res.Checked = append(res.Checked, powerCheck{n, modulus, exponent, residue, reducedTarget, factor, steps})
	}
	status := "exhausted"
	if len(res.Hits) != 0 {
		status = "found"
	}
	return report{Mode: s.Mode, Status: status, PowerLift: res}, nil
}

// A zero entry for n >= 2 means no prime up to sqrt(n) divides n.
func smallestFactors(end int) []int {
	factors := make([]int, end+1)
	for p := 2; p <= end/p; p++ {
		if factors[p] != 0 {
			continue
		}
		for multiple := p * p; multiple <= end; multiple += p {
			if factors[multiple] == 0 {
				factors[multiple] = p
			}
		}
	}
	return factors
}

func square(base, exponent, modulus *big.Int) (*big.Int, []squareStep) {
	factor := new(big.Int).Mod(base, modulus)
	accumulator := big.NewInt(1)
	steps := make([]squareStep, 0, exponent.BitLen())
	for i := 0; i < exponent.BitLen(); i++ {
		multiply := exponent.Bit(i) == 1
		if multiply {
			accumulator.Mul(accumulator, factor).Mod(accumulator, modulus)
		}
		steps = append(steps, squareStep{new(big.Int).Set(factor), multiply, new(big.Int).Set(accumulator)})
		factor.Mul(factor, factor).Mod(factor, modulus)
	}
	return accumulator, steps
}
