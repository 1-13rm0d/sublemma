package main

import (
	"fmt"
	"math/big"
	"slices"
)

type coverClass struct {
	Residue  int `json:"residue"`
	Modulus  int `json:"modulus"`
	Quotient int `json:"lcm_quotient"`
}

type coverFailure struct {
	Class    int `json:"class"`
	Actual   int `json:"actual_residue"`
	Expected int `json:"class_residue"`
}

type coveringResult struct {
	LCM       int             `json:"lcm"`
	Classes   []coverClass    `json:"classes"`
	Cover     []int           `json:"cover,omitempty"`
	Uncovered *int            `json:"uncovered,omitempty"`
	Failures  *[]coverFailure `json:"failures,omitempty"`
}

func checkCovering(s *coveringSpec) (report, error) {
	if s.Classes == nil || s.MaxLCM == nil || s.MaxLCM.Sign() <= 0 {
		return report{}, invalid("covering needs classes and positive max_lcm")
	}
	if s.MinModulus != nil && s.MinModulus.Sign() <= 0 {
		return report{}, invalid("min_modulus must be positive")
	}
	seen := make(map[string]bool)
	for i, class := range s.Classes {
		if class.Modulus == nil || class.Residue == nil || class.Modulus.Sign() <= 0 {
			return report{}, invalid("class %d needs a residue and positive modulus", i)
		}
		if err := checkInteger(class.Modulus, "class modulus"); err != nil {
			return report{}, err
		}
		if err := checkInteger(class.Residue, "class residue"); err != nil {
			return report{}, err
		}
		if s.OddModuli && class.Modulus.Bit(0) != 1 {
			return report{}, invalid("class %d has an even modulus", i)
		}
		if s.MinModulus != nil && class.Modulus.Cmp(s.MinModulus) < 0 {
			return report{}, invalid("class %d is below min_modulus", i)
		}
		if s.DistinctModuli {
			key := class.Modulus.String()
			if seen[key] {
				return report{}, invalid("class %d repeats a modulus", i)
			}
			seen[key] = true
		}
	}
	lcm := big.NewInt(1)
	for _, class := range s.Classes {
		gcd := new(big.Int).GCD(nil, nil, lcm, class.Modulus)
		lcm.Quo(lcm, gcd).Mul(lcm, class.Modulus)
		if lcm.Cmp(s.MaxLCM) > 0 || lcm.Cmp(big.NewInt(maxTable)) > 0 {
			return report{}, budget(fmt.Sprintf("LCM or exact lower bound %s exceeds max_lcm or table cap %d", lcm, maxTable))
		}
	}
	period := int(lcm.Int64())
	result := &coveringResult{LCM: period, Classes: make([]coverClass, len(s.Classes))}
	cover := make([]int, period)
	for i := range cover {
		cover[i] = -1
	}
	work := 0
	for i, class := range s.Classes {
		modulus := int(class.Modulus.Int64())
		residue := canonical(class.Residue, int64(modulus))
		quotient := period / modulus
		if quotient > maxEvaluationWork-work {
			return report{}, budget("cover marking work")
		}
		work += quotient
		result.Classes[i] = coverClass{residue, modulus, quotient}
		for x := residue; x < period; x += modulus {
			if cover[x] == -1 {
				cover[x] = i
			}
		}
	}
	if x := slices.Index(cover, -1); x >= 0 {
		failures := make([]coverFailure, len(result.Classes))
		for i, class := range result.Classes {
			failures[i] = coverFailure{i, x % class.Modulus, class.Residue}
		}
		result.Uncovered, result.Failures = &x, &failures
		return report{Mode: s.Mode, Status: "uncovered", Covering: result}, nil
	}
	result.Cover = cover
	return report{Mode: s.Mode, Status: "covered", Covering: result}, nil
}
