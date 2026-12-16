package main

import (
	"fmt"
	"math/big"

	"github.com/1-13rm0d/sublemma/tools/internal/strictjson"
)

const (
	minPrimeSlots                   = 2
	maxPrimeSlots                   = 8
	maxTreeNodes                    = 200_000
	maxPrimeBound            uint64 = 1_000_000_000
	maxExpBound              uint64 = 64
	maxModulus               uint64 = 1_000_000_000
	maxSpecBytes             int64  = 4_194_304
	packSubtreeCharThreshold        = 6000
	maxOMALeanBytes                 = 524288
	maxVerifyDepth                  = 1024
)

// SlotBound describes inclusive prime and exponent intervals. A zero upper
// endpoint represents infinity, never a finite endpoint.
type SlotBound struct {
	MinPrime uint64 `json:"min_prime"`
	MaxPrime uint64 `json:"max_prime,omitempty"`
	MinExp   uint64 `json:"min_exp"`
	MaxExp   uint64 `json:"max_exp,omitempty"`
}

// Spec describes the initial box, exclusion predicate, and resource budget.
type Spec struct {
	Mode              string      `json:"mode"`
	Slots             []SlotBound `json:"slots"`
	OddOnly           bool        `json:"odd_only,omitempty"`
	EvenExps          bool        `json:"even_exps,omitempty"`
	SubsetSum         bool        `json:"subset_sum,omitempty"`
	RangeSplit        bool        `json:"range_split,omitempty"`
	ForbiddenSigmaMod uint64      `json:"forbidden_sigma_mod,omitempty"`
	TargetLoNum       uint64      `json:"target_lo_num,omitempty"`
	TargetLoDen       uint64      `json:"target_lo_den,omitempty"`
	TargetHiNum       uint64      `json:"target_hi_num,omitempty"`
	TargetHiDen       uint64      `json:"target_hi_den,omitempty"`
	MaxNodes          int         `json:"max_nodes"`
	Tree              *TreeNode   `json:"tree,omitempty"`
}

// ParseSpec accepts exactly one strict JSON object and validates its bounds
// before permitting any search or arbitrary-precision arithmetic.
func ParseSpec(raw []byte) (Spec, error) {
	if int64(len(raw)) > maxSpecBytes {
		return Spec{}, fmt.Errorf("spec exceeds %d bytes", maxSpecBytes)
	}

	var spec Spec
	if err := strictjson.DecodeBytes(raw, &spec, strictjson.Options{
		DisallowUnknownFields: true,
		RejectNulls:           true,
	}); err != nil {
		return Spec{}, fmt.Errorf("decode spec: %w", err)
	}
	if err := spec.Validate(); err != nil {
		return Spec{}, err
	}
	return spec, nil
}

// Validate checks all scalar resource limits before allocating big.Int values.
// Tree semantics are checked separately by VerifyTree against propagated boxes.
func (s Spec) Validate() error {
	if s.SubsetSum && s.Mode != "odd_weird" {
		return fmt.Errorf("subset_sum requires odd_weird")
	}
	if s.MaxNodes < 1 || s.MaxNodes > maxTreeNodes {
		return fmt.Errorf("max_nodes must be between 1 and %d", maxTreeNodes)
	}
	if len(s.Slots) < minPrimeSlots || len(s.Slots) > maxPrimeSlots {
		return fmt.Errorf("slots must contain between %d and %d entries",
			minPrimeSlots, maxPrimeSlots)
	}
	if s.ForbiddenSigmaMod == 1 || s.ForbiddenSigmaMod > maxModulus {
		return fmt.Errorf("forbidden_sigma_mod must be zero or between 2 and %d",
			maxModulus)
	}

	for i, b := range s.Slots {
		if b.MinPrime < 2 || b.MinPrime > maxPrimeBound {
			return fmt.Errorf("slots[%d].min_prime must be between 2 and %d",
				i, maxPrimeBound)
		}
		if b.MaxPrime != 0 && (b.MaxPrime < b.MinPrime || b.MaxPrime > maxPrimeBound) {
			return fmt.Errorf("slots[%d].max_prime must be zero or between min_prime and %d",
				i, maxPrimeBound)
		}
		if s.OddOnly {
			if b.MinPrime < 3 || b.MinPrime%2 == 0 {
				return fmt.Errorf("slots[%d].min_prime must be odd and at least 3", i)
			}
			if b.MaxPrime != 0 && b.MaxPrime%2 == 0 {
				return fmt.Errorf("slots[%d].max_prime must be odd", i)
			}
		}
		if b.MinExp < 1 || b.MinExp > maxExpBound {
			return fmt.Errorf("slots[%d].min_exp must be between 1 and %d",
				i, maxExpBound)
		}
		if b.MaxExp != 0 && (b.MaxExp < b.MinExp || b.MaxExp > maxExpBound) {
			return fmt.Errorf("slots[%d].max_exp must be zero or between min_exp and %d",
				i, maxExpBound)
		}
		if s.EvenExps {
			if b.MinExp < 2 || b.MinExp%2 != 0 {
				return fmt.Errorf("slots[%d].min_exp must be even and at least 2", i)
			}
			if b.MaxExp != 0 && b.MaxExp%2 != 0 {
				return fmt.Errorf("slots[%d].max_exp must be even", i)
			}
		}
		if i > 0 {
			prev := s.Slots[i-1]
			if b.MinPrime <= prev.MinPrime {
				return fmt.Errorf("slots[%d].min_prime must strictly increase", i)
			}
			if prev.MaxPrime != 0 && b.MaxPrime != 0 && b.MaxPrime <= prev.MaxPrime {
				return fmt.Errorf("slots[%d].max_prime must strictly increase", i)
			}
		}
	}

	hasTarget := s.TargetLoNum != 0 || s.TargetLoDen != 0 ||
		s.TargetHiNum != 0 || s.TargetHiDen != 0

	switch s.Mode {
	case "quasi_perfect":
		if !s.OddOnly || !s.EvenExps {
			return fmt.Errorf("quasi_perfect requires odd_only and even_exps")
		}
		if hasTarget {
			return fmt.Errorf("quasi_perfect does not accept ratio targets")
		}
	case "odd_weird":
		if !s.OddOnly {
			return fmt.Errorf("odd_weird requires odd_only")
		}
		if hasTarget {
			return fmt.Errorf("odd_weird does not accept ratio targets")
		}
	case "ratio_window":
		if s.TargetLoNum == 0 || s.TargetLoDen == 0 {
			return fmt.Errorf("ratio_window requires positive target_lo_num and target_lo_den")
		}
		if s.TargetLoNum > maxPrimeBound || s.TargetLoDen > maxPrimeBound {
			return fmt.Errorf("lower target components must not exceed %d", maxPrimeBound)
		}
		if (s.TargetHiNum == 0) != (s.TargetHiDen == 0) {
			return fmt.Errorf("target_hi_num and target_hi_den must both be positive or both be zero")
		}
		if s.TargetHiNum > maxPrimeBound || s.TargetHiDen > maxPrimeBound {
			return fmt.Errorf("upper target components must not exceed %d", maxPrimeBound)
		}
	default:
		return fmt.Errorf("unsupported mode %q", s.Mode)
	}

	if _, ok := propagateBox(s.Slots, s.OddOnly); !ok {
		return fmt.Errorf("slot intervals are inconsistent with strictly increasing primes")
	}

	if s.Mode == "ratio_window" && s.TargetHiNum != 0 {
		left := new(big.Int).Mul(
			new(big.Int).SetUint64(s.TargetLoNum),
			new(big.Int).SetUint64(s.TargetHiDen),
		)
		right := new(big.Int).Mul(
			new(big.Int).SetUint64(s.TargetHiNum),
			new(big.Int).SetUint64(s.TargetLoDen),
		)
		if left.Cmp(right) > 0 {
			return fmt.Errorf("lower ratio target exceeds upper ratio target")
		}
	}

	return nil
}
