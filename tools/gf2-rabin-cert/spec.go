package main

import (
	"fmt"

	"github.com/1-13rm0d/sublemma/tools/internal/strictjson"
)

const (
	minDegree       = 2
	maxDegree       = 4096
	maxTermsPerPoly = 4097
	maxPolysPerSpec = 512

	// A product lane and all its subsequent folding contributions together
	// occupy at most 2*maxDegree units, strictly less than 1<<15.
	kroneckerStride = 15

	maxSpecBytes    int64 = 4_194_304
	leanChunkSize         = 40
)

// InverseWitness contains only the inverse of X^(2^(d/q)) + X modulo f.
// Neither a Frobenius checkpoint nor a second Bezout coefficient is shipped.
type InverseWitness struct {
	PrimeFactor uint64 `json:"prime_factor"`
	InverseHex  string `json:"inverse_hex"`
}

// GF2Witness lists one inverse per distinct prime divisor, in ascending order.
type GF2Witness struct {
	Degree   int              `json:"degree"`
	Inverses []InverseWitness `json:"inverses"`
}

// PolySpec represents a binary polynomial by its strictly descending taps.
type PolySpec struct {
	Label     string      `json:"label,omitempty"`
	Exponents []int       `json:"exponents"`
	Witness   *GF2Witness `json:"witness,omitempty"`
}

// Spec is the complete input to the certificate emitter.
type Spec struct {
	Polys []PolySpec `json:"polys"`
}

// ParseSpec decodes exactly one strict JSON object and checks resource bounds.
func ParseSpec(raw []byte) (Spec, error) {
	if int64(len(raw)) > maxSpecBytes {
		return Spec{}, fmt.Errorf("spec exceeds %d bytes", maxSpecBytes)
	}

	var s Spec
	if err := strictjson.DecodeBytes(raw, &s, strictjson.Options{
		DisallowUnknownFields: true,
		RejectNulls:           true,
	}); err != nil {
		return Spec{}, fmt.Errorf("decode spec: %w", err)
	}
	if err := s.Validate(); err != nil {
		return Spec{}, err
	}
	for i := range s.Polys {
		if s.Polys[i].Label == "" {
			s.Polys[i].Label = fmt.Sprintf("poly_%d", i)
		}
	}
	return s, nil
}

// Validate checks structure and resource caps only. In particular, a supplied
// witness is not mathematically validated here: that is a rejection decision
// for VerifyWitness, not a malformed-spec error.
func (s Spec) Validate() error {
	if len(s.Polys) < 1 || len(s.Polys) > maxPolysPerSpec {
		return fmt.Errorf("polys: expected 1..%d entries, got %d",
			maxPolysPerSpec, len(s.Polys))
	}
	for i, p := range s.Polys {
		if err := validateExponents(p.Exponents); err != nil {
			return fmt.Errorf("polys[%d].exponents: %w", i, err)
		}
		for j := 0; j < len(p.Label); j++ {
			c := p.Label[j]
			if !((c >= 'a' && c <= 'z') ||
				(c >= 'A' && c <= 'Z') ||
				(c >= '0' && c <= '9') || c == '_') {
				return fmt.Errorf("polys[%d].label: expected ASCII identifier", i)
			}
		}
	}
	return nil
}

func validateExponents(exps []int) error {
	if len(exps) < 2 || len(exps) > maxTermsPerPoly {
		return fmt.Errorf("expected 2..%d terms, got %d", maxTermsPerPoly, len(exps))
	}
	if exps[0] < minDegree || exps[0] > maxDegree {
		return fmt.Errorf("degree %d outside [%d, %d]", exps[0], minDegree, maxDegree)
	}
	if exps[len(exps)-1] != 0 {
		return fmt.Errorf("constant term must be 1 (last exponent must be 0)")
	}
	for i := 1; i < len(exps); i++ {
		if exps[i] < 0 || exps[i] >= exps[i-1] {
			return fmt.Errorf("exponents must be nonnegative and strictly descending at index %d", i)
		}
	}
	return nil
}
