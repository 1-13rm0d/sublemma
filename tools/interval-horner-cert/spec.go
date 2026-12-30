package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"math/big"
	"regexp"
	"strings"

	"github.com/1-13rm0d/sublemma/tools/internal/strictjson"
)

const (
	maxSpecBytes          = 8 << 20
	maxSpecDepth          = 32
	maxIntBitLen          = 256
	maxHornerDegree       = 64
	maxTerms              = 128
	maxTermExp            = 16
	maxSearchDepth        = 32
	maxSearchLeaves       = 100000
	defaultMaxDepth       = 20
	defaultMaxLeaves      = 10000
	defaultLeavesPerChunk = 130
	hardMaxLeavesPerChunk = 130
	defaultChunksPerBand  = 80
	hardMaxChunksPerBand  = 160
)

var (
	problemIDRE = regexp.MustCompile(`^[A-Za-z0-9_][A-Za-z0-9_.-]{0,127}$`)
	leanNSRE    = regexp.MustCompile(`^[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*$`)
	leanThmRE   = regexp.MustCompile(`^[A-Za-z_][A-Za-z0-9_']*$`)
	decimalRE   = regexp.MustCompile(`^-?(?:0|[1-9][0-9]*)$`)
)

// DomainSpec defines the closed scaled integer box [qLo, qHi] x [rLo, rHi] x [hLo, hHi].
type DomainSpec struct {
	Q []string `json:"q"`
	R []string `json:"r,omitempty"`
	H []string `json:"h,omitempty"`
}

// TermSpec represents one scaled multivariate monomial coeff * (q/S)^eq * (r/S)^er * (h/S)^eh.
type TermSpec struct {
	Coeff string `json:"coeff"`
	EQ    int    `json:"eq"`
	ER    int    `json:"er"`
	EH    int    `json:"eh"`
}

// Spec is the strict JSON input for interval-horner-cert.
type Spec struct {
	TaylorDAG            []TaylorNode        `json:"taylor_dag,omitempty"`
	TaylorDomain         map[string][]string `json:"taylor_domain,omitempty"`
	TaylorOrder          *int                `json:"taylor_order,omitempty"`
	TaylorCenterOrder    *int                `json:"taylor_center_order,omitempty"`
	TaylorPolyCoeffs     []string            `json:"taylor_poly_coeffs,omitempty"`
	TaylorCertificate    *TaylorCertNode     `json:"taylor_certificate,omitempty"`
	MaxBoxes             *int                `json:"max_boxes,omitempty"`
	PolyaNumVars         int                 `json:"polya_num_vars,omitempty"`
	PolyaDegree          *int                `json:"polya_degree,omitempty"`
	PolyaTerms           []PolyaTerm         `json:"polya_terms,omitempty"`
	PolyaLambda          *string             `json:"polya_lambda,omitempty"`
	PolyaElevationN      *int                `json:"polya_elevation_n,omitempty"`
	PolyaMaxElevation    *int                `json:"polya_max_elevation,omitempty"`
	PolyaElevatedTerms   []PolyaTerm         `json:"polya_elevated_terms,omitempty"`
	PolyaBernsteinCoeffs []string            `json:"polya_bernstein_coeffs,omitempty"`
	present              map[string]bool
	ID                   string                     `json:"id,omitempty"`
	Mode                 string                     `json:"mode,omitempty"`
	Scale                string                     `json:"scale,omitempty"`
	Domain               DomainSpec                 `json:"domain,omitzero"`
	HornerCoeffs         []string                   `json:"horner_coeffs,omitempty"`
	Seed                 string                     `json:"seed,omitempty"`
	Terms                []TermSpec                 `json:"terms,omitempty"`
	Sense                string                     `json:"sense,omitempty"` // "ge" or "le"
	Strict               bool                       `json:"strict,omitempty"`
	Target               string                     `json:"target,omitempty"`
	KDeg                 int                        `json:"k_deg,omitempty"`
	MinKDeg              int                        `json:"min_k_deg,omitempty"`
	MaxDepth             int                        `json:"max_depth,omitempty"`
	MaxLeaves            int                        `json:"max_leaves,omitempty"`
	MaxLeavesPerChunk    int                        `json:"max_leaves_per_chunk,omitempty"`
	MaxChunksPerBand     int                        `json:"max_chunks_per_band,omitempty"`
	Namespace            string                     `json:"namespace,omitempty"`
	Theorem              string                     `json:"theorem,omitempty"`
	Relation             string                     `json:"relation,omitempty"`
	Degree               *int                       `json:"degree,omitempty"`
	Coeffs               []string                   `json:"coeffs,omitempty"`
	BernsteinDomain      *BernsteinDomainSpec       `json:"bernstein_domain,omitempty"`
	Subintervals         []BernsteinSubintervalSpec `json:"subintervals,omitempty"`
}

// IntInterval is a closed integer interval [Lo, Hi].
type IntInterval struct {
	Lo *big.Int
	Hi *big.Int
}

// ParsedTerm is a validated multivariate term.
type ParsedTerm struct {
	Coeff *big.Int
	EQ    int
	ER    int
	EH    int
}

// ParsedSpec is the validated, exact math/big representation of Spec.
type ParsedSpec struct {
	ID                string
	Scale             *big.Int
	Q, R, H           IntInterval
	HornerCoeffs      []*big.Int // non-nil in univariate Horner mode
	Seed              *big.Int
	Terms             []ParsedTerm // non-nil in multivariate polynomial mode
	Sense             string       // "ge" or "le"
	Strict            bool
	Target            *big.Int
	KDeg              int
	MinKDeg           int
	MaxDepth          int
	MaxLeaves         int
	MaxLeavesPerChunk int
	MaxChunksPerBand  int
	Namespace         string
	Theorem           string
}

func decodeSpec(r io.Reader) (Spec, error) {
	var s Spec
	var buf bytes.Buffer
	err := strictjson.DecodeReader(io.TeeReader(r, &buf), &s, strictjson.Options{
		MaxBytes:                maxSpecBytes,
		MaxDepth:                maxSpecDepth,
		DisallowUnknownFields:   true,
		RejectNulls:             true,
		RejectNullArrayElements: true,
	})
	if err != nil {
		return Spec{}, fmt.Errorf("invalid JSON spec: %w", err)
	}
	var fields map[string]json.RawMessage
	if err := json.Unmarshal(buf.Bytes(), &fields); err != nil {
		return Spec{}, err
	}
	s.present = make(map[string]bool, len(fields))
	for k := range fields {
		s.present[k] = true
	}
	return s, nil
}

func parseStrictBigInt(s string) (*big.Int, error) {
	if len(s) == 0 || len(s) > maxIntBitLen+2 || !decimalRE.MatchString(s) {
		return nil, fmt.Errorf("invalid decimal integer %q", s)
	}
	z, ok := new(big.Int).SetString(s, 10)
	if !ok || z.BitLen() > maxIntBitLen {
		return nil, fmt.Errorf("integer %q exceeds %d bits", s, maxIntBitLen)
	}
	return z, nil
}

func parseInterval(raw []string, label string, required bool) (IntInterval, error) {
	if len(raw) == 0 {
		if required {
			return IntInterval{}, fmt.Errorf("domain.%s is required", label)
		}
		return IntInterval{Lo: big.NewInt(0), Hi: big.NewInt(0)}, nil
	}
	if len(raw) != 2 {
		return IntInterval{}, fmt.Errorf("domain.%s must have exactly 2 elements [lo, hi]", label)
	}
	lo, err := parseStrictBigInt(raw[0])
	if err != nil {
		return IntInterval{}, fmt.Errorf("domain.%s[0]: %w", label, err)
	}
	hi, err := parseStrictBigInt(raw[1])
	if err != nil {
		return IntInterval{}, fmt.Errorf("domain.%s[1]: %w", label, err)
	}
	if lo.Cmp(hi) > 0 {
		return IntInterval{}, fmt.Errorf("domain.%s has lo (%s) > hi (%s)", label, lo, hi)
	}
	return IntInterval{Lo: lo, Hi: hi}, nil
}

var reservedLeanIdent = map[string]bool{
	"theorem": true, "lemma": true, "def": true, "axiom": true, "sorry": true,
	"admit": true, "sorryAx": true, "native_decide": true, "ofReduceBool": true,
	"trustCompiler": true, "partial": true, "unsafe": true, "set_option": true,
	"by": true, "namespace": true, "end": true, "private": true, "protected": true,
	"import": true, "open": true, "section": true,
	"Internal": true, "BoxTree": true, "IntInterval": true,
}

func validateSpec(s Spec) (*ParsedSpec, error) {
	if err := checkFields(s); err != nil {
		return nil, err
	}
	if s.Mode != "" {
		return nil, fmt.Errorf("unsupported mode %q for horner/terms certification", s.Mode)
	}
	if s.Relation != "" || s.Degree != nil || s.Coeffs != nil || s.BernsteinDomain != nil || s.Subintervals != nil {
		return nil, errors.New("bernstein_positivity fields require mode=\"bernstein_positivity\"")
	}
	ps := &ParsedSpec{
		ID:        s.ID,
		Sense:     s.Sense,
		Strict:    s.Strict,
		Namespace: s.Namespace,
		Theorem:   s.Theorem,
	}
	if ps.ID == "" {
		ps.ID = "interval-horner-cert"
	}
	if !problemIDRE.MatchString(ps.ID) {
		return nil, fmt.Errorf("invalid id %q", ps.ID)
	}
	if ps.Namespace == "" {
		ps.Namespace = "IntervalHornerCert"
	}
	if !leanNSRE.MatchString(ps.Namespace) {
		return nil, fmt.Errorf("invalid Lean namespace %q", ps.Namespace)
	}
	for _, seg := range strings.Split(ps.Namespace, ".") {
		if reservedLeanIdent[seg] {
			return nil, fmt.Errorf("reserved Lean namespace segment %q", seg)
		}
	}
	if ps.Theorem == "" {
		ps.Theorem = "certified_bound"
	}
	if !leanThmRE.MatchString(ps.Theorem) || reservedLeanIdent[ps.Theorem] {
		return nil, fmt.Errorf("invalid Lean theorem name %q", ps.Theorem)
	}
	if ps.Sense != "ge" && ps.Sense != "le" {
		return nil, fmt.Errorf("invalid sense %q (want \"ge\" or \"le\")", ps.Sense)
	}

	var err error
	if ps.Scale, err = parseStrictBigInt(s.Scale); err != nil || ps.Scale.Sign() <= 0 {
		return nil, fmt.Errorf("scale must be a positive integer")
	}
	if ps.Target, err = parseStrictBigInt(s.Target); err != nil {
		return nil, fmt.Errorf("target: %w", err)
	}
	if ps.Q, err = parseInterval(s.Domain.Q, "q", true); err != nil {
		return nil, err
	}
	if ps.R, err = parseInterval(s.Domain.R, "r", false); err != nil {
		return nil, err
	}
	if ps.H, err = parseInterval(s.Domain.H, "h", false); err != nil {
		return nil, err
	}

	hasHorner := len(s.HornerCoeffs) > 0
	hasTerms := len(s.Terms) > 0
	if hasHorner == hasTerms {
		return nil, errors.New("expected exactly one of horner_coeffs or terms")
	}

	if hasHorner {
		if len(s.HornerCoeffs) > maxHornerDegree {
			return nil, fmt.Errorf("horner_coeffs length %d exceeds limit %d", len(s.HornerCoeffs), maxHornerDegree)
		}
		ps.HornerCoeffs = make([]*big.Int, len(s.HornerCoeffs))
		for i, raw := range s.HornerCoeffs {
			c, err := parseStrictBigInt(raw)
			if err != nil {
				return nil, fmt.Errorf("horner_coeffs[%d]: %w", i, err)
			}
			ps.HornerCoeffs[i] = c
		}
		if s.Seed == "" {
			ps.Seed = big.NewInt(0)
		} else {
			if ps.Seed, err = parseStrictBigInt(s.Seed); err != nil {
				return nil, fmt.Errorf("seed: %w", err)
			}
		}
		if s.KDeg == 0 {
			ps.KDeg = len(ps.HornerCoeffs)
		} else {
			ps.KDeg = s.KDeg
		}
		if ps.KDeg < 1 || ps.KDeg > len(ps.HornerCoeffs) {
			return nil, fmt.Errorf("k_deg=%d out of range [1, %d]", ps.KDeg, len(ps.HornerCoeffs))
		}
		if s.MinKDeg == 0 {
			ps.MinKDeg = ps.KDeg
		} else {
			ps.MinKDeg = s.MinKDeg
		}
		if ps.MinKDeg < 1 || ps.MinKDeg > ps.KDeg {
			return nil, fmt.Errorf("min_k_deg=%d out of range [1, %d]", ps.MinKDeg, ps.KDeg)
		}
	} else {
		if s.Seed != "" {
			return nil, errors.New("seed is only valid with horner_coeffs")
		}
		if len(s.Terms) > maxTerms {
			return nil, fmt.Errorf("terms length %d exceeds limit %d", len(s.Terms), maxTerms)
		}
		maxDeg := 1
		ps.Terms = make([]ParsedTerm, len(s.Terms))
		for i, t := range s.Terms {
			c, err := parseStrictBigInt(t.Coeff)
			if err != nil {
				return nil, fmt.Errorf("terms[%d].coeff: %w", i, err)
			}
			if t.EQ < 0 || t.EQ > maxTermExp || t.ER < 0 || t.ER > maxTermExp || t.EH < 0 || t.EH > maxTermExp {
				return nil, fmt.Errorf("terms[%d] exponents must be in [0, %d]", i, maxTermExp)
			}
			deg := t.EQ + t.ER + t.EH
			if deg > maxDeg {
				maxDeg = deg
			}
			ps.Terms[i] = ParsedTerm{Coeff: c, EQ: t.EQ, ER: t.ER, EH: t.EH}
		}
		if s.KDeg == 0 {
			ps.KDeg = maxDeg
		} else {
			ps.KDeg = s.KDeg
		}
		if ps.KDeg < 1 || ps.KDeg > maxHornerDegree {
			return nil, fmt.Errorf("k_deg=%d out of range [1, %d]", ps.KDeg, maxHornerDegree)
		}
		if s.MinKDeg == 0 {
			ps.MinKDeg = ps.KDeg
		} else {
			ps.MinKDeg = s.MinKDeg
		}
		if ps.MinKDeg < 1 || ps.MinKDeg > ps.KDeg {
			return nil, fmt.Errorf("min_k_deg=%d out of range [1, %d]", ps.MinKDeg, ps.KDeg)
		}
	}

	ps.MaxDepth = s.MaxDepth
	if ps.MaxDepth == 0 {
		ps.MaxDepth = defaultMaxDepth
	}
	if ps.MaxDepth < 0 || ps.MaxDepth > maxSearchDepth {
		return nil, fmt.Errorf("max_depth=%d out of range [0, %d]", ps.MaxDepth, maxSearchDepth)
	}
	ps.MaxLeaves = s.MaxLeaves
	if ps.MaxLeaves == 0 {
		ps.MaxLeaves = defaultMaxLeaves
	}
	if ps.MaxLeaves < 1 || ps.MaxLeaves > maxSearchLeaves {
		return nil, fmt.Errorf("max_leaves=%d out of range [1, %d]", ps.MaxLeaves, maxSearchLeaves)
	}
	ps.MaxLeavesPerChunk = s.MaxLeavesPerChunk
	if ps.MaxLeavesPerChunk == 0 {
		ps.MaxLeavesPerChunk = defaultLeavesPerChunk
	}
	if ps.MaxLeavesPerChunk < 1 || ps.MaxLeavesPerChunk > hardMaxLeavesPerChunk {
		return nil, fmt.Errorf("max_leaves_per_chunk=%d out of range [1, %d]", ps.MaxLeavesPerChunk, hardMaxLeavesPerChunk)
	}
	ps.MaxChunksPerBand = s.MaxChunksPerBand
	if ps.MaxChunksPerBand == 0 {
		ps.MaxChunksPerBand = defaultChunksPerBand
	}
	if ps.MaxChunksPerBand < 1 || ps.MaxChunksPerBand > hardMaxChunksPerBand {
		return nil, fmt.Errorf("max_chunks_per_band=%d out of range [1, %d]", ps.MaxChunksPerBand, hardMaxChunksPerBand)
	}
	return ps, nil
}
