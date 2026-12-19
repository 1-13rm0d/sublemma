package main

import (
	"fmt"
	"math/big"
	"regexp"
	"strconv"
	"strings"
)

// CertKind identifies which exact-rational certificate family is being packaged.
type CertKind string

const (
	KindPolytopeLP     CertKind = "polytope_lp"
	KindSOSBound       CertKind = "sos_bound"
	KindTaylorInterval CertKind = "taylor_interval"
	KindExactAlgebra   CertKind = "exact_algebra"
)

var (
	reProblemSlug = regexp.MustCompile(`^[a-z0-9][a-z0-9-]{4,70}$`)
	reGitHubLogin = regexp.MustCompile(`^[A-Za-z0-9-]{1,39}$`)
	reEngineSlug  = regexp.MustCompile(`^[A-Za-z0-9._-]{1,64}$`)
	reExactRat    = regexp.MustCompile(`^[+-]?(\d+(\.\d*)?|\.\d+)([eE][+-]?\d+)?(/\d+)?$`)
	reExponent    = regexp.MustCompile(`[eE]([+-]?\d+)`)
	reForbiddenHT = regexp.MustCompile(`(?i)<\s*/?\s*(script|iframe|object|embed|style)`)
)

// PackInput is the strict JSON input accepted by physics-cert-pack.
// Every numeric value must be an exact rational string ("p/q" or decimal);
// JSON numbers/floats are rejected by Go's string unmarshaling and strictjson.
type PackInput struct {
	Kind            CertKind            `json:"kind"`
	Engine          string              `json:"engine,omitempty"`
	Description     string              `json:"description,omitempty"`
	ClaimedInterval []string            `json:"claimed_interval,omitempty"`
	PolytopeLP      *PolytopeLPCert     `json:"polytope_lp,omitempty"`
	SOSBound        *SOSBoundCert       `json:"sos_bound,omitempty"`
	TaylorInterval  *TaylorIntervalCert `json:"taylor_interval,omitempty"`
	ExactAlgebra    *ExactAlgebraCert   `json:"exact_algebra,omitempty"`
}

// PolytopeLPCert certifies lo = c^T x <= opt <= b^T y = hi for
// max c^T x s.t. A x <= b (with optional x >= 0 when NonnegX is true).
type PolytopeLPCert struct {
	Objective    []string   `json:"objective"`
	ConstraintsA [][]string `json:"constraints_a"`
	ConstraintsB []string   `json:"constraints_b"`
	PrimalX      []string   `json:"primal_x"`
	DualY        []string   `json:"dual_y"`
	NonnegX      bool       `json:"nonneg_x,omitempty"`
}

// PolyTerm is one sparse monomial term coeff * prod_i x_i^{exponents[i]}.
type PolyTerm struct {
	Exponents []int  `json:"exponents"`
	Coeff     string `json:"coeff"`
}

// SOSTerm is one weighted square w * q(x)^2 with exact rational weight w >= 0.
type SOSTerm struct {
	Weight string     `json:"weight"`
	Poly   []PolyTerm `json:"poly"`
}

// SOSBoundCert certifies gamma <= inf_x p(x) <= p(witness_x) via the exact
// polynomial identity p(x) - gamma = sum_k w_k * q_k(x)^2 (w_k >= 0).
type SOSBoundCert struct {
	NumVars  int        `json:"num_vars"`
	Poly     []PolyTerm `json:"poly"`
	Gamma    string     `json:"gamma"`
	Squares  []SOSTerm  `json:"squares"`
	WitnessX []string   `json:"witness_x"`
}

// TaylorIntervalCert certifies either:
//   - an exact rational interval-arithmetic enclosure of a multivariate rational
//     polynomial Poly over Domain (when AnalyticFunc == ""), or
//   - a self-verified 1D Maclaurin Taylor model of AnalyticFunc ("cos", "sin",
//     or "exp") of degree Degree on Domain[0] = [a, b], where both the Maclaurin
//     polynomial and the exact Lagrange remainder bound are independently derived.
type TaylorIntervalCert struct {
	NumVars      int        `json:"num_vars"`
	Poly         []PolyTerm `json:"poly,omitempty"`
	Domain       [][]string `json:"domain"`
	AnalyticFunc string     `json:"analytic_func,omitempty"` // "" | "cos" | "sin" | "exp"
	Degree       int        `json:"degree,omitempty"`
}

// ExactAlgebraCert certifies either an exact rational eigenpair (A v = lambda v, v != 0)
// or an exact rational LU determinant factorization (P A = L U, det = sgn(P) * prod U_ii).
type ExactAlgebraCert struct {
	Mode       string     `json:"mode"` // "eigenpair" | "lu_det"
	MatrixA    [][]string `json:"matrix_a"`
	VectorV    []string   `json:"vector_v,omitempty"`
	Eigenvalue string     `json:"eigenvalue,omitempty"`
	MatrixL    [][]string `json:"matrix_l,omitempty"`
	MatrixU    [][]string `json:"matrix_u,omitempty"`
	Perm       []int      `json:"perm,omitempty"`
	DetValue   string     `json:"det_value,omitempty"`
}

// ClaimJSON is the serialized claim envelope produced by physics-cert-pack.
// certified claim format: {"interval": ["lo", "hi"]}.
type ClaimJSON struct {
	Interval [2]string `json:"interval"`
}

// PackResult summarizes a verified and atomically written physics evidence bundle.
type PackResult struct {
	Problem          string    `json:"problem"`
	Login            string    `json:"login"`
	Seq              int       `json:"seq"`
	Kind             CertKind  `json:"kind"`
	BundleDir        string    `json:"bundle_dir"`
	RunPyPath        string    `json:"run_py_path"`
	ClaimPath        string    `json:"claim_path"`
	ReadmePath       string    `json:"readme_path"`
	ComputedInterval [2]string `json:"computed_interval"`
	ClaimedInterval  [2]string `json:"claimed_interval"`
	SelfCheckPassed  bool      `json:"self_check_passed"`
}

// ValidateProblemMeta enforces the exact upstream physics-check.yml and
// physics_evidence_check.py slug/login/sequence constraints.
func ValidateProblemMeta(problem, login string, seq int) error {
	if !reProblemSlug.MatchString(problem) {
		return fmt.Errorf("invalid -problem %q (must match ^[a-z0-9][a-z0-9-]{4,70}$)", problem)
	}
	if !reGitHubLogin.MatchString(login) {
		return fmt.Errorf("invalid -login %q (must match ^[A-Za-z0-9-]{1,39}$)", login)
	}
	if seq < 1 {
		return fmt.Errorf("invalid -seq %d (must be >= 1)", seq)
	}
	return nil
}

// parseExactRat parses an exact rational string ("p/q" or decimal/scientific)
// enforcing the same bounds and grammar as upstream physics_claim.py.
func parseExactRat(raw, where string) (*big.Rat, error) {
	s := strings.TrimSpace(raw)
	if s == "" || len(s) > 400 || !reExactRat.MatchString(s) {
		return nil, fmt.Errorf("%s: %q is not a valid exact rational string", where, raw)
	}
	if idx := strings.IndexByte(s, '/'); idx >= 0 {
		numPart := s[:idx]
		if strings.ContainsAny(numPart, ".eE") {
			return nil, fmt.Errorf("%s: %q mixes decimal/exponent with fraction", where, raw)
		}
	}
	if m := reExponent.FindStringSubmatch(s); len(m) == 2 {
		exp, err := strconv.Atoi(m[1])
		if err != nil || exp < -1000 || exp > 1000 {
			return nil, fmt.Errorf("%s: %q has exponent outside [-1000, 1000]", where, raw)
		}
	}
	r, ok := new(big.Rat).SetString(s)
	if !ok {
		return nil, fmt.Errorf("%s: failed to parse exact rational %q", where, raw)
	}
	return r, nil
}

// formatCanonicalRat formats r as an exact integer string "p" (when denom == 1)
// or reduced fraction "p/q", suitable for physics_claim.py and Python Fraction.
func formatCanonicalRat(r *big.Rat) string {
	if r == nil {
		return "0"
	}
	if r.IsInt() {
		return r.Num().String()
	}
	return r.RatString()
}
