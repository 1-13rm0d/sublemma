package main

import (
	"encoding/json"
	"fmt"
	"io"
	"math/big"
	"regexp"
	"slices"
	"strings"

	"github.com/1-13rm0d/sublemma/tools/internal/strictjson"
)

const (
	maxSpecBytes = 4 << 20
	maxRatLen    = 256
	maxDim       = 256
	maxDeg       = 256
	maxTerms     = 65536
)

type TermSpec struct {
	Exponents []int  `json:"exponents"`
	Coeff     string `json:"coeff"`
}
type Spec struct {
	Mode      string     `json:"mode"`
	Namespace string     `json:"namespace"`
	Theorem   string     `json:"theorem"`
	Dim       int        `json:"dim"`
	Q         [][]string `json:"q"`
	B         []string   `json:"b"`
	C         string     `json:"c"`
	N         int        `json:"n"`
	K         int        `json:"k"`
	UCoeffs   []string   `json:"u_coeffs"`
	QTerms    []TermSpec `json:"q_terms"`
}

var ratRE = regexp.MustCompile(`^-?(?:0|[1-9][0-9]*)(?:/[1-9][0-9]*)?$`)
var identRE = regexp.MustCompile(`^[A-Za-z_][A-Za-z0-9_']*$`)

// ASCII identifier-shaped tokens from Parser.getTokenTable after loading
// Init in Lean 4.35.0-rc2, plus the root marker and forbidden primitives.
var reservedNames = strings.Fields(`
Prop Sort StateRefT Type _ abbrev add_decl_doc assert_not_exists assert_not_imported at
attribute axiom bif binder_predicate break builtin_cbv_simproc builtin_cbv_simproc_decl
builtin_dsimproc builtin_dsimproc_decl builtin_grind_propagator builtin_initialize
builtin_simproc builtin_simproc_decl by by_elab calc catch cbv_eval cbv_simproc
cbv_simproc_decl class coinductive coinductive_fixpoint continue dbg_trace
declare_bitwise_int_theorems declare_bitwise_uint_theorems declare_int_theorems
declare_simp_like_tactic declare_syntax_cat declare_uint_theorems decreasing_by def
deprecated_module deprecated_syntax deriving do docs_to_verso dsimproc dsimproc_decl elab
elab_rules else end eval_prec eval_prio example exists export extends finally for forall from
fun generalizing grind_annotated grind_pattern grind_propagator have haveI hiding idbg if
import in include include_str inductive inductive_fixpoint inferInstanceAs infix infixl infixr
init_grind_norm init_quot initialize instance leading_parser let letI let_delayed let_expr
let_fun let_tmp local logNamedError logNamedErrorAt logNamedWarning logNamedWarningAt macro
macro_rules match match_expr matches max_prec meta mod_cast monotonicity_by mut mutual
namespace nat_lit no_index nofun nomatch noncomputable nonrec norm_cast_add_elim notation omit
opaque open partial partial_fixpoint postfix prefix private protected public recall
recommended_spelling register_error_explanation register_sym_dsimp register_sym_simp
register_tactic_tag renaming repeat return run_cmd run_elab run_meta scoped seal section
set_library_suggestions set_option show show_term show_term_elab simproc simproc_decl sorry
structure suffices syntax tactic_alt tactic_extension tactic_name tactic_tag termination_by
then theorem throwNamedError throwNamedErrorAt trailing_parser try unif_hint universe unless
unlock_limits unsafe unseal until using variable where while with with_weak_namespace
without_expected_type
_root_ module admit sorryAx native_decide`)

func validName(s string) bool {
	return identRE.MatchString(s) && !slices.Contains(reservedNames, s)
}

func parseRat(s string) (*big.Rat, error) {
	if len(s) <= maxRatLen && ratRE.MatchString(s) {
		if x, ok := new(big.Rat).SetString(s); ok {
			return x, nil
		}
	}
	return nil, fmt.Errorf("invalid rational (expected at most %d characters)", maxRatLen)
}

func decodeSpec(r io.Reader) (Spec, error) {
	var s Spec
	opts := strictjson.Options{MaxBytes: maxSpecBytes, DisallowUnknownFields: true, RejectNulls: true, RejectNullArrayElements: true}
	var raw json.RawMessage
	if err := strictjson.DecodeReader(r, &raw, opts); err != nil {
		return s, err
	}
	if err := strictjson.DecodeBytes(raw, &s, opts); err != nil {
		return s, err
	}
	// encoding/json folds case and collapses absent numeric fields into zero.
	// Check exact keys and presence independently, including sparse monomials.
	var fields map[string]json.RawMessage
	if err := json.Unmarshal(raw, &fields); err != nil {
		return s, err
	}
	required := "dim q"
	optional := "b c"
	switch s.Mode {
	case "quadratic":
	case "schur_split":
		required = "n k u_coeffs q_terms"
		optional = ""
	default:
		return s, fmt.Errorf("mode must be quadratic or schur_split")
	}
	for _, key := range strings.Fields(required) {
		if fields[key] == nil {
			return s, fmt.Errorf("missing %s", key)
		}
	}
	allowed := strings.Fields("mode namespace theorem " + required + " " + optional)
	for key := range fields {
		if !slices.Contains(allowed, key) {
			return s, fmt.Errorf("unexpected %s field %q", s.Mode, key)
		}
	}
	if fields["c"] != nil && s.C == "" || fields["namespace"] != nil && s.Namespace == "" || fields["theorem"] != nil && s.Theorem == "" {
		return s, fmt.Errorf("empty string field")
	}
	if s.Mode == "schur_split" {
		if len(s.QTerms) > maxTerms {
			return s, fmt.Errorf("too many terms")
		}
		var terms []map[string]json.RawMessage
		if err := json.Unmarshal(fields["q_terms"], &terms); err != nil {
			return s, err
		}
		for i, t := range terms {
			if len(t) != 2 || t["coeff"] == nil || t["exponents"] == nil {
				return s, fmt.Errorf("invalid keys in q_terms[%d]", i)
			}
		}
	}
	return s, nil
}

func (s Spec) prepare() (*VerifiedCert, error) {
	if s.Namespace == "" {
		s.Namespace = "Sublemma.Cert.LDLTSOS"
	}
	if s.Theorem == "" {
		s.Theorem = "certified_sos"
	}
	for part := range strings.SplitSeq(s.Namespace, ".") {
		if !validName(part) {
			return nil, fmt.Errorf("invalid Lean namespace")
		}
	}
	if !validName(s.Theorem) || s.Theorem == "weightedSOS_nonneg" || s.Theorem == "Internal" {
		return nil, fmt.Errorf("invalid Lean theorem name")
	}
	m := s.Dim
	switch s.Mode {
	case "quadratic":
		if m < 0 || m > maxDim || len(s.Q) != m || len(s.B) != 0 && len(s.B) != m {
			return nil, fmt.Errorf("invalid quadratic dimensions")
		}
	case "schur_split":
		if s.N < 1 || s.N > maxDim+1 || s.K < 0 || s.K >= s.N || len(s.UCoeffs) > maxDeg+1 || len(s.QTerms) > maxTerms {
			return nil, fmt.Errorf("invalid Schur dimensions, index, degree or term count")
		}
		m = s.N - 1
	default:
		return nil, fmt.Errorf("invalid mode")
	}
	v := &VerifiedCert{Result: Result{Mode: s.Mode, Namespace: s.Namespace, Theorem: s.Theorem}, Q: make([][]*big.Rat, m), A: zeros(m), B: zeros(m)}
	for i := range v.Q {
		v.Q[i] = zeros(m)
	}
	if s.Mode == "quadratic" {
		if s.C == "" {
			s.C = "0"
		}
		c, err := parseRat(s.C)
		if err != nil {
			return nil, err
		}
		v.F = upoly{c}
		for i, row := range s.Q {
			if len(row) != m {
				return nil, fmt.Errorf("q row %d has wrong length", i)
			}
			for j, str := range row {
				x, err := parseRat(str)
				if err != nil {
					return nil, err
				}
				if j < i && x.Cmp(v.Q[j][i]) != 0 {
					return nil, fmt.Errorf("q is not symmetric")
				}
				v.Q[i][j] = x
			}
		}
		for i, str := range s.B {
			x, err := parseRat(str)
			if err != nil {
				return nil, err
			}
			v.B[i] = x
		}
		return v, nil
	}
	v.F = zeros(max(3, len(s.UCoeffs)))
	for i, str := range s.UCoeffs {
		x, err := parseRat(str)
		if err != nil {
			return nil, err
		}
		v.F[i] = x
	}
	for _, term := range s.QTerms {
		if len(term.Exponents) != s.N {
			return nil, fmt.Errorf("wrong exponent count")
		}
		c, err := parseRat(term.Coeff)
		if err != nil {
			return nil, err
		}
		var indices []int
		degree := 0
		for i, e := range term.Exponents {
			if e < 0 {
				return nil, fmt.Errorf("negative exponent")
			}
			if e > 2-degree {
				return nil, fmt.Errorf("Q_DEGREE_EXCEEDS_2")
			}
			degree += e
			if i == s.K {
				continue
			}
			if i > s.K {
				i--
			}
			for range e {
				indices = append(indices, i)
			}
		}
		// Each mixed monomial occurs twice in the symmetric expansion.
		switch len(indices) {
		case 0:
			v.F[degree].Add(v.F[degree], c)
		case 1:
			dst := v.B
			if degree == 2 {
				dst = v.A
			}
			x := dst[indices[0]]
			x.Add(x, c.Quo(c, rat(2)))
		case 2:
			i, j := indices[0], indices[1]
			c.Quo(c, rat(2))
			v.Q[i][j].Add(v.Q[i][j], c)
			v.Q[j][i].Add(v.Q[j][i], c)
		}
	}
	return v, nil
}
