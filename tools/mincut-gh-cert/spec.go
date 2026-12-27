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
)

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
_root_ register_simp_attr checked constant constants prelude run_tac ofReduceBool ofReduceNat trustCompiler Internal mincut_sound gomory_hu_sound module admit sorryAx native_decide`)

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
	required := "mode num_vertices edges "
	switch s.Mode {
	case "mincut":
		required += "s t flow cut"
	case "gomory-hu":
		required += "terminals tree_edges"
	default:
		return s, fmt.Errorf("invalid mode")
	}
	for _, k := range strings.Fields(required) {
		if fields[k] == nil {
			return s, fmt.Errorf("missing %s", k)
		}
	}
	for k := range fields {
		if !slices.Contains(strings.Fields(required+" namespace theorem"), k) {
			return s, fmt.Errorf("unexpected field %q", k)
		}
	}
	for k, keys := range map[string]string{"edges": "u v cap", "tree_edges": "u v label flow cut"} {
		if fields[k] == nil {
			continue
		}
		var rows []map[string]json.RawMessage
		if err := json.Unmarshal(fields[k], &rows); err != nil {
			return s, err
		}
		names := strings.Fields(keys)
		for i, row := range rows {
			for _, name := range names {
				if len(row) != len(names) || row[name] == nil {
					return s, fmt.Errorf("invalid keys in %s[%d]", k, i)
				}
			}
		}
	}
	if fields["namespace"] == nil {
		s.Namespace = "Sublemma.Cert.MinCut"
	}
	if fields["theorem"] == nil {
		s.Theorem = "certified_cut"
	}
	for part := range strings.SplitSeq(s.Namespace, ".") {
		if !validName(part) || len(s.Namespace) > 256 {
			return s, fmt.Errorf("invalid namespace")
		}
	}
	if !validName(s.Theorem) || len(s.Theorem) > 128 {
		return s, fmt.Errorf("invalid theorem")
	}
	return s, nil
}

type Spec struct {
	Mode      string    `json:"mode"`
	Namespace string    `json:"namespace"`
	Theorem   string    `json:"theorem"`
	N         int       `json:"num_vertices"`
	Edges     []Edge    `json:"edges"`
	S         int       `json:"s"`
	T         int       `json:"t"`
	Flow      []string  `json:"flow"`
	Cut       []int     `json:"cut"`
	Terminals []int     `json:"terminals"`
	Tree      []Witness `json:"tree_edges"`
}

type Edge struct {
	U   int    `json:"u"`
	V   int    `json:"v"`
	Cap string `json:"cap"`
}

type Witness struct {
	U     int      `json:"u"`
	V     int      `json:"v"`
	Label string   `json:"label"`
	Flow  []string `json:"flow"`
	Cut   []int    `json:"cut"`
}
