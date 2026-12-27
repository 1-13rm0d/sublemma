package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"io"
	"math/big"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"unicode/utf8"
)

const (
	maxJSONDepth = 128
	maxNumLen    = 20_000
)

type Spec struct {
	ID                  string
	Mode                string
	TheoremName         string
	Group               *AbelianGroup
	Field               *CycloField
	CharMatrix          [][]Cyclo // nil means use canonical character matrix
	Function            []Cyclo
	FunctionG           []Cyclo
	FourierTransform    []Cyclo
	ExpectedParseval    *Cyclo
	ExpectedConvolution []Cyclo
	CosetCharacter      []int
	ClaimedBound        int
	HasClaimedBound     bool
	Counterexample      [][]int
}

var (
	validID      = regexp.MustCompile(`^[A-Za-z0-9][A-Za-z0-9_.-]{0,127}$`)
	validLeanSeg = regexp.MustCompile(`^[A-Za-z][A-Za-z0-9_]{0,63}$`)
	validIntRe   = regexp.MustCompile(`^-?(0|[1-9][0-9]*)$`)
	validRatRe   = regexp.MustCompile(`^-?(0|[1-9][0-9]*)/([1-9][0-9]*)$`)
)

var leanKeywords = map[string]struct{}{
	"Type": {}, "Prop": {}, "Sort": {},
	"theorem": {}, "lemma": {}, "def": {}, "abbrev": {}, "example": {},
	"structure": {}, "inductive": {}, "class": {}, "instance": {},
	"where": {}, "with": {}, "match": {}, "nomatch": {}, "if": {}, "then": {}, "else": {},
	"let": {}, "in": {}, "fun": {}, "forall": {}, "exists": {}, "by": {},
	"have": {}, "show": {}, "from": {}, "calc": {}, "suffices": {}, "induction": {}, "cases": {}, "rec": {},
	"sorry": {}, "axiom": {}, "admit": {}, "opaque": {}, "constant": {},
	"private": {}, "protected": {}, "public": {}, "local": {}, "scoped": {}, "mutual": {},
	"section": {}, "namespace": {}, "end": {}, "open": {}, "import": {}, "export": {},
	"variable": {}, "universe": {}, "attribute": {}, "deriving": {},
	"macro": {}, "macro_rules": {}, "syntax": {}, "declare_syntax_cat": {}, "elab": {},
	"notation": {}, "infix": {}, "infixl": {}, "infixr": {}, "prefix": {}, "postfix": {},
	"initialize": {}, "builtin_initialize": {},
	"do": {}, "return": {}, "for": {}, "while": {}, "try": {}, "catch": {}, "finally": {}, "mut": {},
	"true": {}, "false": {}, "set_option": {}, "check": {}, "eval": {}, "print": {},
	"reduce": {}, "native_decide": {}, "noncomputable": {}, "partial": {}, "unsafe": {},
	"nonrec": {}, "coinductive": {}, "meta": {}, "at": {}, "this": {}, "throw": {},
	"nofun": {}, "termination_by": {}, "decreasing_by": {}, "elab_rules": {},
	"extends": {}, "hiding": {}, "renaming": {}, "unless": {},
	"binder_predicate": {}, "include": {}, "omit": {},
}

// reservedLeanDecls lists every top-level declaration and namespace emitted by lean.go
// as well as Lean 4 Init/core prelude declarations so a user-supplied theorem_name
// can never collide with generated or prelude Lean declarations.
var reservedLeanDecls = map[string]struct{}{
	// Lean 4 Init / core prelude top-level declarations and namespaces
	"Nat": {}, "Int": {}, "Bool": {}, "List": {}, "Fin": {}, "Array": {}, "String": {}, "Char": {},
	"Unit": {}, "PUnit": {}, "Empty": {}, "PEmpty": {}, "Option": {}, "Sum": {}, "Prod": {},
	"Sigma": {}, "PSigma": {}, "Subtype": {}, "Eq": {}, "HEq": {}, "Ne": {},
	"And": {}, "Or": {}, "Not": {}, "Iff": {}, "True": {}, "False": {}, "Exists": {},
	"LE": {}, "LT": {}, "GE": {}, "GT": {},
	"Add": {}, "Sub": {}, "Mul": {}, "Div": {}, "Mod": {}, "Neg": {}, "Pow": {},
	"HAdd": {}, "HSub": {}, "HMul": {}, "HDiv": {}, "HMod": {}, "HPow": {},
	"Decidable": {}, "DecidableEq": {}, "Inhabited": {}, "Nonempty": {},
	"BEq": {}, "Ord": {}, "Hashable": {}, "Repr": {}, "ToString": {},
	"Functor": {}, "Applicative": {}, "Monad": {}, "Pure": {}, "Bind": {}, "Seq": {},
	"Id": {}, "IO": {}, "BitVec": {},
	"UInt8": {}, "UInt16": {}, "UInt32": {}, "UInt64": {}, "USize": {}, "Float": {},
	"ByteArray": {}, "Subarray": {}, "Range": {}, "Ordering": {},
	"Except": {}, "EStateM": {}, "StateM": {}, "ReaderM": {},
	"OptionT": {}, "StateT": {}, "ReaderT": {}, "ExceptT": {},
	"Lean": {}, "Init": {}, "Std": {},
	// Emitted declarations and namespaces from lean.go
	"Z3": {}, "IsCapSetF3_2": {}, "capSizeF3_2": {}, "IsCapSetF3_1": {}, "capSizeF3_1": {},
	"cycloDegree": {}, "cycloPolyTail": {}, "cycloConjBasis": {},
	"cZero": {}, "cFromInt": {}, "cAdd": {}, "cSub": {}, "cScale": {},
	"cMulX": {}, "cMulAux": {}, "cMul": {}, "cConjAux": {}, "cConj": {}, "cNormSq": {},
	"sumFin": {}, "groupOrder": {}, "matScale": {}, "charMatrixData": {}, "charMat": {},
	"char_row_orthogonality": {}, "char_col_orthogonality": {},
	"fnScale": {}, "fnGScale": {},
	"fnValData": {}, "fnVal": {}, "fnGValData": {}, "fnGVal": {},
	"expectedFHatData": {}, "expectedFHat": {}, "convExpectedData": {}, "convExpected": {},
	"dftVal": {}, "dftGVal": {}, "dftConvVal": {},
	"scale_pos": {}, "dft_verified": {}, "parseval_identity": {}, "fourier_inversion": {},
	"cosetExponent": {}, "cosetFiberData": {}, "cosetFiber": {},
	"zetaPowData": {}, "zetaPow": {}, "coset_restriction": {},
	"groupSubTable": {}, "groupSub": {}, "convVal": {},
	"conv_verified": {}, "convolution_theorem": {}, "parseval_conv": {}, "fourier_inversion_conv": {},
	"sumN": {}, "sumNInt": {}, "sumN_congr": {}, "sumN_add": {}, "sumN_swap": {},
	"sumN_mul_left": {}, "sumN_mul_right": {}, "sumN_conj": {}, "sumN_scale": {},
	"sumN_ite_eq": {}, "sumN_normSq_a": {}, "sumN_scale_one_a": {},
	"chiF3_2": {}, "char_row_orthogonality_f3_2": {}, "char_col_orthogonality_f3_2": {},
	"fHatF3_2": {}, "parseval_f3_2": {},
	"indBool": {}, "bNat": {}, "lineSum": {}, "noLine": {}, "line_le_two": {},
	"normSq_fiber_five": {}, "normSq_fiber_five_neg": {},
	"normSq_fiber_six": {}, "normSq_fiber_six_neg": {},
	"indBool_eq_bNat": {}, "indBool_sq": {}, "cap_bound_f3_2_core": {},
}

func validateLeanIdent(name string) error {
	if name == "" || len(name) > 128 {
		return fmt.Errorf("theorem_name must be 1..128 characters")
	}
	if _, reserved := reservedLeanDecls[name]; reserved {
		return fmt.Errorf("theorem_name %q collides with a generated Lean declaration", name)
	}
	parts := strings.Split(name, ".")
	if _, reserved := reservedLeanDecls[parts[0]]; reserved {
		return fmt.Errorf("theorem_name prefix %q collides with a generated Lean declaration", parts[0])
	}
	for _, seg := range parts {
		if !validLeanSeg.MatchString(seg) {
			return fmt.Errorf("invalid Lean identifier segment %q", seg)
		}
		if _, reserved := leanKeywords[seg]; reserved {
			return fmt.Errorf("theorem_name segment %q is a reserved Lean keyword", seg)
		}
	}
	return nil
}

// decodeJSONStrict reads exactly one JSON value, rejecting duplicate keys
// (case-insensitively on objects) and excessive nesting depth.
func decodeJSONStrict(d *json.Decoder, depth int) (any, error) {
	if depth > maxJSONDepth {
		return nil, fmt.Errorf("JSON nesting exceeds %d", maxJSONDepth)
	}
	tok, err := d.Token()
	if err != nil {
		return nil, err
	}
	switch tok {
	case json.Delim('{'):
		obj := make(map[string]any)
		seenLower := make(map[string]string)
		for d.More() {
			kTok, err := d.Token()
			if err != nil {
				return nil, err
			}
			key, ok := kTok.(string)
			if !ok {
				return nil, fmt.Errorf("expected string object key")
			}
			lower := strings.ToLower(key)
			if prev, exists := seenLower[lower]; exists {
				return nil, fmt.Errorf("duplicate key %q (conflicts with %q)", key, prev)
			}
			seenLower[lower] = key
			val, err := decodeJSONStrict(d, depth+1)
			if err != nil {
				return nil, err
			}
			obj[key] = val
		}
		if _, err := d.Token(); err != nil {
			return nil, err
		}
		return obj, nil
	case json.Delim('['):
		arr := make([]any, 0)
		for d.More() {
			item, err := decodeJSONStrict(d, depth+1)
			if err != nil {
				return nil, err
			}
			arr = append(arr, item)
		}
		if _, err := d.Token(); err != nil {
			return nil, err
		}
		return arr, nil
	default:
		return tok, nil
	}
}

func requireObjectFields(v any, allowed ...string) (map[string]any, error) {
	obj, ok := v.(map[string]any)
	if !ok {
		return nil, fmt.Errorf("expected JSON object")
	}
	var unknown []string
	for k := range obj {
		if !slices.Contains(allowed, k) {
			unknown = append(unknown, k)
		}
	}
	if len(unknown) > 0 {
		slices.Sort(unknown)
		return nil, fmt.Errorf("unknown field %q", unknown[0])
	}
	return obj, nil
}

func parseExactInt(v any, name string, minVal, maxVal int) (int, error) {
	n, ok := v.(json.Number)
	if !ok {
		return 0, fmt.Errorf("%s must be a JSON integer", name)
	}
	raw := string(n)
	if raw == "-0" || !validIntRe.MatchString(raw) {
		return 0, fmt.Errorf("%s must be an exact integer (got %q)", name, raw)
	}
	val, err := strconv.Atoi(raw)
	if err != nil || val < minVal || val > maxVal {
		return 0, fmt.Errorf("%s must be an integer in [%d, %d]", name, minVal, maxVal)
	}
	return val, nil
}

func parseExactRat(v any) (*big.Rat, error) {
	var raw string
	switch x := v.(type) {
	case json.Number:
		raw = string(x)
		if len(raw) > maxNumLen {
			return nil, fmt.Errorf("number exceeds %d characters", maxNumLen)
		}
		if raw == "-0" || !validIntRe.MatchString(raw) {
			return nil, fmt.Errorf("JSON numeric literals must be exact integers (use \"p/q\" strings for rationals; got %q)", raw)
		}
		n, ok := new(big.Int).SetString(raw, 10)
		if !ok {
			return nil, fmt.Errorf("invalid integer %q", raw)
		}
		return new(big.Rat).SetInt(n), nil
	case string:
		raw = x
		if len(raw) > maxNumLen {
			return nil, fmt.Errorf("rational string exceeds %d characters", maxNumLen)
		}
		if raw == "-0" || strings.HasPrefix(raw, "-0/") {
			return nil, fmt.Errorf("negative zero %q is not allowed", raw)
		}
		if validIntRe.MatchString(raw) {
			n, ok := new(big.Int).SetString(raw, 10)
			if !ok {
				return nil, fmt.Errorf("invalid integer string %q", raw)
			}
			return new(big.Rat).SetInt(n), nil
		}
		if validRatRe.MatchString(raw) {
			r, ok := new(big.Rat).SetString(raw)
			if !ok {
				return nil, fmt.Errorf("invalid rational string %q", raw)
			}
			return r, nil
		}
		return nil, fmt.Errorf("expected exact integer or \"p/q\" rational string (got %q)", raw)
	default:
		return nil, fmt.Errorf("expected exact integer or \"p/q\" rational string")
	}
}

func parseCyclo(v any, cf *CycloField) (Cyclo, error) {
	if arr, ok := v.([]any); ok {
		if len(arr) != cf.Phi {
			return Cyclo{}, fmt.Errorf("cyclotomic array must have length %d for Q[zeta_%d], got %d", cf.Phi, cf.Order, len(arr))
		}
		coeffs := make([]*big.Rat, cf.Phi)
		for i, item := range arr {
			r, err := parseExactRat(item)
			if err != nil {
				return Cyclo{}, fmt.Errorf("coeff[%d]: %w", i, err)
			}
			coeffs[i] = r
		}
		return cf.FromCoeffs(coeffs)
	}
	r, err := parseExactRat(v)
	if err != nil {
		return Cyclo{}, err
	}
	return cf.FromRat(r), nil
}

func parseCycloSlice(v any, cf *CycloField, expectedLen int, name string) ([]Cyclo, error) {
	arr, ok := v.([]any)
	if !ok {
		return nil, fmt.Errorf("%s must be a JSON array", name)
	}
	if len(arr) != expectedLen {
		return nil, fmt.Errorf("%s must have length %d, got %d", name, expectedLen, len(arr))
	}
	out := make([]Cyclo, expectedLen)
	for i, item := range arr {
		c, err := parseCyclo(item, cf)
		if err != nil {
			return nil, fmt.Errorf("%s[%d]: %w", name, i, err)
		}
		out[i] = c
	}
	return out, nil
}

func parseGroup(v any) (*AbelianGroup, error) {
	obj, err := requireObjectFields(v, "kind", "order", "prime", "dim", "moduli")
	if err != nil {
		return nil, fmt.Errorf("group: %w", err)
	}
	kind, ok := obj["kind"].(string)
	if !ok || kind == "" {
		return nil, fmt.Errorf("group.kind must be a non-empty string")
	}
	switch kind {
	case "cyclic":
		for _, forbidden := range []string{"prime", "dim", "moduli"} {
			if _, present := obj[forbidden]; present {
				return nil, fmt.Errorf("group.%s is not allowed for kind %q", forbidden, kind)
			}
		}
		order, err := parseExactInt(obj["order"], "group.order", 1, maxGroupOrder)
		if err != nil {
			return nil, err
		}
		return newAbelianGroup(kind, order, 0, 0, nil)
	case "f2_vec":
		for _, forbidden := range []string{"order", "prime", "moduli"} {
			if _, present := obj[forbidden]; present {
				return nil, fmt.Errorf("group.%s is not allowed for kind %q", forbidden, kind)
			}
		}
		dim, err := parseExactInt(obj["dim"], "group.dim", 1, maxDim)
		if err != nil {
			return nil, err
		}
		return newAbelianGroup(kind, 0, 2, dim, nil)
	case "fp_vec":
		for _, forbidden := range []string{"order", "moduli"} {
			if _, present := obj[forbidden]; present {
				return nil, fmt.Errorf("group.%s is not allowed for kind %q", forbidden, kind)
			}
		}
		prime, err := parseExactInt(obj["prime"], "group.prime", 2, maxGroupOrder)
		if err != nil {
			return nil, err
		}
		dim, err := parseExactInt(obj["dim"], "group.dim", 1, maxDim)
		if err != nil {
			return nil, err
		}
		return newAbelianGroup(kind, 0, prime, dim, nil)
	case "product":
		for _, forbidden := range []string{"order", "prime", "dim"} {
			if _, present := obj[forbidden]; present {
				return nil, fmt.Errorf("group.%s is not allowed for kind %q", forbidden, kind)
			}
		}
		rawMods, ok := obj["moduli"].([]any)
		if !ok || len(rawMods) < 1 || len(rawMods) > maxFactors {
			return nil, fmt.Errorf("group.moduli must be an array of 1..%d integers", maxFactors)
		}
		mods := make([]int, len(rawMods))
		for i, item := range rawMods {
			m, err := parseExactInt(item, fmt.Sprintf("group.moduli[%d]", i), 1, maxGroupOrder)
			if err != nil {
				return nil, err
			}
			mods[i] = m
		}
		return newAbelianGroup(kind, 0, 0, 0, mods)
	default:
		return nil, fmt.Errorf("group.kind must be cyclic, f2_vec, fp_vec, or product (got %q)", kind)
	}
}

func parseCoordTuple(v any, g *AbelianGroup, name string) ([]int, error) {
	arr, ok := v.([]any)
	if !ok {
		return nil, fmt.Errorf("%s must be a coordinate array", name)
	}
	if len(arr) != len(g.Moduli) {
		return nil, fmt.Errorf("%s must have %d coordinates, got %d", name, len(g.Moduli), len(arr))
	}
	coords := make([]int, len(arr))
	for i, item := range arr {
		c, err := parseExactInt(item, fmt.Sprintf("%s[%d]", name, i), 0, g.Moduli[i]-1)
		if err != nil {
			return nil, err
		}
		coords[i] = c
	}
	return coords, nil
}

func parseSpec(raw []byte) (*Spec, error) {
	if !utf8.Valid(raw) {
		return nil, fmt.Errorf("spec is not valid UTF-8")
	}
	d := json.NewDecoder(bytes.NewReader(raw))
	d.UseNumber()
	root, err := decodeJSONStrict(d, 0)
	if err != nil {
		return nil, err
	}
	if _, err := d.Token(); err != io.EOF {
		return nil, fmt.Errorf("expected exactly one JSON value (trailing data found)")
	}
	obj, err := requireObjectFields(
		root,
		"id", "mode", "theorem_name", "group",
		"character_matrix", "function", "function_g",
		"fourier_transform", "expected_parseval", "expected_convolution",
		"coset_character", "claimed_bound", "counterexample",
	)
	if err != nil {
		return nil, err
	}

	s := &Spec{}
	idVal, ok := obj["id"].(string)
	if !ok || !validID.MatchString(idVal) {
		return nil, fmt.Errorf("id must match %s", validID.String())
	}
	s.ID = idVal

	modeVal, ok := obj["mode"].(string)
	if !ok || (modeVal != "parseval" && modeVal != "convolution" && modeVal != "cap_bound") {
		return nil, fmt.Errorf("mode must be parseval, convolution, or cap_bound")
	}
	s.Mode = modeVal

	if tnRaw, present := obj["theorem_name"]; present {
		tn, ok := tnRaw.(string)
		if !ok {
			return nil, fmt.Errorf("theorem_name must be a string")
		}
		if err := validateLeanIdent(tn); err != nil {
			return nil, err
		}
		s.TheoremName = tn
	}

	grpRaw, present := obj["group"]
	if !present {
		return nil, fmt.Errorf("missing required field \"group\"")
	}
	s.Group, err = parseGroup(grpRaw)
	if err != nil {
		return nil, err
	}
	s.Field, err = newCycloField(s.Group.Exponent)
	if err != nil {
		return nil, err
	}

	if cmRaw, present := obj["character_matrix"]; present {
		rows, ok := cmRaw.([]any)
		if !ok || len(rows) != s.Group.Order {
			return nil, fmt.Errorf("character_matrix must be a %dx%d array", s.Group.Order, s.Group.Order)
		}
		mat := make([][]Cyclo, s.Group.Order)
		for i, rowRaw := range rows {
			row, err := parseCycloSlice(rowRaw, s.Field, s.Group.Order, fmt.Sprintf("character_matrix[%d]", i))
			if err != nil {
				return nil, err
			}
			mat[i] = row
		}
		s.CharMatrix = mat
	}

	if ccRaw, present := obj["coset_character"]; present {
		if s.Mode == "cap_bound" {
			return nil, fmt.Errorf("coset_character is not valid in cap_bound mode")
		}
		cc, err := parseCoordTuple(ccRaw, s.Group, "coset_character")
		if err != nil {
			return nil, err
		}
		s.CosetCharacter = cc
	}

	switch s.Mode {
	case "parseval":
		for _, forbidden := range []string{"function_g", "expected_convolution", "claimed_bound", "counterexample"} {
			if _, p := obj[forbidden]; p {
				return nil, fmt.Errorf("%s is not valid in parseval mode", forbidden)
			}
		}
		fnRaw, p := obj["function"]
		if !p {
			return nil, fmt.Errorf("missing required field \"function\"")
		}
		s.Function, err = parseCycloSlice(fnRaw, s.Field, s.Group.Order, "function")
		if err != nil {
			return nil, err
		}
		if ftRaw, p := obj["fourier_transform"]; p {
			s.FourierTransform, err = parseCycloSlice(ftRaw, s.Field, s.Group.Order, "fourier_transform")
			if err != nil {
				return nil, err
			}
		}
		if epRaw, p := obj["expected_parseval"]; p {
			ep, err := parseCyclo(epRaw, s.Field)
			if err != nil {
				return nil, fmt.Errorf("expected_parseval: %w", err)
			}
			s.ExpectedParseval = &ep
		}

	case "convolution":
		for _, forbidden := range []string{"fourier_transform", "expected_parseval", "claimed_bound", "counterexample"} {
			if _, p := obj[forbidden]; p {
				return nil, fmt.Errorf("%s is not valid in convolution mode", forbidden)
			}
		}
		fnRaw, p := obj["function"]
		if !p {
			return nil, fmt.Errorf("missing required field \"function\"")
		}
		s.Function, err = parseCycloSlice(fnRaw, s.Field, s.Group.Order, "function")
		if err != nil {
			return nil, err
		}
		fnGRaw, p := obj["function_g"]
		if !p {
			return nil, fmt.Errorf("missing required field \"function_g\"")
		}
		s.FunctionG, err = parseCycloSlice(fnGRaw, s.Field, s.Group.Order, "function_g")
		if err != nil {
			return nil, err
		}
		if ecRaw, p := obj["expected_convolution"]; p {
			s.ExpectedConvolution, err = parseCycloSlice(ecRaw, s.Field, s.Group.Order, "expected_convolution")
			if err != nil {
				return nil, err
			}
		}

	case "cap_bound":
		for _, forbidden := range []string{"function", "function_g", "fourier_transform", "expected_parseval", "expected_convolution"} {
			if _, p := obj[forbidden]; p {
				return nil, fmt.Errorf("%s is not valid in cap_bound mode", forbidden)
			}
		}
		if s.Group.Kind != "fp_vec" || s.Group.Prime != 3 || (s.Group.Dim != 1 && s.Group.Dim != 2) {
			return nil, fmt.Errorf("cap_bound requires group kind fp_vec with prime=3 and dim in {1, 2}")
		}
		cbRaw, p := obj["claimed_bound"]
		if !p {
			return nil, fmt.Errorf("missing required field \"claimed_bound\"")
		}
		cb, err := parseExactInt(cbRaw, "claimed_bound", 0, s.Group.Order)
		if err != nil {
			return nil, err
		}
		s.ClaimedBound = cb
		s.HasClaimedBound = true
		if ceRaw, p := obj["counterexample"]; p {
			arr, ok := ceRaw.([]any)
			if !ok {
				return nil, fmt.Errorf("counterexample must be an array of points")
			}
			pts := make([][]int, len(arr))
			seen := make(map[int]bool, len(arr))
			for i, ptRaw := range arr {
				pt, err := parseCoordTuple(ptRaw, s.Group, fmt.Sprintf("counterexample[%d]", i))
				if err != nil {
					return nil, err
				}
				idx, _ := s.Group.Index(pt)
				if seen[idx] {
					return nil, fmt.Errorf("counterexample contains duplicate point %v", pt)
				}
				seen[idx] = true
				pts[i] = pt
			}
			s.Counterexample = pts
		}
	}

	return s, nil
}
