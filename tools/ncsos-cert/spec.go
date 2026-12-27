package main

import (
	"bytes"
	"errors"
	"fmt"
	"math/big"
	"strings"

	"github.com/1-13rm0d/sublemma/tools/internal/certkit"
)

const (
	modeBound      = "bound"
	modeRefutation = "refutation"

	dirUpper = "upper"
	dirLower = "lower"

	relInvolution  = "involution"
	relProjector   = "projector"
	relCommute     = "commute"
	relAnticommute = "anticommute"
	relZeroProduct = "zero_product"
	relPoly        = "poly"
)

// Generator declares one element of the noncommutative *-algebra alphabet.
type Generator struct {
	Name        string
	Party       string
	SelfAdjoint bool
	AdjointName string
	AdjointIdx  int
}

// Relation declares a two-sided ideal generator r_k = 0 in the *-algebra.
type Relation struct {
	Kind string
	Name string
	A    int
	B    int
	Poly NCPoly
}

// GramBlock declares a rational LDL^T PSD Gram matrix over an ordered word basis.
type GramBlock struct {
	Basis  []Word
	L      [][]*big.Rat // m x r
	D      []*big.Rat   // length r
	Matrix [][]*big.Rat // optional m x m; if non-nil must be symmetric and == L D L^T
}

// WeightedSquare declares an explicit Hermitian square weight * poly^* * poly.
type WeightedSquare struct {
	Weight *big.Rat
	Poly   NCPoly
}

// IdealMultiplier declares an explicit two-sided ideal term left * rel[RelIdx] * right.
type IdealMultiplier struct {
	RelIdx int
	Left   NCPoly
	Right  NCPoly
}

// AttainmentSpec declares an optional exact finite-dimensional quantum strategy
// attaining the certified bound in Q[a, b] / (a^2 - d1, b^2 - d2).
type AttainmentSpec struct {
	Dim             int
	Radicals        []*big.Int // length 0, 1, or 2; each > 0
	Operators       []QuadMat  // indexed by generator index
	DensityMatrix   QuadMat
	HasLinearObj    bool
	LinearObjective NCPoly
	LinearValue     QuadRat
}

// Spec is a parsed, schema-validated Noncommutative SOS / NPA certificate spec.
type Spec struct {
	Version          int
	Mode             string
	TheoremName      string
	Direction        string
	Bound            *big.Rat
	Generators       []Generator
	GenIndex         map[string]int
	AdjMap           []int
	Relations        []Relation
	Objective        NCPoly
	GramBlocks       []GramBlock
	Squares          []WeightedSquare
	IdealMultipliers []IdealMultiplier
	Attainment       *AttainmentSpec
}

// ParseSpec decodes and strictly validates a JSON certificate spec.
func ParseSpec(raw []byte, maxBytes int64) (*Spec, error) {
	val, err := certkit.DecodeJSON(bytes.NewReader(raw), maxBytes, certkit.DefaultMaxJSONDepth)
	if err != nil {
		return nil, err
	}
	root, ok := val.(map[string]any)
	if !ok {
		return nil, errors.New("root JSON value must be an object")
	}
	allowedRoot := map[string]struct{}{
		"version": {}, "mode": {}, "theorem_name": {}, "direction": {}, "bound": {},
		"generators": {}, "relations": {}, "objective": {}, "gram_blocks": {},
		"squares": {}, "ideal_multipliers": {}, "attainment": {},
	}
	if err := checkAllowedKeys(root, allowedRoot, "root"); err != nil {
		return nil, err
	}

	ver, err := parseStrictIntField(root, "version", 1, 1)
	if err != nil {
		return nil, err
	}
	mode, err := parseRequiredString(root, "mode")
	if err != nil {
		return nil, err
	}
	if mode != modeBound && mode != modeRefutation {
		return nil, fmt.Errorf("mode: unsupported value %q (want %q or %q)", mode, modeBound, modeRefutation)
	}
	theoremName, err := parseRequiredString(root, "theorem_name")
	if err != nil {
		return nil, err
	}
	if err := validateNCSOSTheoremName(theoremName); err != nil {
		return nil, err
	}

	gens, genIndex, adjMap, err := parseGenerators(root["generators"])
	if err != nil {
		return nil, err
	}

	var rels []Relation
	if rawRels, has := root["relations"]; has {
		rels, err = parseRelations(rawRels, gens, genIndex)
		if err != nil {
			return nil, err
		}
	}

	spec := &Spec{
		Version:     ver,
		Mode:        mode,
		TheoremName: theoremName,
		Generators:  gens,
		GenIndex:    genIndex,
		AdjMap:      adjMap,
		Relations:   rels,
	}

	if mode == modeBound {
		dir, err := parseRequiredString(root, "direction")
		if err != nil {
			return nil, err
		}
		if dir != dirUpper && dir != dirLower {
			return nil, fmt.Errorf("direction: unsupported value %q (want %q or %q)", dir, dirUpper, dirLower)
		}
		boundRaw, exists := root["bound"]
		if !exists {
			return nil, errors.New("bound is required for mode \"bound\"")
		}
		bound, err := certkit.ParseRat(boundRaw, "bound", MaxInputDigits, MaxBitLen)
		if err != nil {
			return nil, err
		}
		objRaw, exists := root["objective"]
		if !exists {
			return nil, errors.New("objective is required for mode \"bound\"")
		}
		obj, err := parseNCPoly(objRaw, "objective", genIndex)
		if err != nil {
			return nil, err
		}
		spec.Direction = dir
		spec.Bound = bound
		spec.Objective = obj
	} else {
		if _, has := root["direction"]; has {
			return nil, errors.New("direction is not allowed for mode \"refutation\"")
		}
		if _, has := root["bound"]; has {
			return nil, errors.New("bound is not allowed for mode \"refutation\"")
		}
		if _, has := root["objective"]; has {
			return nil, errors.New("objective is not allowed for mode \"refutation\"")
		}
		if _, has := root["attainment"]; has {
			return nil, errors.New("attainment is not allowed for mode \"refutation\"")
		}
	}

	if rawBlocks, has := root["gram_blocks"]; has {
		blocks, err := parseGramBlocks(rawBlocks, genIndex)
		if err != nil {
			return nil, err
		}
		spec.GramBlocks = blocks
	}
	if rawSquares, has := root["squares"]; has {
		squares, err := parseSquares(rawSquares, genIndex)
		if err != nil {
			return nil, err
		}
		spec.Squares = squares
	}
	if rawMults, has := root["ideal_multipliers"]; has {
		mults, err := parseIdealMultipliers(rawMults, len(rels), genIndex)
		if err != nil {
			return nil, err
		}
		spec.IdealMultipliers = mults
	}
	if rawAtt, has := root["attainment"]; has {
		att, err := parseAttainment(rawAtt, gens, genIndex)
		if err != nil {
			return nil, err
		}
		spec.Attainment = att
	}

	return spec, nil
}

func checkAllowedKeys(obj map[string]any, allowed map[string]struct{}, ctx string) error {
	for k := range obj {
		if _, ok := allowed[k]; !ok {
			return fmt.Errorf("%s: unknown field %q", ctx, k)
		}
	}
	return nil
}

func parseRequiredString(obj map[string]any, key string) (string, error) {
	v, ok := obj[key]
	if !ok {
		return "", fmt.Errorf("%s: missing required field", key)
	}
	s, ok := v.(string)
	if !ok || s == "" {
		return "", fmt.Errorf("%s: must be a non-empty string", key)
	}
	return s, nil
}

func parseOptionalString(obj map[string]any, key string) (string, bool, error) {
	v, ok := obj[key]
	if !ok {
		return "", false, nil
	}
	s, ok := v.(string)
	if !ok {
		return "", true, fmt.Errorf("%s: must be a string", key)
	}
	return s, true, nil
}

func parseStrictIntField(obj map[string]any, key string, minVal, maxVal int) (int, error) {
	v, ok := obj[key]
	if !ok {
		return 0, fmt.Errorf("%s: missing required integer field", key)
	}
	z, err := certkit.ParseBigInt(v, key, 16, 64)
	if err != nil {
		return 0, err
	}
	if !z.IsInt64() {
		return 0, fmt.Errorf("%s: integer out of range", key)
	}
	n := int(z.Int64())
	if n < minVal || n > maxVal {
		return 0, fmt.Errorf("%s: value %d outside [%d, %d]", key, n, minVal, maxVal)
	}
	return n, nil
}

func parseGenerators(raw any) ([]Generator, map[string]int, []int, error) {
	arr, ok := raw.([]any)
	if !ok {
		return nil, nil, nil, errors.New("generators: must be a non-empty array")
	}
	if len(arr) == 0 || len(arr) > MaxAlphabetSize {
		return nil, nil, nil, fmt.Errorf("generators: count %d outside [1, %d]", len(arr), MaxAlphabetSize)
	}
	allowed := map[string]struct{}{
		"name": {}, "party": {}, "self_adjoint": {}, "adjoint": {},
	}
	gens := make([]Generator, len(arr))
	genIndex := make(map[string]int, len(arr))
	for i, item := range arr {
		obj, ok := item.(map[string]any)
		if !ok {
			return nil, nil, nil, fmt.Errorf("generators[%d]: must be an object", i)
		}
		if err := checkAllowedKeys(obj, allowed, fmt.Sprintf("generators[%d]", i)); err != nil {
			return nil, nil, nil, err
		}
		name, err := parseRequiredString(obj, "name")
		if err != nil {
			return nil, nil, nil, fmt.Errorf("generators[%d].%v", i, err)
		}
		if err := certkit.ValidateLeanIdent(name, fmt.Sprintf("generators[%d].name", i)); err != nil {
			return nil, nil, nil, err
		}
		if _, dup := genIndex[name]; dup {
			return nil, nil, nil, fmt.Errorf("generators[%d]: duplicate generator name %q", i, name)
		}
		party, _, err := parseOptionalString(obj, "party")
		if err != nil {
			return nil, nil, nil, fmt.Errorf("generators[%d].%v", i, err)
		}
		if len(party) > 64 {
			return nil, nil, nil, fmt.Errorf("generators[%d].party: length exceeds 64", i)
		}
		saRaw, hasSA := obj["self_adjoint"]
		adjName, hasAdj, err := parseOptionalString(obj, "adjoint")
		if err != nil {
			return nil, nil, nil, fmt.Errorf("generators[%d].%v", i, err)
		}
		if hasSA && hasAdj {
			return nil, nil, nil, fmt.Errorf("generators[%d]: specify either self_adjoint or adjoint, not both", i)
		}
		selfAdj := false
		if hasSA {
			b, ok := saRaw.(bool)
			if !ok {
				return nil, nil, nil, fmt.Errorf("generators[%d].self_adjoint: must be boolean", i)
			}
			selfAdj = b
		}
		if !selfAdj && !hasAdj {
			return nil, nil, nil, fmt.Errorf("generators[%d]: must set self_adjoint=true or specify adjoint", i)
		}
		if hasAdj && adjName == "" {
			return nil, nil, nil, fmt.Errorf("generators[%d].adjoint: must be non-empty", i)
		}
		genIndex[name] = i
		gens[i] = Generator{
			Name:        name,
			Party:       party,
			SelfAdjoint: selfAdj,
			AdjointName: adjName,
		}
	}

	adjMap := make([]int, len(gens))
	for i := range gens {
		if gens[i].SelfAdjoint {
			gens[i].AdjointIdx = i
			adjMap[i] = i
		} else {
			idx, ok := genIndex[gens[i].AdjointName]
			if !ok {
				return nil, nil, nil, fmt.Errorf("generators[%d].adjoint: unknown generator %q", i, gens[i].AdjointName)
			}
			gens[i].AdjointIdx = idx
			adjMap[i] = idx
		}
	}
	for i := range gens {
		if adjMap[adjMap[i]] != i {
			return nil, nil, nil, fmt.Errorf("generators[%d]: adjoint involution violated (%s* = %s, (%s)* = %s)",
				i, gens[i].Name, gens[adjMap[i]].Name, gens[adjMap[i]].Name, gens[adjMap[adjMap[i]]].Name)
		}
	}
	return gens, genIndex, adjMap, nil
}

var ncsosReservedDecls = []string{
	"StarAlg", "PosState", "Word", "Poly",
	"evalWord", "evalPoly", "scalePoly", "mulTermPoly", "mulPoly", "starPoly",
	"wordCmp", "insertTerm", "canonInsertAll", "canonPoly",
	"sosTerm", "idealTerm", "foldSOS", "foldIdeal", "foldSOSChunks", "foldIdealChunks",
	"wordEqB", "wordEqB_sound", "polyEqB", "polyEqB_sound", "wordCmp_eq",
	"evalWord_append", "evalWord_star", "evalPoly_append", "evalPoly_scale",
	"evalPoly_mulTermPoly", "evalPoly_mul", "evalPoly_star", "evalPoly_insertTerm",
	"evalPoly_canonInsertAll", "evalPoly_canon", "phi_foldSOS_nonneg",
	"evalPoly_foldIdeal_eq", "phi_foldSOSChunks_nonneg", "evalPoly_foldIdealChunks_eq",
	"dotWeighted", "mulLDLT", "transposeMat", "intRowEqB", "intRowEqB_sound",
	"intMatEqB", "intMatEqB_sound",
	"adjGen", "relAt", "objPoly", "lhsPoly", "sosChunks", "idealChunks",
	"free_algebra_identity",
	"QuadInt", "QIMat",
	"qiZero", "qiFromInt", "qiAdd", "qiScale", "qiMul",
	"qiMatZero", "qiMatEye", "qiMatTranspose", "qiMatAdd", "qiMatScale",
	"qiDot", "qiMatMul", "qiMatTrace", "intPow",
	"qiEvalWord", "qiEvalPolyFrom", "qiEvalPolyHom",
	"qiEqB", "qiEqB_sound", "qiRowEqB", "qiRowEqB_sound", "qiMatEqB", "qiMatEqB_sound",
	"attDim", "attD1", "attD2", "attOpDen", "attRhoDen", "attOps", "attRho",
	"attObjPoly", "attLinObjPoly",
}

var ncsosReservedPrefixes = []string{
	"rel_", "sosChunk_", "idealChunk_", "gramMat_", "gramL_", "gramD_",
	"gram_symm_", "gram_ldlt_", "attOp_", "attRelPoly_",
}

func validateNCSOSTheoremName(name string) error {
	if err := certkit.ValidateTheoremName(name, "theorem_name", ncsosReservedDecls); err != nil {
		return err
	}
	for _, pfx := range ncsosReservedPrefixes {
		if strings.HasPrefix(name, pfx) {
			return fmt.Errorf("theorem_name: %q collides with reserved generated prefix %q", name, pfx)
		}
	}
	return nil
}

func parseRelations(raw any, gens []Generator, genIndex map[string]int) ([]Relation, error) {
	if raw == nil {
		return nil, errors.New("relations: must be an array, not null")
	}
	arr, ok := raw.([]any)
	if !ok {
		return nil, errors.New("relations: must be an array")
	}
	if len(arr) > MaxRelations {
		return nil, fmt.Errorf("relations: count %d exceeds limit %d", len(arr), MaxRelations)
	}
	rels := make([]Relation, len(arr))
	for i, item := range arr {
		ctx := fmt.Sprintf("relations[%d]", i)
		obj, ok := item.(map[string]any)
		if !ok {
			return nil, fmt.Errorf("%s: must be an object", ctx)
		}
		kind, err := parseRequiredString(obj, "kind")
		if err != nil {
			return nil, fmt.Errorf("%s.%v", ctx, err)
		}
		switch kind {
		case relInvolution, relProjector:
			if err := checkAllowedKeys(obj, map[string]struct{}{"kind": {}, "gen": {}}, ctx); err != nil {
				return nil, err
			}
			gName, err := parseRequiredString(obj, "gen")
			if err != nil {
				return nil, fmt.Errorf("%s.%v", ctx, err)
			}
			gIdx, ok := genIndex[gName]
			if !ok {
				return nil, fmt.Errorf("%s.gen: unknown generator %q", ctx, gName)
			}
			if !gens[gIdx].SelfAdjoint {
				return nil, fmt.Errorf("%s.gen: %q must be self_adjoint for %s relation", ctx, gName, kind)
			}
			var p NCPoly
			if kind == relInvolution {
				// g*g - 1
				p, err = canonicalizeTerms([]Term{
					{Coeff: big.NewRat(1, 1), Word: Word{gIdx, gIdx}},
					{Coeff: big.NewRat(-1, 1), Word: nil},
				}, MaxPolyTerms, MaxBitLen)
			} else {
				// g*g - g
				p, err = canonicalizeTerms([]Term{
					{Coeff: big.NewRat(1, 1), Word: Word{gIdx, gIdx}},
					{Coeff: big.NewRat(-1, 1), Word: Word{gIdx}},
				}, MaxPolyTerms, MaxBitLen)
			}
			if err != nil {
				return nil, err
			}
			rels[i] = Relation{Kind: kind, A: gIdx, Poly: p}

		case relCommute, relAnticommute, relZeroProduct:
			if err := checkAllowedKeys(obj, map[string]struct{}{"kind": {}, "a": {}, "b": {}}, ctx); err != nil {
				return nil, err
			}
			aName, err := parseRequiredString(obj, "a")
			if err != nil {
				return nil, fmt.Errorf("%s.%v", ctx, err)
			}
			bName, err := parseRequiredString(obj, "b")
			if err != nil {
				return nil, fmt.Errorf("%s.%v", ctx, err)
			}
			aIdx, ok := genIndex[aName]
			if !ok {
				return nil, fmt.Errorf("%s.a: unknown generator %q", ctx, aName)
			}
			bIdx, ok := genIndex[bName]
			if !ok {
				return nil, fmt.Errorf("%s.b: unknown generator %q", ctx, bName)
			}
			if (kind == relCommute || kind == relAnticommute) && aIdx == bIdx {
				return nil, fmt.Errorf("%s: %s requires distinct generators", ctx, kind)
			}
			var terms []Term
			switch kind {
			case relCommute:
				terms = []Term{
					{Coeff: big.NewRat(1, 1), Word: Word{aIdx, bIdx}},
					{Coeff: big.NewRat(-1, 1), Word: Word{bIdx, aIdx}},
				}
			case relAnticommute:
				terms = []Term{
					{Coeff: big.NewRat(1, 1), Word: Word{aIdx, bIdx}},
					{Coeff: big.NewRat(1, 1), Word: Word{bIdx, aIdx}},
				}
			case relZeroProduct:
				terms = []Term{
					{Coeff: big.NewRat(1, 1), Word: Word{aIdx, bIdx}},
				}
			}
			p, err := canonicalizeTerms(terms, MaxPolyTerms, MaxBitLen)
			if err != nil {
				return nil, err
			}
			rels[i] = Relation{Kind: kind, A: aIdx, B: bIdx, Poly: p}

		case relPoly:
			if err := checkAllowedKeys(obj, map[string]struct{}{"kind": {}, "name": {}, "poly": {}}, ctx); err != nil {
				return nil, err
			}
			name, hasName, err := parseOptionalString(obj, "name")
			if err != nil {
				return nil, fmt.Errorf("%s.%v", ctx, err)
			}
			if hasName && name != "" {
				if err := certkit.ValidateLeanIdent(name, ctx+".name"); err != nil {
					return nil, err
				}
			}
			pRaw, ok := obj["poly"]
			if !ok {
				return nil, fmt.Errorf("%s.poly: required for kind \"poly\"", ctx)
			}
			p, err := parseNCPoly(pRaw, ctx+".poly", genIndex)
			if err != nil {
				return nil, err
			}
			if p.IsZero() {
				return nil, fmt.Errorf("%s.poly: relation polynomial must be nonzero", ctx)
			}
			rels[i] = Relation{Kind: kind, Name: name, Poly: p}

		default:
			return nil, fmt.Errorf("%s.kind: unsupported relation kind %q", ctx, kind)
		}
	}
	return rels, nil
}

func parseWord(raw any, ctx string, genIndex map[string]int) (Word, error) {
	arr, ok := raw.([]any)
	if !ok {
		return nil, fmt.Errorf("%s: word must be an array of generator names", ctx)
	}
	if len(arr) > MaxWordLen {
		return nil, fmt.Errorf("%s: word length %d exceeds limit %d", ctx, len(arr), MaxWordLen)
	}
	if len(arr) == 0 {
		return nil, nil
	}
	w := make(Word, len(arr))
	for i, item := range arr {
		name, ok := item.(string)
		if !ok {
			return nil, fmt.Errorf("%s[%d]: generator name must be a string", ctx, i)
		}
		idx, ok := genIndex[name]
		if !ok {
			return nil, fmt.Errorf("%s[%d]: unknown generator %q", ctx, i, name)
		}
		w[i] = idx
	}
	return w, nil
}

func parseNCPoly(raw any, ctx string, genIndex map[string]int) (NCPoly, error) {
	arr, ok := raw.([]any)
	if !ok {
		return polyZero(), fmt.Errorf("%s: polynomial must be an array of terms", ctx)
	}
	if len(arr) > MaxPolyTerms {
		return polyZero(), fmt.Errorf("%s: term count %d exceeds limit %d", ctx, len(arr), MaxPolyTerms)
	}
	allowed := map[string]struct{}{"coeff": {}, "word": {}}
	terms := make([]Term, 0, len(arr))
	for i, item := range arr {
		tCtx := fmt.Sprintf("%s[%d]", ctx, i)
		obj, ok := item.(map[string]any)
		if !ok {
			return polyZero(), fmt.Errorf("%s: term must be an object", tCtx)
		}
		if err := checkAllowedKeys(obj, allowed, tCtx); err != nil {
			return polyZero(), err
		}
		cRaw, hasC := obj["coeff"]
		if !hasC {
			return polyZero(), fmt.Errorf("%s.coeff: required", tCtx)
		}
		c, err := certkit.ParseRat(cRaw, tCtx+".coeff", MaxInputDigits, MaxBitLen)
		if err != nil {
			return polyZero(), err
		}
		wRaw, hasW := obj["word"]
		if !hasW {
			return polyZero(), fmt.Errorf("%s.word: required", tCtx)
		}
		w, err := parseWord(wRaw, tCtx+".word", genIndex)
		if err != nil {
			return polyZero(), err
		}
		terms = append(terms, Term{Coeff: c, Word: w})
	}
	return canonicalizeTerms(terms, MaxPolyTerms, MaxBitLen)
}

func parseGramBlocks(raw any, genIndex map[string]int) ([]GramBlock, error) {
	arr, ok := raw.([]any)
	if !ok {
		return nil, errors.New("gram_blocks: must be an array")
	}
	if len(arr) > MaxGramBlocks {
		return nil, fmt.Errorf("gram_blocks: count %d exceeds limit %d", len(arr), MaxGramBlocks)
	}
	allowed := map[string]struct{}{"basis": {}, "l": {}, "d": {}, "matrix": {}}
	blocks := make([]GramBlock, len(arr))
	for bi, item := range arr {
		ctx := fmt.Sprintf("gram_blocks[%d]", bi)
		obj, ok := item.(map[string]any)
		if !ok {
			return nil, fmt.Errorf("%s: must be an object", ctx)
		}
		if err := checkAllowedKeys(obj, allowed, ctx); err != nil {
			return nil, err
		}
		basisArr, ok := obj["basis"].([]any)
		if !ok || len(basisArr) == 0 || len(basisArr) > MaxGramDim {
			return nil, fmt.Errorf("%s.basis: must be an array of length in [1, %d]", ctx, MaxGramDim)
		}
		m := len(basisArr)
		basis := make([]Word, m)
		for i, wRaw := range basisArr {
			w, err := parseWord(wRaw, fmt.Sprintf("%s.basis[%d]", ctx, i), genIndex)
			if err != nil {
				return nil, err
			}
			basis[i] = w
		}

		dArr, ok := obj["d"].([]any)
		if !ok || len(dArr) == 0 || len(dArr) > MaxGramDim {
			return nil, fmt.Errorf("%s.d: must be an array of length in [1, %d]", ctx, MaxGramDim)
		}
		r := len(dArr)
		dVec := make([]*big.Rat, r)
		for j, v := range dArr {
			rat, err := certkit.ParseRat(v, fmt.Sprintf("%s.d[%d]", ctx, j), MaxInputDigits, MaxBitLen)
			if err != nil {
				return nil, err
			}
			dVec[j] = rat
		}

		lMat, err := parseRatMatrix(obj["l"], ctx+".l", m, r)
		if err != nil {
			return nil, err
		}

		var gMat [][]*big.Rat
		if rawMat, hasMat := obj["matrix"]; hasMat {
			gMat, err = parseRatMatrix(rawMat, ctx+".matrix", m, m)
			if err != nil {
				return nil, err
			}
		}

		blocks[bi] = GramBlock{Basis: basis, L: lMat, D: dVec, Matrix: gMat}
	}
	return blocks, nil
}

func parseRatMatrix(raw any, ctx string, rows, cols int) ([][]*big.Rat, error) {
	rowArr, ok := raw.([]any)
	if !ok || len(rowArr) != rows {
		return nil, fmt.Errorf("%s: must be a %d-row matrix", ctx, rows)
	}
	mat := make([][]*big.Rat, rows)
	for i, rRaw := range rowArr {
		colArr, ok := rRaw.([]any)
		if !ok || len(colArr) != cols {
			return nil, fmt.Errorf("%s[%d]: must have %d columns", ctx, i, cols)
		}
		row := make([]*big.Rat, cols)
		for j, v := range colArr {
			rat, err := certkit.ParseRat(v, fmt.Sprintf("%s[%d][%d]", ctx, i, j), MaxInputDigits, MaxBitLen)
			if err != nil {
				return nil, err
			}
			row[j] = rat
		}
		mat[i] = row
	}
	return mat, nil
}

func parseSquares(raw any, genIndex map[string]int) ([]WeightedSquare, error) {
	arr, ok := raw.([]any)
	if !ok {
		return nil, errors.New("squares: must be an array")
	}
	if len(arr) > MaxSquares {
		return nil, fmt.Errorf("squares: count %d exceeds limit %d", len(arr), MaxSquares)
	}
	allowed := map[string]struct{}{"weight": {}, "poly": {}}
	squares := make([]WeightedSquare, len(arr))
	for i, item := range arr {
		ctx := fmt.Sprintf("squares[%d]", i)
		obj, ok := item.(map[string]any)
		if !ok {
			return nil, fmt.Errorf("%s: must be an object", ctx)
		}
		if err := checkAllowedKeys(obj, allowed, ctx); err != nil {
			return nil, err
		}
		wRaw, hasW := obj["weight"]
		if !hasW {
			return nil, fmt.Errorf("%s.weight: required", ctx)
		}
		w, err := certkit.ParseRat(wRaw, ctx+".weight", MaxInputDigits, MaxBitLen)
		if err != nil {
			return nil, err
		}
		pRaw, hasP := obj["poly"]
		if !hasP {
			return nil, fmt.Errorf("%s.poly: required", ctx)
		}
		p, err := parseNCPoly(pRaw, ctx+".poly", genIndex)
		if err != nil {
			return nil, err
		}
		squares[i] = WeightedSquare{Weight: w, Poly: p}
	}
	return squares, nil
}

func parseIdealMultipliers(raw any, relCount int, genIndex map[string]int) ([]IdealMultiplier, error) {
	arr, ok := raw.([]any)
	if !ok {
		return nil, errors.New("ideal_multipliers: must be an array")
	}
	if len(arr) > MaxIdealMultipliers {
		return nil, fmt.Errorf("ideal_multipliers: count %d exceeds limit %d", len(arr), MaxIdealMultipliers)
	}
	allowed := map[string]struct{}{"relation": {}, "left": {}, "right": {}}
	out := make([]IdealMultiplier, len(arr))
	for i, item := range arr {
		ctx := fmt.Sprintf("ideal_multipliers[%d]", i)
		obj, ok := item.(map[string]any)
		if !ok {
			return nil, fmt.Errorf("%s: must be an object", ctx)
		}
		if err := checkAllowedKeys(obj, allowed, ctx); err != nil {
			return nil, err
		}
		if relCount == 0 {
			return nil, fmt.Errorf("%s.relation: no relations declared", ctx)
		}
		relIdx, err := parseStrictIntField(obj, "relation", 0, relCount-1)
		if err != nil {
			return nil, fmt.Errorf("%s.%v", ctx, err)
		}
		leftRaw, hasL := obj["left"]
		if !hasL {
			return nil, fmt.Errorf("%s.left: required", ctx)
		}
		left, err := parseNCPoly(leftRaw, ctx+".left", genIndex)
		if err != nil {
			return nil, err
		}
		rightRaw, hasR := obj["right"]
		if !hasR {
			return nil, fmt.Errorf("%s.right: required", ctx)
		}
		right, err := parseNCPoly(rightRaw, ctx+".right", genIndex)
		if err != nil {
			return nil, err
		}
		out[i] = IdealMultiplier{RelIdx: relIdx, Left: left, Right: right}
	}
	return out, nil
}

func parseAttainment(raw any, gens []Generator, genIndex map[string]int) (*AttainmentSpec, error) {
	obj, ok := raw.(map[string]any)
	if !ok {
		return nil, errors.New("attainment: must be an object")
	}
	allowed := map[string]struct{}{
		"dim": {}, "radicals": {}, "operators": {}, "density_matrix": {},
		"linear_objective": {}, "linear_value": {},
	}
	if err := checkAllowedKeys(obj, allowed, "attainment"); err != nil {
		return nil, err
	}
	dim, err := parseStrictIntField(obj, "dim", 1, MaxAttainmentDim)
	if err != nil {
		return nil, fmt.Errorf("attainment.%v", err)
	}
	var radicals []*big.Int
	if radRaw, has := obj["radicals"]; has {
		radArr, ok := radRaw.([]any)
		if !ok || len(radArr) > 2 {
			return nil, errors.New("attainment.radicals: must be an array of at most 2 positive integers")
		}
		radicals = make([]*big.Int, len(radArr))
		for i, item := range radArr {
			z, err := certkit.ParseBigInt(item, fmt.Sprintf("attainment.radicals[%d]", i), MaxInputDigits, MaxBitLen)
			if err != nil {
				return nil, err
			}
			if z.Sign() <= 0 {
				return nil, fmt.Errorf("attainment.radicals[%d]: must be positive", i)
			}
			radicals[i] = z
		}
	}
	numRad := len(radicals)

	opsObj, ok := obj["operators"].(map[string]any)
	if !ok {
		return nil, errors.New("attainment.operators: must be an object mapping generator names to dim x dim matrices")
	}
	if len(opsObj) != len(gens) {
		return nil, fmt.Errorf("attainment.operators: expected %d generators, got %d", len(gens), len(opsObj))
	}
	ops := make([]QuadMat, len(gens))
	for name, mRaw := range opsObj {
		gIdx, ok := genIndex[name]
		if !ok {
			return nil, fmt.Errorf("attainment.operators: unknown generator %q", name)
		}
		mat, err := parseQuadMat(mRaw, "attainment.operators."+name, dim, numRad)
		if err != nil {
			return nil, err
		}
		ops[gIdx] = mat
	}

	rhoRaw, hasRho := obj["density_matrix"]
	if !hasRho {
		return nil, errors.New("attainment.density_matrix: required")
	}
	rho, err := parseQuadMat(rhoRaw, "attainment.density_matrix", dim, numRad)
	if err != nil {
		return nil, err
	}

	att := &AttainmentSpec{
		Dim:           dim,
		Radicals:      radicals,
		Operators:     ops,
		DensityMatrix: rho,
	}

	linObjRaw, hasLinObj := obj["linear_objective"]
	linValRaw, hasLinVal := obj["linear_value"]
	if hasLinObj != hasLinVal {
		return nil, errors.New("attainment: linear_objective and linear_value must be provided together")
	}
	if hasLinObj {
		linObj, err := parseNCPoly(linObjRaw, "attainment.linear_objective", genIndex)
		if err != nil {
			return nil, err
		}
		linVal, err := parseQuadRat(linValRaw, "attainment.linear_value", numRad)
		if err != nil {
			return nil, err
		}
		att.HasLinearObj = true
		att.LinearObjective = linObj
		att.LinearValue = linVal
	}

	return att, nil
}

func parseQuadRat(raw any, ctx string, numRad int) (QuadRat, error) {
	// Accept scalar rational (when numRad == 0 or as shorthand for [q,0,0,0]) or array of length 1<<numRad.
	if arr, ok := raw.([]any); ok {
		wantLen := 1 << numRad
		if len(arr) != wantLen {
			return quadRatZero(), fmt.Errorf("%s: expected array of length %d for %d radicals, got %d", ctx, wantLen, numRad, len(arr))
		}
		out := quadRatZero()
		for i, v := range arr {
			r, err := certkit.ParseRat(v, fmt.Sprintf("%s[%d]", ctx, i), MaxInputDigits, MaxBitLen)
			if err != nil {
				return quadRatZero(), err
			}
			out.C[i] = r
		}
		return out, nil
	}
	r, err := certkit.ParseRat(raw, ctx, MaxInputDigits, MaxBitLen)
	if err != nil {
		return quadRatZero(), err
	}
	return quadRatFromRat(r), nil
}

func parseQuadMat(raw any, ctx string, dim, numRad int) (QuadMat, error) {
	rows, ok := raw.([]any)
	if !ok || len(rows) != dim {
		return nil, fmt.Errorf("%s: must be a %dx%d matrix", ctx, dim, dim)
	}
	mat := make(QuadMat, dim)
	for i, rRaw := range rows {
		cols, ok := rRaw.([]any)
		if !ok || len(cols) != dim {
			return nil, fmt.Errorf("%s[%d]: must have %d columns", ctx, i, dim)
		}
		row := make([]QuadRat, dim)
		for j, v := range cols {
			q, err := parseQuadRat(v, fmt.Sprintf("%s[%d][%d]", ctx, i, j), numRad)
			if err != nil {
				return nil, err
			}
			row[j] = q
		}
		mat[i] = row
	}
	return mat, nil
}
