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
	maxJSONDepth      = 128
	maxPrimeCount     = 12
	maxPrimeValue     = 251
	maxCutoff         = 128
	maxLucasTotalBits = 1 << 20
	maxCFSteps        = 100_000
	maxBigIntDigits   = 20_000
	maxLeanFundY      = 4_096
	maxLeanRank       = 4_096
	maxLeanTailGap    = 64
	maxLeanPrimes     = 8
	defaultMaxBytes   = 4_194_304
	schemaVersion     = 1
)

var (
	validID    = regexp.MustCompile(`^[A-Za-z][A-Za-z0-9_]{0,63}$`)
	decimalInt = regexp.MustCompile(`^(0|[1-9][0-9]*)$`)
)

// leanKeywords lists Lean 4 reserved words and proof-escape identifiers that
// must never be accepted as a certificate or theorem identifier.
var leanKeywords = map[string]struct{}{
	"Type": {}, "Prop": {}, "Sort": {}, "theorem": {}, "lemma": {}, "def": {},
	"abbrev": {}, "structure": {}, "class": {}, "instance": {}, "inductive": {},
	"axiom": {}, "sorry": {}, "admit": {}, "import": {}, "namespace": {},
	"section": {}, "end": {}, "open": {}, "variable": {}, "universe": {},
	"private": {}, "protected": {}, "noncomputable": {}, "partial": {},
	"unsafe": {}, "mutual": {}, "where": {}, "by": {}, "fun": {}, "let": {},
	"in": {}, "if": {}, "then": {}, "else": {}, "match": {}, "with": {},
	"do": {}, "return": {}, "for": {}, "while": {}, "have": {}, "show": {},
	"calc": {}, "example": {}, "opaque": {}, "constant": {}, "attribute": {},
	"deriving": {}, "extends": {}, "renaming": {}, "hiding": {}, "exposing": {},
	"macro": {}, "syntax": {}, "elab": {}, "infix": {}, "infixl": {}, "infixr": {},
	"prefix": {}, "postfix": {}, "notation": {}, "set_option": {}, "true": {},
	"false": {}, "native_decide": {},
}

// solveSpec is the input specification for -mode solve.
type solveSpec struct {
	ID     string  `json:"id"`
	Primes []int64 `json:"primes"`
}

// primePower represents a factor p^e in an exact prime factorization.
type primePower struct {
	Prime int64 `json:"prime"`
	Exp   int   `json:"exp"`
}

// cfStep records one exact continued-fraction step of sqrt(D).
type cfStep struct {
	Index int      `json:"index"`
	A     *big.Int `json:"a"`
	P     *big.Int `json:"p"`
	Q     *big.Int `json:"q"`
	Num   *big.Int `json:"num"`
	Den   *big.Int `json:"den"`
}

// lucasEntry records one Lucas power (x_k, y_k) for 1 <= k <= K.
type lucasEntry struct {
	K            int          `json:"k"`
	X            *big.Int     `json:"x"`
	Y            *big.Int     `json:"y"`
	Status       string       `json:"status"` // "hit", "rejected", or "even_x"
	N            *big.Int     `json:"n,omitempty"`
	NFactors     []primePower `json:"n_factors,omitempty"`
	NPlusFactors []primePower `json:"n_plus_1_factors,omitempty"`
	WitnessPrime *big.Int     `json:"witness_prime,omitempty"`
}

// discriminantCert records the fundamental solution, CF trace, and Lucas trace
// for one non-trivial squarefree S-smooth discriminant D.
type discriminantCert struct {
	D       *big.Int     `json:"d"`
	Factors []int64      `json:"factors"`
	X1      *big.Int     `json:"x1"`
	Y1      *big.Int     `json:"y1"`
	CFTrace []cfStep     `json:"cf_trace"`
	Lucas   []lucasEntry `json:"lucas"`
}

// certificate is the full Størmer-Lehmer smooth-gap certificate.
type certificate struct {
	Version       int                `json:"version"`
	ID            string             `json:"id"`
	Primes        []int64            `json:"primes"`
	CutoffK       int                `json:"cutoff_k"`
	Discriminants []discriminantCert `json:"discriminants"`
	Solutions     []*big.Int         `json:"solutions"`
}

// MarshalJSON formats big.Int fields as exact decimal strings in JSON output.
func (c cfStep) MarshalJSON() ([]byte, error) {
	type wire struct {
		Index int    `json:"index"`
		A     string `json:"a"`
		P     string `json:"p"`
		Q     string `json:"q"`
		Num   string `json:"num"`
		Den   string `json:"den"`
	}
	return json.Marshal(wire{
		Index: c.Index,
		A:     bigStr(c.A),
		P:     bigStr(c.P),
		Q:     bigStr(c.Q),
		Num:   bigStr(c.Num),
		Den:   bigStr(c.Den),
	})
}

func (l lucasEntry) MarshalJSON() ([]byte, error) {
	type wire struct {
		K            int           `json:"k"`
		X            string        `json:"x"`
		Y            string        `json:"y"`
		Status       string        `json:"status"`
		N            string        `json:"n,omitempty"`
		NFactors     *[]primePower `json:"n_factors,omitempty"`
		NPlusFactors *[]primePower `json:"n_plus_1_factors,omitempty"`
		WitnessPrime string        `json:"witness_prime,omitempty"`
	}
	w := wire{
		K:      l.K,
		X:      bigStr(l.X),
		Y:      bigStr(l.Y),
		Status: l.Status,
	}
	if l.N != nil {
		w.N = l.N.String()
	}
	if l.Status == "hit" {
		nf := l.NFactors
		if nf == nil {
			nf = []primePower{}
		}
		npf := l.NPlusFactors
		if npf == nil {
			npf = []primePower{}
		}
		w.NFactors = &nf
		w.NPlusFactors = &npf
	}
	if l.WitnessPrime != nil {
		w.WitnessPrime = l.WitnessPrime.String()
	}
	return json.Marshal(w)
}

func (d discriminantCert) MarshalJSON() ([]byte, error) {
	type wire struct {
		D       string       `json:"d"`
		Factors []int64      `json:"factors"`
		X1      string       `json:"x1"`
		Y1      string       `json:"y1"`
		CFTrace []cfStep     `json:"cf_trace"`
		Lucas   []lucasEntry `json:"lucas"`
	}
	return json.Marshal(wire{
		D:       bigStr(d.D),
		Factors: d.Factors,
		X1:      bigStr(d.X1),
		Y1:      bigStr(d.Y1),
		CFTrace: d.CFTrace,
		Lucas:   d.Lucas,
	})
}

func (c certificate) MarshalJSON() ([]byte, error) {
	type wire struct {
		Version       int                `json:"version"`
		ID            string             `json:"id"`
		Primes        []int64            `json:"primes"`
		CutoffK       int                `json:"cutoff_k"`
		Discriminants []discriminantCert `json:"discriminants"`
		Solutions     []string           `json:"solutions"`
	}
	sols := make([]string, len(c.Solutions))
	for i, s := range c.Solutions {
		sols[i] = bigStr(s)
	}
	return json.Marshal(wire{
		Version:       c.Version,
		ID:            c.ID,
		Primes:        c.Primes,
		CutoffK:       c.CutoffK,
		Discriminants: c.Discriminants,
		Solutions:     sols,
	})
}

func bigStr(v *big.Int) string {
	if v == nil {
		return "0"
	}
	return v.String()
}

// decodeStrictJSON parses exactly one JSON value, rejecting invalid UTF-8,
// excessive nesting, duplicate keys (case-insensitively on every object), and
// trailing tokens.
func decodeStrictJSON(raw []byte) (any, error) {
	if !utf8.Valid(raw) {
		return nil, fmt.Errorf("input is not valid UTF-8")
	}
	dec := json.NewDecoder(bytes.NewReader(raw))
	dec.UseNumber()
	val, err := decodeValue(dec, 0)
	if err != nil {
		return nil, err
	}
	if _, err := dec.Token(); err != io.EOF {
		return nil, fmt.Errorf("unexpected trailing JSON token")
	}
	return val, nil
}

func decodeValue(dec *json.Decoder, depth int) (any, error) {
	if depth > maxJSONDepth {
		return nil, fmt.Errorf("JSON nesting exceeds %d", maxJSONDepth)
	}
	tok, err := dec.Token()
	if err != nil {
		return nil, err
	}
	switch tok {
	case json.Delim('{'):
		obj := make(map[string]any)
		seenFold := make(map[string]string)
		for dec.More() {
			kTok, err := dec.Token()
			if err != nil {
				return nil, err
			}
			key, ok := kTok.(string)
			if !ok {
				return nil, fmt.Errorf("expected object key string")
			}
			fold := strings.ToLower(key)
			if prev, exists := seenFold[fold]; exists {
				return nil, fmt.Errorf("duplicate field %q (conflicts with %q)", key, prev)
			}
			seenFold[fold] = key
			val, err := decodeValue(dec, depth+1)
			if err != nil {
				return nil, err
			}
			obj[key] = val
		}
		if _, err := dec.Token(); err != nil {
			return nil, err
		}
		return obj, nil
	case json.Delim('['):
		arr := make([]any, 0)
		for dec.More() {
			item, err := decodeValue(dec, depth+1)
			if err != nil {
				return nil, err
			}
			arr = append(arr, item)
		}
		if _, err := dec.Token(); err != nil {
			return nil, err
		}
		return arr, nil
	default:
		return tok, nil
	}
}

func requireObject(v any, allowed []string, required []string) (map[string]any, error) {
	obj, ok := v.(map[string]any)
	if !ok || obj == nil {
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
	for _, req := range required {
		val, ok := obj[req]
		if !ok {
			return nil, fmt.Errorf("missing required field %q", req)
		}
		if val == nil {
			return nil, fmt.Errorf("field %q must not be null", req)
		}
	}
	return obj, nil
}

// leanReservedIDs lists generated Lean declaration names and prefixes that
// must not collide with user-supplied certificate identifiers.
var leanReservedIDs = map[string]struct{}{
	"PellCert": {}, "IsPrime": {}, "IsSmooth": {},
	"pellPair": {}, "pellX": {}, "pellY": {}, "subsetProds": {},
	"prodFactors": {}, "padicValAux": {}, "padicVal": {}, "padicPow": {},
	"certPrimes": {}, "certCutoffK": {}, "certSolutions": {}, "certDiscriminants": {},
	"checkPrime": {}, "solutions": {},
}

func validateLeanID(id string) error {
	if !validID.MatchString(id) {
		return fmt.Errorf("id %q must match ^[A-Za-z][A-Za-z0-9_]{0,63}$", id)
	}
	if _, bad := leanKeywords[id]; bad {
		return fmt.Errorf("id %q is a reserved Lean keyword", id)
	}
	if _, bad := leanReservedIDs[id]; bad {
		return fmt.Errorf("id %q collides with a generated Lean declaration", id)
	}
	for _, prefix := range []string{"disc_", "sol_sound_", "pell_", "padic"} {
		if strings.HasPrefix(id, prefix) {
			return fmt.Errorf("id %q uses reserved internal prefix %q", id, prefix)
		}
	}
	return nil
}

func parseExactInt(v any, name string, minVal, maxVal int) (int, error) {
	num, ok := v.(json.Number)
	if !ok {
		return 0, fmt.Errorf("%s must be a JSON integer", name)
	}
	s := string(num)
	if !decimalInt.MatchString(s) {
		return 0, fmt.Errorf("%s must be a non-negative integer", name)
	}
	n, err := strconv.Atoi(s)
	if err != nil || n < minVal || n > maxVal {
		return 0, fmt.Errorf("%s must be in [%d, %d]", name, minVal, maxVal)
	}
	return n, nil
}

func parseExactInt64(v any, name string, minVal, maxVal int64) (int64, error) {
	num, ok := v.(json.Number)
	if !ok {
		return 0, fmt.Errorf("%s must be a JSON integer", name)
	}
	s := string(num)
	if !decimalInt.MatchString(s) {
		return 0, fmt.Errorf("%s must be a non-negative integer", name)
	}
	n, err := strconv.ParseInt(s, 10, 64)
	if err != nil || n < minVal || n > maxVal {
		return 0, fmt.Errorf("%s must be in [%d, %d]", name, minVal, maxVal)
	}
	return n, nil
}

func parseNonNegBigInt(v any, name string) (*big.Int, error) {
	var raw string
	switch x := v.(type) {
	case string:
		raw = x
	case json.Number:
		raw = string(x)
	default:
		return nil, fmt.Errorf("%s must be a non-negative integer or decimal string", name)
	}
	if len(raw) == 0 || len(raw) > maxBigIntDigits || !decimalInt.MatchString(raw) {
		return nil, fmt.Errorf("%s must be a canonical non-negative decimal integer (at most %d digits)", name, maxBigIntDigits)
	}
	n, ok := new(big.Int).SetString(raw, 10)
	if !ok {
		return nil, fmt.Errorf("invalid integer for %s", name)
	}
	return n, nil
}

func parsePrimesArray(v any, name string) ([]int64, error) {
	arr, ok := v.([]any)
	if !ok || arr == nil {
		return nil, fmt.Errorf("%s must be a JSON array", name)
	}
	if len(arr) == 0 || len(arr) > maxPrimeCount {
		return nil, fmt.Errorf("%s must have between 1 and %d primes", name, maxPrimeCount)
	}
	out := make([]int64, len(arr))
	for i, item := range arr {
		p, err := parseExactInt64(item, fmt.Sprintf("%s[%d]", name, i), 2, maxPrimeValue)
		if err != nil {
			return nil, err
		}
		if !isPrimeInt64(p) {
			return nil, fmt.Errorf("%s[%d]=%d is not prime", name, i, p)
		}
		if i > 0 && p <= out[i-1] {
			return nil, fmt.Errorf("%s must be strictly increasing (saw %d after %d)", name, p, out[i-1])
		}
		out[i] = p
	}
	return out, nil
}

func parseSolveSpec(raw []byte) (*solveSpec, error) {
	val, err := decodeStrictJSON(raw)
	if err != nil {
		return nil, err
	}
	obj, err := requireObject(val, []string{"id", "primes"}, []string{"id", "primes"})
	if err != nil {
		return nil, err
	}
	id, ok := obj["id"].(string)
	if !ok {
		return nil, fmt.Errorf("id must be a string")
	}
	if err := validateLeanID(id); err != nil {
		return nil, err
	}
	primes, err := parsePrimesArray(obj["primes"], "primes")
	if err != nil {
		return nil, err
	}
	return &solveSpec{ID: id, Primes: primes}, nil
}

func parsePrimePowers(v any, name string) ([]primePower, error) {
	arr, ok := v.([]any)
	if !ok || arr == nil {
		return nil, fmt.Errorf("%s must be a JSON array", name)
	}
	out := make([]primePower, len(arr))
	for i, item := range arr {
		obj, err := requireObject(item, []string{"prime", "exp"}, []string{"prime", "exp"})
		if err != nil {
			return nil, fmt.Errorf("%s[%d]: %w", name, i, err)
		}
		p, err := parseExactInt64(obj["prime"], fmt.Sprintf("%s[%d].prime", name, i), 2, maxPrimeValue)
		if err != nil {
			return nil, err
		}
		e, err := parseExactInt(obj["exp"], fmt.Sprintf("%s[%d].exp", name, i), 1, maxCFSteps)
		if err != nil {
			return nil, err
		}
		if i > 0 && p <= out[i-1].Prime {
			return nil, fmt.Errorf("%s must have strictly increasing primes", name)
		}
		out[i] = primePower{Prime: p, Exp: e}
	}
	return out, nil
}

func parseCertificate(raw []byte) (*certificate, error) {
	val, err := decodeStrictJSON(raw)
	if err != nil {
		return nil, err
	}
	obj, err := requireObject(
		val,
		[]string{"version", "id", "primes", "cutoff_k", "discriminants", "solutions"},
		[]string{"version", "id", "primes", "cutoff_k", "discriminants", "solutions"},
	)
	if err != nil {
		return nil, err
	}
	ver, err := parseExactInt(obj["version"], "version", schemaVersion, schemaVersion)
	if err != nil {
		return nil, err
	}
	id, ok := obj["id"].(string)
	if !ok {
		return nil, fmt.Errorf("id must be a string")
	}
	if err := validateLeanID(id); err != nil {
		return nil, err
	}
	primes, err := parsePrimesArray(obj["primes"], "primes")
	if err != nil {
		return nil, err
	}
	cutoffK, err := parseExactInt(obj["cutoff_k"], "cutoff_k", 1, maxCutoff)
	if err != nil {
		return nil, err
	}
	discRaw, ok := obj["discriminants"].([]any)
	if !ok || discRaw == nil {
		return nil, fmt.Errorf("discriminants must be a JSON array")
	}
	discs := make([]discriminantCert, len(discRaw))
	for i, item := range discRaw {
		dObj, err := requireObject(
			item,
			[]string{"d", "factors", "x1", "y1", "cf_trace", "lucas"},
			[]string{"d", "factors", "x1", "y1", "cf_trace", "lucas"},
		)
		if err != nil {
			return nil, fmt.Errorf("discriminants[%d]: %w", i, err)
		}
		dVal, err := parseNonNegBigInt(dObj["d"], fmt.Sprintf("discriminants[%d].d", i))
		if err != nil {
			return nil, err
		}
		factors, err := parsePrimesArray(dObj["factors"], fmt.Sprintf("discriminants[%d].factors", i))
		if err != nil {
			return nil, err
		}
		x1, err := parseNonNegBigInt(dObj["x1"], fmt.Sprintf("discriminants[%d].x1", i))
		if err != nil {
			return nil, err
		}
		y1, err := parseNonNegBigInt(dObj["y1"], fmt.Sprintf("discriminants[%d].y1", i))
		if err != nil {
			return nil, err
		}
		cfRaw, ok := dObj["cf_trace"].([]any)
		if !ok || cfRaw == nil || len(cfRaw) == 0 || len(cfRaw) > maxCFSteps {
			return nil, fmt.Errorf("discriminants[%d].cf_trace must be a non-empty array of at most %d steps", i, maxCFSteps)
		}
		cf := make([]cfStep, len(cfRaw))
		for j, stepItem := range cfRaw {
			sObj, err := requireObject(
				stepItem,
				[]string{"index", "a", "p", "q", "num", "den"},
				[]string{"index", "a", "p", "q", "num", "den"},
			)
			if err != nil {
				return nil, fmt.Errorf("discriminants[%d].cf_trace[%d]: %w", i, j, err)
			}
			idx, err := parseExactInt(sObj["index"], fmt.Sprintf("discriminants[%d].cf_trace[%d].index", i, j), 0, maxCFSteps)
			if err != nil {
				return nil, err
			}
			a, err := parseNonNegBigInt(sObj["a"], fmt.Sprintf("discriminants[%d].cf_trace[%d].a", i, j))
			if err != nil {
				return nil, err
			}
			pVal, err := parseNonNegBigInt(sObj["p"], fmt.Sprintf("discriminants[%d].cf_trace[%d].p", i, j))
			if err != nil {
				return nil, err
			}
			qVal, err := parseNonNegBigInt(sObj["q"], fmt.Sprintf("discriminants[%d].cf_trace[%d].q", i, j))
			if err != nil {
				return nil, err
			}
			num, err := parseNonNegBigInt(sObj["num"], fmt.Sprintf("discriminants[%d].cf_trace[%d].num", i, j))
			if err != nil {
				return nil, err
			}
			den, err := parseNonNegBigInt(sObj["den"], fmt.Sprintf("discriminants[%d].cf_trace[%d].den", i, j))
			if err != nil {
				return nil, err
			}
			cf[j] = cfStep{Index: idx, A: a, P: pVal, Q: qVal, Num: num, Den: den}
		}
		lucasRaw, ok := dObj["lucas"].([]any)
		if !ok || lucasRaw == nil || len(lucasRaw) == 0 || len(lucasRaw) > maxCutoff {
			return nil, fmt.Errorf("discriminants[%d].lucas must be a non-empty array", i)
		}
		lucas := make([]lucasEntry, len(lucasRaw))
		for j, lItem := range lucasRaw {
			lObj, err := requireObject(
				lItem,
				[]string{"k", "x", "y", "status", "n", "n_factors", "n_plus_1_factors", "witness_prime"},
				[]string{"k", "x", "y", "status"},
			)
			if err != nil {
				return nil, fmt.Errorf("discriminants[%d].lucas[%d]: %w", i, j, err)
			}
			kVal, err := parseExactInt(lObj["k"], fmt.Sprintf("discriminants[%d].lucas[%d].k", i, j), 1, maxCutoff)
			if err != nil {
				return nil, err
			}
			xVal, err := parseNonNegBigInt(lObj["x"], fmt.Sprintf("discriminants[%d].lucas[%d].x", i, j))
			if err != nil {
				return nil, err
			}
			yVal, err := parseNonNegBigInt(lObj["y"], fmt.Sprintf("discriminants[%d].lucas[%d].y", i, j))
			if err != nil {
				return nil, err
			}
			status, ok := lObj["status"].(string)
			if !ok {
				return nil, fmt.Errorf("discriminants[%d].lucas[%d].status must be a string", i, j)
			}
			entry := lucasEntry{K: kVal, X: xVal, Y: yVal, Status: status}
			switch status {
			case "even_x":
				for _, forbidden := range []string{"n", "n_factors", "n_plus_1_factors", "witness_prime"} {
					if _, present := lObj[forbidden]; present {
						return nil, fmt.Errorf("discriminants[%d].lucas[%d]: field %q not allowed for even_x", i, j, forbidden)
					}
				}
			case "hit":
				if _, present := lObj["witness_prime"]; present {
					return nil, fmt.Errorf("discriminants[%d].lucas[%d]: witness_prime not allowed for hit", i, j)
				}
				for _, req := range []string{"n", "n_factors", "n_plus_1_factors"} {
					if val, ok := lObj[req]; !ok || val == nil {
						return nil, fmt.Errorf("discriminants[%d].lucas[%d]: %q required for hit", i, j, req)
					}
				}
				entry.N, err = parseNonNegBigInt(lObj["n"], fmt.Sprintf("discriminants[%d].lucas[%d].n", i, j))
				if err != nil {
					return nil, err
				}
				entry.NFactors, err = parsePrimePowers(lObj["n_factors"], fmt.Sprintf("discriminants[%d].lucas[%d].n_factors", i, j))
				if err != nil {
					return nil, err
				}
				entry.NPlusFactors, err = parsePrimePowers(lObj["n_plus_1_factors"], fmt.Sprintf("discriminants[%d].lucas[%d].n_plus_1_factors", i, j))
				if err != nil {
					return nil, err
				}
			case "rejected":
				for _, forbidden := range []string{"n_factors", "n_plus_1_factors"} {
					if _, present := lObj[forbidden]; present {
						return nil, fmt.Errorf("discriminants[%d].lucas[%d]: field %q not allowed for rejected", i, j, forbidden)
					}
				}
				for _, req := range []string{"n", "witness_prime"} {
					if val, ok := lObj[req]; !ok || val == nil {
						return nil, fmt.Errorf("discriminants[%d].lucas[%d]: %q required for rejected", i, j, req)
					}
				}
				entry.N, err = parseNonNegBigInt(lObj["n"], fmt.Sprintf("discriminants[%d].lucas[%d].n", i, j))
				if err != nil {
					return nil, err
				}
				entry.WitnessPrime, err = parseNonNegBigInt(lObj["witness_prime"], fmt.Sprintf("discriminants[%d].lucas[%d].witness_prime", i, j))
				if err != nil {
					return nil, err
				}
			default:
				return nil, fmt.Errorf("discriminants[%d].lucas[%d]: invalid status %q", i, j, status)
			}
			lucas[j] = entry
		}
		discs[i] = discriminantCert{
			D:       dVal,
			Factors: factors,
			X1:      x1,
			Y1:      y1,
			CFTrace: cf,
			Lucas:   lucas,
		}
	}
	solsRaw, ok := obj["solutions"].([]any)
	if !ok || solsRaw == nil {
		return nil, fmt.Errorf("solutions must be a JSON array")
	}
	sols := make([]*big.Int, len(solsRaw))
	for i, item := range solsRaw {
		sVal, err := parseNonNegBigInt(item, fmt.Sprintf("solutions[%d]", i))
		if err != nil {
			return nil, err
		}
		sols[i] = sVal
	}
	return &certificate{
		Version:       ver,
		ID:            id,
		Primes:        primes,
		CutoffK:       cutoffK,
		Discriminants: discs,
		Solutions:     sols,
	}, nil
}
