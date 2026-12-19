package main

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"math"
	"math/big"
	"math/bits"
	"sort"
	"strings"

	"github.com/1-13rm0d/sublemma/tools/internal/strictjson"
)

const (
	defaultFiniteBandChunkSize = 50
	maxFiniteBandChunkSize     = 50
	maxFiniteBandChunks        = 50
	maxPalindromeExponent      = 64
	maxWitnessSearchBound      = 10000
	maxThreeSquareSearchBound  = 300
	maxPrimeSearchSpan         = 100000
	maxPrimeCertValue          = 1_000_000_000
	defaultPrimeCandidateLimit = 16
	maxPrimeCandidateLimit     = 256
	finiteBandOMACapBytes      = 512 * 1024
)

// FiniteBandWitness supplies an explicit witness tuple for one band point n.
type FiniteBandWitness struct {
	N     uint64   `json:"n"`
	Tuple []uint64 `json:"tuple"`
}

// FiniteBandPrime supplies an explicit prime witness p for one band point n.
type FiniteBandPrime struct {
	N uint64 `json:"n"`
	P uint64 `json:"p"`
}

// FiniteBandSpec defines a bounded finite-band OMA proof synthesis request (#1623, #1700).
type FiniteBandSpec struct {
	ID              string              `json:"id"`
	Predicate       string              `json:"predicate"` // "palindrome_free" | "witness_tuple" | "prime_in_interval"
	Min             uint64              `json:"min"`
	Max             uint64              `json:"max"`
	ChunkSize       int                 `json:"chunk_size,omitempty"`
	OMAImport       string              `json:"oma_import,omitempty"`
	TargetNamespace string              `json:"target_namespace,omitempty"`
	TargetName      string              `json:"target_name,omitempty"`
	Exponents       []uint64            `json:"exponents,omitempty"`       // for palindrome_free
	Relation        string              `json:"relation,omitempty"`        // for witness_tuple: "sum_of_two_squares" | "sum_of_three_squares" | "sum_eq_n"
	SearchBound     uint64              `json:"search_bound,omitempty"`    // for witness_tuple search
	Witnesses       []FiniteBandWitness `json:"witnesses,omitempty"`       // optional explicit witnesses
	IntervalKind    string              `json:"interval_kind,omitempty"`   // for prime_in_interval: "cube_plus_n" | "square_plus_n" | "bertrand"
	Primes          []FiniteBandPrime   `json:"primes,omitempty"`          // optional explicit primes
	SelectMode      string              `json:"select_mode,omitempty"`     // for prime_in_interval: "first" (default) | "cheapest"
	CandidateLimit  *int                `json:"candidate_limit,omitempty"` // for prime_in_interval select_mode="cheapest" (1..256, default 16)
}

// FiniteBandCounterexample records the exact failing point when a band fails verification.
type FiniteBandCounterexample struct {
	Point  uint64 `json:"point"`
	Detail string `json:"detail"`
}

// FiniteBandResult is the JSON summary returned by runFiniteBand.
type FiniteBandResult struct {
	ID                 string                    `json:"id"`
	Predicate          string                    `json:"predicate"`
	SpecSHA256         string                    `json:"spec_sha256"`
	Status             string                    `json:"status"` // "proved" | "refuted" | "inconclusive" | "invalid_witness"
	BandMin            uint64                    `json:"band_min"`
	BandMax            uint64                    `json:"band_max"`
	Points             int                       `json:"points"`
	ChunkSize          int                       `json:"chunk_size"`
	ChunkCount         int                       `json:"chunk_count"`
	Counterexample     *FiniteBandCounterexample `json:"counterexample,omitempty"`
	LeanSHA256         string                    `json:"lean_sha256,omitempty"`
	LeanBytes          int                       `json:"lean_bytes,omitempty"`
	BytesPerPoint      int                       `json:"bytes_per_point,omitempty"`
	MaxPointsPer512KiB int                       `json:"max_points_per_512kib,omitempty"`
}

func isqrtUint64(n uint64) uint64 {
	return new(big.Int).Sqrt(new(big.Int).SetUint64(n)).Uint64()
}

func prodTreeFuel(bound uint64) int {
	if bound < 2 {
		return 2
	}
	return bits.Len64(bound) + 2
}

func parseFiniteBandSpec(raw []byte) (*FiniteBandSpec, error) {
	var spec FiniteBandSpec
	if err := strictjson.DecodeBytes(raw, &spec, strictjson.Options{
		DisallowUnknownFields: true,
		RejectNulls:           true,
	}); err != nil {
		return nil, fmt.Errorf("parse finite-band spec: %w", err)
	}
	if !problemID.MatchString(spec.ID) {
		return nil, fmt.Errorf("invalid finite-band id %q", spec.ID)
	}
	if spec.Max < spec.Min {
		return nil, fmt.Errorf("band max (%d) < min (%d)", spec.Max, spec.Min)
	}
	if spec.ChunkSize == 0 {
		spec.ChunkSize = defaultFiniteBandChunkSize
	}
	if spec.ChunkSize < 1 || spec.ChunkSize > maxFiniteBandChunkSize {
		return nil, fmt.Errorf("chunk_size must be in [1, %d] (got %d)", maxFiniteBandChunkSize, spec.ChunkSize)
	}
	diff := spec.Max - spec.Min
	maxRows := uint64(spec.ChunkSize) * uint64(maxFiniteBandChunks)
	if diff >= maxRows {
		return nil, fmt.Errorf("band size exceeds maximum %d rows (%d chunks x %d rows)", maxRows, maxFiniteBandChunks, spec.ChunkSize)
	}
	if spec.OMAImport == "" {
		spec.OMAImport = "Mathlib"
	}
	if !leanName.MatchString(spec.OMAImport) {
		return nil, fmt.Errorf("invalid oma_import %q", spec.OMAImport)
	}
	if spec.TargetNamespace == "" {
		spec.TargetNamespace = "OMA"
	}
	if !leanName.MatchString(spec.TargetNamespace) {
		return nil, fmt.Errorf("invalid target_namespace %q", spec.TargetNamespace)
	}
	if spec.TargetName == "" {
		spec.TargetName = "solution"
	}
	if !identifier.MatchString(spec.TargetName) {
		return nil, fmt.Errorf("invalid target_name %q", spec.TargetName)
	}

	switch spec.Predicate {
	case "palindrome_free":
		if spec.Relation != "" || spec.SearchBound != 0 || len(spec.Witnesses) > 0 || spec.IntervalKind != "" || len(spec.Primes) > 0 || spec.SelectMode != "" || spec.CandidateLimit != nil {
			return nil, fmt.Errorf("palindrome_free does not accept witness_tuple or prime_in_interval fields")
		}
		if len(spec.Exponents) == 0 {
			return nil, fmt.Errorf("palindrome_free requires non-empty exponents")
		}
		seen := make(map[uint64]bool, len(spec.Exponents))
		exps := make([]uint64, 0, len(spec.Exponents))
		for _, e := range spec.Exponents {
			if e == 0 || e > maxPalindromeExponent {
				return nil, fmt.Errorf("palindrome_free exponent %d out of range [1, %d]", e, maxPalindromeExponent)
			}
			if !seen[e] {
				seen[e] = true
				exps = append(exps, e)
			}
		}
		sort.Slice(exps, func(i, j int) bool { return exps[i] < exps[j] })
		spec.Exponents = exps

	case "witness_tuple":
		if len(spec.Exponents) > 0 || spec.IntervalKind != "" || len(spec.Primes) > 0 || spec.SelectMode != "" || spec.CandidateLimit != nil {
			return nil, fmt.Errorf("witness_tuple does not accept palindrome_free or prime_in_interval fields")
		}
		switch spec.Relation {
		case "sum_of_two_squares", "sum_of_three_squares", "sum_eq_n":
		default:
			return nil, fmt.Errorf("unsupported witness_tuple relation %q (expected sum_of_two_squares, sum_of_three_squares, or sum_eq_n)", spec.Relation)
		}
		if len(spec.Witnesses) == 0 {
			maxBound := uint64(maxWitnessSearchBound)
			if spec.Relation == "sum_of_three_squares" {
				maxBound = maxThreeSquareSearchBound
			}
			if spec.SearchBound > maxBound {
				return nil, fmt.Errorf("search_bound %d exceeds max %d for %s", spec.SearchBound, maxBound, spec.Relation)
			}
			if spec.SearchBound == 0 && spec.Relation != "sum_eq_n" && isqrtUint64(spec.Max) > maxBound {
				return nil, fmt.Errorf("max=%d requires sqrt bound %d exceeding max %d for %s (supply explicit witnesses or smaller band)", spec.Max, isqrtUint64(spec.Max), maxBound, spec.Relation)
			}
		}
		seenN := make(map[uint64]bool, len(spec.Witnesses))
		for _, w := range spec.Witnesses {
			if w.N < spec.Min || w.N > spec.Max {
				return nil, fmt.Errorf("witness n=%d outside band [%d, %d]", w.N, spec.Min, spec.Max)
			}
			if seenN[w.N] {
				return nil, fmt.Errorf("duplicate witness entry for n=%d", w.N)
			}
			seenN[w.N] = true
		}

	case "prime_in_interval":
		if len(spec.Exponents) > 0 || spec.Relation != "" || spec.SearchBound != 0 || len(spec.Witnesses) > 0 {
			return nil, fmt.Errorf("prime_in_interval does not accept palindrome_free or witness_tuple fields")
		}
		if spec.IntervalKind == "" {
			spec.IntervalKind = "cube_plus_n"
		}
		switch spec.IntervalKind {
		case "cube_plus_n", "square_plus_n", "bertrand":
		default:
			return nil, fmt.Errorf("unsupported prime_in_interval interval_kind %q", spec.IntervalKind)
		}
		if spec.SelectMode == "" {
			spec.SelectMode = "first"
		}
		if spec.SelectMode != "first" && spec.SelectMode != "cheapest" {
			return nil, fmt.Errorf("unsupported prime_in_interval select_mode %q (expected first or cheapest)", spec.SelectMode)
		}
		if spec.SelectMode == "cheapest" && len(spec.Primes) > 0 {
			return nil, fmt.Errorf("select_mode \"cheapest\" cannot be combined with explicit primes")
		}
		if spec.CandidateLimit != nil {
			if spec.SelectMode != "cheapest" {
				return nil, fmt.Errorf("candidate_limit is only valid when select_mode is \"cheapest\"")
			}
			if *spec.CandidateLimit < 1 || *spec.CandidateLimit > maxPrimeCandidateLimit {
				return nil, fmt.Errorf("candidate_limit %d out of range [1, %d]", *spec.CandidateLimit, maxPrimeCandidateLimit)
			}
		} else if spec.SelectMode == "cheapest" {
			def := defaultPrimeCandidateLimit
			spec.CandidateLimit = &def
		}
		if _, hiMax, err := primeIntervalBounds(spec.IntervalKind, spec.Max); err != nil {
			return nil, err
		} else if hiMax > maxPrimeCertValue {
			return nil, fmt.Errorf("prime_in_interval upper bound %d for max=%d exceeds supported certificate limit %d", hiMax, spec.Max, maxPrimeCertValue)
		}
		seenN := make(map[uint64]bool, len(spec.Primes))
		for _, p := range spec.Primes {
			if p.N < spec.Min || p.N > spec.Max {
				return nil, fmt.Errorf("prime entry n=%d outside band [%d, %d]", p.N, spec.Min, spec.Max)
			}
			if p.P > maxPrimeCertValue {
				return nil, fmt.Errorf("supplied prime p=%d for n=%d exceeds supported certificate limit %d", p.P, p.N, maxPrimeCertValue)
			}
			if seenN[p.N] {
				return nil, fmt.Errorf("duplicate prime entry for n=%d", p.N)
			}
			seenN[p.N] = true
		}

	default:
		return nil, fmt.Errorf("unsupported finite-band predicate %q (expected palindrome_free, witness_tuple, or prime_in_interval)", spec.Predicate)
	}

	return &spec, nil
}

func isDecimalPalindromeBig(n *big.Int) bool {
	s := n.String()
	for i, j := 0, len(s)-1; i < j; i, j = i+1, j-1 {
		if s[i] != s[j] {
			return false
		}
	}
	return true
}

func isPrimeUint64(n uint64) bool {
	if n < 2 {
		return false
	}
	if n%2 == 0 {
		return n == 2
	}
	if n%3 == 0 {
		return n == 3
	}
	for d := uint64(5); d <= n/d; d += 6 {
		if n%d == 0 || n%(d+2) == 0 {
			return false
		}
	}
	return true
}

func primeIntervalBounds(kind string, n uint64) (uint64, uint64, error) {
	switch kind {
	case "cube_plus_n":
		if n > 2642245 {
			return 0, 0, fmt.Errorf("n=%d overflows uint64 cube", n)
		}
		lo := n * n * n
		hi := lo + n
		if hi < lo {
			return 0, 0, fmt.Errorf("n=%d overflows uint64 interval", n)
		}
		return lo, hi, nil
	case "square_plus_n":
		if n > 4294967295 {
			return 0, 0, fmt.Errorf("n=%d overflows uint64 square", n)
		}
		lo := n * n
		hi := lo + n
		if hi < lo {
			return 0, 0, fmt.Errorf("n=%d overflows uint64 interval", n)
		}
		return lo, hi, nil
	case "bertrand":
		if n == 0 || n > math.MaxUint64/2 {
			return 0, 0, fmt.Errorf("n=%d invalid for bertrand interval (n, 2n]", n)
		}
		return n + 1, 2 * n, nil
	default:
		return 0, 0, fmt.Errorf("unknown interval_kind %q", kind)
	}
}

func verifyWitnessTuple(rel string, n uint64, tuple []uint64) bool {
	switch rel {
	case "sum_of_two_squares":
		if len(tuple) != 2 {
			return false
		}
		a, b := new(big.Int).SetUint64(tuple[0]), new(big.Int).SetUint64(tuple[1])
		sum := new(big.Int).Add(new(big.Int).Mul(a, a), new(big.Int).Mul(b, b))
		return sum.Cmp(new(big.Int).SetUint64(n)) == 0
	case "sum_of_three_squares":
		if len(tuple) != 3 {
			return false
		}
		a, b, c := new(big.Int).SetUint64(tuple[0]), new(big.Int).SetUint64(tuple[1]), new(big.Int).SetUint64(tuple[2])
		sum := new(big.Int).Add(new(big.Int).Mul(a, a), new(big.Int).Mul(b, b))
		sum.Add(sum, new(big.Int).Mul(c, c))
		return sum.Cmp(new(big.Int).SetUint64(n)) == 0
	case "sum_eq_n":
		if len(tuple) != 2 {
			return false
		}
		a, b := new(big.Int).SetUint64(tuple[0]), new(big.Int).SetUint64(tuple[1])
		return new(big.Int).Add(a, b).Cmp(new(big.Int).SetUint64(n)) == 0
	default:
		return false
	}
}

func searchWitnessTuple(rel string, n, bound uint64) (tuple []uint64, found bool, exhaustive bool) {
	if rel == "sum_eq_n" {
		a := n / 2
		b := n - a
		if bound == 0 {
			return []uint64{a, b}, true, true
		}
		if a <= bound && b <= bound {
			return []uint64{a, b}, true, true
		}
		return nil, false, false
	}

	fullBound := isqrtUint64(n)
	effBound := fullBound
	exhaustive = true
	if bound > 0 && bound < fullBound {
		effBound = bound
		exhaustive = false
	}

	switch rel {
	case "sum_of_two_squares":
		for a := uint64(0); a <= effBound; a++ {
			rem := n - a*a
			b := isqrtUint64(rem)
			if b <= effBound && b*b == rem {
				return []uint64{a, b}, true, exhaustive
			}
		}
	case "sum_of_three_squares":
		for a := uint64(0); a <= effBound; a++ {
			remA := n - a*a
			maxB := isqrtUint64(remA)
			if effBound < maxB {
				maxB = effBound
			}
			for b := a; b <= maxB; b++ {
				rem := remA - b*b
				c := isqrtUint64(rem)
				if c <= effBound && c*c == rem {
					return []uint64{a, b, c}, true, exhaustive
				}
			}
		}
	}
	return nil, false, exhaustive
}

func solveAndEmitFiniteBand(spec *FiniteBandSpec, rawSpec []byte) (*FiniteBandResult, string, error) {
	specSum := sha256.Sum256(rawSpec)
	span := spec.Max - spec.Min + 1
	points := int(span)
	chunkCount := (points + spec.ChunkSize - 1) / spec.ChunkSize

	res := &FiniteBandResult{
		ID:         spec.ID,
		Predicate:  spec.Predicate,
		SpecSHA256: hex.EncodeToString(specSum[:]),
		Status:     "proved",
		BandMin:    spec.Min,
		BandMax:    spec.Max,
		Points:     points,
		ChunkSize:  spec.ChunkSize,
		ChunkCount: chunkCount,
	}

	var lean string
	switch spec.Predicate {
	case "palindrome_free":
		for off := uint64(0); off < span; off++ {
			x := spec.Min + off
			bx := new(big.Int).SetUint64(x)
			for _, e := range spec.Exponents {
				val := new(big.Int).Exp(bx, new(big.Int).SetUint64(e), nil)
				if isDecimalPalindromeBig(val) {
					res.Status = "refuted"
					res.Counterexample = &FiniteBandCounterexample{
						Point:  x,
						Detail: fmt.Sprintf("x=%d e=%d produces decimal palindrome %s", x, e, val.String()),
					}
					return res, "", nil
				}
			}
		}
		lean = emitPalindromeFreeLean(spec, res.SpecSHA256, span)

	case "witness_tuple":
		witnessByN := make(map[uint64][]uint64, len(spec.Witnesses))
		for _, w := range spec.Witnesses {
			witnessByN[w.N] = w.Tuple
		}
		resolved := make([]FiniteBandWitness, 0, points)
		for off := uint64(0); off < span; off++ {
			n := spec.Min + off
			var tup []uint64
			var ok bool
			exhaustive := true
			if len(spec.Witnesses) > 0 {
				tup, ok = witnessByN[n]
				if !ok {
					res.Status = "invalid_witness"
					res.Counterexample = &FiniteBandCounterexample{
						Point:  n,
						Detail: fmt.Sprintf("missing supplied %s witness for n=%d", spec.Relation, n),
					}
					return res, "", nil
				}
				if !verifyWitnessTuple(spec.Relation, n, tup) {
					res.Status = "invalid_witness"
					res.Counterexample = &FiniteBandCounterexample{
						Point:  n,
						Detail: fmt.Sprintf("invalid supplied %s witness for n=%d", spec.Relation, n),
					}
					return res, "", nil
				}
			} else {
				tup, ok, exhaustive = searchWitnessTuple(spec.Relation, n, spec.SearchBound)
				if !ok || !verifyWitnessTuple(spec.Relation, n, tup) {
					if !exhaustive {
						res.Status = "inconclusive"
						res.Counterexample = &FiniteBandCounterexample{
							Point:  n,
							Detail: fmt.Sprintf("no %s witness found for n=%d within search_bound=%d", spec.Relation, n, spec.SearchBound),
						}
					} else {
						res.Status = "refuted"
						res.Counterexample = &FiniteBandCounterexample{
							Point:  n,
							Detail: fmt.Sprintf("no valid %s witness for n=%d", spec.Relation, n),
						}
					}
					return res, "", nil
				}
			}
			resolved = append(resolved, FiniteBandWitness{N: n, Tuple: tup})
		}
		lean = emitWitnessTupleLean(spec, res.SpecSHA256, resolved)

	case "prime_in_interval":
		supplied := make(map[uint64]uint64, len(spec.Primes))
		for _, row := range spec.Primes {
			supplied[row.N] = row.P
		}
		resolved := make([]FiniteBandPrime, 0, points)
		var maxP uint64
		for off := uint64(0); off < span; off++ {
			n := spec.Min + off
			lo, hi, err := primeIntervalBounds(spec.IntervalKind, n)
			if err != nil {
				return nil, "", err
			}
			var p uint64
			if len(spec.Primes) > 0 {
				var ok bool
				p, ok = supplied[n]
				if !ok {
					res.Status = "invalid_witness"
					res.Counterexample = &FiniteBandCounterexample{
						Point:  n,
						Detail: fmt.Sprintf("missing supplied prime for n=%d", n),
					}
					return res, "", nil
				}
				if p < lo || p > hi {
					res.Status = "invalid_witness"
					res.Counterexample = &FiniteBandCounterexample{
						Point:  n,
						Detail: fmt.Sprintf("supplied p=%d outside [%d, %d] for n=%d", p, lo, hi, n),
					}
					return res, "", nil
				}
				if !isPrimeUint64(p) {
					res.Status = "invalid_witness"
					res.Counterexample = &FiniteBandCounterexample{
						Point:  n,
						Detail: fmt.Sprintf("supplied p=%d is composite for n=%d", p, n),
					}
					return res, "", nil
				}
			} else {
				if hi-lo > maxPrimeSearchSpan {
					return nil, "", fmt.Errorf("interval [%d, %d] for n=%d exceeds max search span %d", lo, hi, n, maxPrimeSearchSpan)
				}
				found := false
				bestCost := 0
				evaluated := 0
				candLimit := defaultPrimeCandidateLimit
				if spec.SelectMode != "cheapest" {
					candLimit = 1
				} else if spec.CandidateLimit != nil && *spec.CandidateLimit >= 1 {
					candLimit = *spec.CandidateLimit
				}
				for candOff := uint64(0); candOff <= hi-lo; candOff++ {
					cand := lo + candOff
					if !isPrimeUint64(cand) {
						continue
					}
					if spec.SelectMode != "cheapest" {
						p = cand
						found = true
						break
					}
					cost := scorePrimeUint64CertCost(cand)
					if !found || cost < bestCost {
						p = cand
						bestCost = cost
						found = true
					}
					evaluated++
					if evaluated >= candLimit {
						break
					}
				}
				if !found {
					res.Status = "refuted"
					res.Counterexample = &FiniteBandCounterexample{
						Point:  n,
						Detail: fmt.Sprintf("no prime in [%d, %d] for n=%d", lo, hi, n),
					}
					return res, "", nil
				}
			}
			if p > maxP {
				maxP = p
			}
			resolved = append(resolved, FiniteBandPrime{N: n, P: p})
		}
		lean = emitPrimeInIntervalLean(spec, res.SpecSHA256, resolved, maxP)
	}

	leanSum := sha256.Sum256([]byte(lean))
	res.LeanSHA256 = hex.EncodeToString(leanSum[:])
	res.LeanBytes = len(lean)
	if res.Points > 0 && res.LeanBytes > 0 {
		res.BytesPerPoint = 1 + (res.LeanBytes-1)/res.Points
		if res.BytesPerPoint > 0 {
			res.MaxPointsPer512KiB = finiteBandOMACapBytes / res.BytesPerPoint
		}
	}
	return res, lean, nil
}

// scorePrimeUint64CertCost deterministically scores a uint64 prime p <= 10^9 by exact
// trial factorization of p - 1, rewarding smooth p - 1 with fewer and smaller factors > 256.
func scorePrimeUint64CertCost(p uint64) int {
	if p <= 2 {
		return 2
	}
	rem := p - 1
	smallCount := 0
	largeCount := 0
	largeBits := 0
	record := func(q uint64) {
		if q <= 256 {
			smallCount++
		} else {
			largeCount++
			largeBits += bits.Len64(q)
		}
	}
	if rem%2 == 0 {
		record(2)
		for rem%2 == 0 {
			rem /= 2
		}
	}
	for d := uint64(3); d <= rem/d; d += 2 {
		if rem%d == 0 {
			record(d)
			for rem%d == 0 {
				rem /= d
			}
		}
	}
	if rem > 1 {
		record(rem)
	}
	return largeCount*200 + largeBits*4 + smallCount*3 + bits.Len64(p)
}

func emitPalindromeFreeLean(spec *FiniteBandSpec, specSHA string, span uint64) string {
	var b strings.Builder
	fmt.Fprintf(&b, "-- arith-witness finite-band spec %s\n", spec.ID)
	fmt.Fprintf(&b, "-- SHA-256 %s\n", specSHA)
	fmt.Fprintf(&b, "-- predicate palindrome_free band [%d, %d] chunk_size %d\n", spec.Min, spec.Max, spec.ChunkSize)
	fmt.Fprintf(&b, "import %s\n\n", spec.OMAImport)

	expStrs := make([]string, len(spec.Exponents))
	for i, e := range spec.Exponents {
		expStrs[i] = fmt.Sprintf("%d", e)
	}
	expList := "[" + strings.Join(expStrs, ", ") + "]"

	b.WriteString("def IsDecimalPalindrome (n : Nat) : Prop :=\n")
	b.WriteString("  (Nat.digits 10 n).reverse = Nat.digits 10 n\n\n")
	b.WriteString("def fbIsDecimalPal (n : Nat) : Bool :=\n")
	b.WriteString("  let ds := Nat.digits 10 n\n")
	b.WriteString("  ds == ds.reverse\n\n")
	fmt.Fprintf(&b, "def fbCheckPalFree (x : Nat) : Bool :=\n")
	fmt.Fprintf(&b, "  (%s : List Nat).all (fun e => !fbIsDecimalPal (x ^ e))\n\n", expList)
	b.WriteString("private def fbCheckRange (lo count : Nat) : Bool :=\n")
	b.WriteString("  (List.range count).all (fun i => fbCheckPalFree (lo + i))\n\n")

	type chunkBounds struct {
		lo  uint64
		cnt uint64
	}
	var chunks []chunkBounds
	cs := uint64(spec.ChunkSize)
	for off := uint64(0); off < span; off += cs {
		cnt := cs
		if span-off < cnt {
			cnt = span - off
		}
		chunks = append(chunks, chunkBounds{lo: spec.Min + off, cnt: cnt})
	}
	for idx, ch := range chunks {
		fmt.Fprintf(&b, "private theorem fb_chunk_%d : fbCheckRange %d %d = true := by\n", idx, ch.lo, ch.cnt)
		b.WriteString("  decide +kernel\n\n")
	}

	b.WriteString("private theorem fb_range_mem {lo count x : Nat} (h : fbCheckRange lo count = true)\n")
	fmt.Fprintf(&b, "    (hlo : lo ≤ x) (hhi : x < lo + count) : ∀ e ∈ (%s : List Nat), ¬ IsDecimalPalindrome (x ^ e) := by\n", expList)
	b.WriteString("  have hall := List.all_eq_true.mp h (x - lo) (List.mem_range.mpr (by omega))\n")
	b.WriteString("  have hadd : lo + (x - lo) = x := by omega\n")
	b.WriteString("  have hpal : fbCheckPalFree x = true := by simpa [hadd] using hall\n")
	b.WriteString("  intro e he hrev\n")
	b.WriteString("  have heok := List.all_eq_true.mp hpal e he\n")
	b.WriteString("  simp [fbIsDecimalPal, IsDecimalPalindrome] at heok hrev\n")
	b.WriteString("  exact heok hrev.symm\n\n")

	fmt.Fprintf(&b, "theorem %s.%s : ∀ x : Nat, %d ≤ x → x ≤ %d → ∀ e ∈ (%s : List Nat), ¬ IsDecimalPalindrome (x ^ e) := by\n",
		spec.TargetNamespace, spec.TargetName, spec.Min, spec.Max, expList)
	b.WriteString("  intro x hlo hhi\n")
	for idx, ch := range chunks {
		if idx == len(chunks)-1 {
			fmt.Fprintf(&b, "  exact fb_range_mem fb_chunk_%d (by omega) (by omega)\n", idx)
		} else {
			fmt.Fprintf(&b, "  by_cases h%d : x < %d\n", idx, ch.lo+ch.cnt)
			fmt.Fprintf(&b, "  · exact fb_range_mem fb_chunk_%d (by omega) h%d\n", idx, idx)
		}
	}
	return b.String()
}

func emitWitnessTupleLean(spec *FiniteBandSpec, specSHA string, rows []FiniteBandWitness) string {
	var b strings.Builder
	fmt.Fprintf(&b, "-- arith-witness finite-band spec %s\n", spec.ID)
	fmt.Fprintf(&b, "-- SHA-256 %s\n", specSHA)
	fmt.Fprintf(&b, "-- predicate witness_tuple relation %s band [%d, %d] chunk_size %d\n", spec.Relation, spec.Min, spec.Max, spec.ChunkSize)
	fmt.Fprintf(&b, "import %s\n\n", spec.OMAImport)

	tupleType := "Nat × Nat"
	zeroTuple := "(0, 0)"
	switch spec.Relation {
	case "sum_of_two_squares":
		b.WriteString("def fbRel (n : Nat) (t : Nat × Nat) : Bool :=\n")
		b.WriteString("  t.1 * t.1 + t.2 * t.2 == n\n\n")
	case "sum_of_three_squares":
		tupleType = "Nat × Nat × Nat"
		zeroTuple = "(0, 0, 0)"
		b.WriteString("def fbRel (n : Nat) (t : Nat × Nat × Nat) : Bool :=\n")
		b.WriteString("  t.1 * t.1 + t.2.1 * t.2.1 + t.2.2 * t.2.2 == n\n\n")
	case "sum_eq_n":
		b.WriteString("def fbRel (n : Nat) (t : Nat × Nat) : Bool :=\n")
		b.WriteString("  t.1 + t.2 == n\n\n")
	}

	fmt.Fprintf(&b, "private def fbCheckWitnessChunk (lo count : Nat) (tbl : List (%s)) : Bool :=\n", tupleType)
	fmt.Fprintf(&b, "  (List.range count).all (fun i => fbRel (lo + i) (tbl.getD i %s))\n\n", zeroTuple)

	numChunks := (len(rows) + spec.ChunkSize - 1) / spec.ChunkSize
	for c := 0; c < numChunks; c++ {
		start := c * spec.ChunkSize
		end := start + spec.ChunkSize
		if end > len(rows) {
			end = len(rows)
		}
		slice := rows[start:end]
		entries := make([]string, len(slice))
		for i, r := range slice {
			if spec.Relation == "sum_of_three_squares" {
				entries[i] = fmt.Sprintf("(%d, %d, %d)", r.Tuple[0], r.Tuple[1], r.Tuple[2])
			} else {
				entries[i] = fmt.Sprintf("(%d, %d)", r.Tuple[0], r.Tuple[1])
			}
		}
		fmt.Fprintf(&b, "private def fbChunkTable_%d : List (%s) := [%s]\n", c, tupleType, strings.Join(entries, ", "))
		fmt.Fprintf(&b, "private theorem fb_chunk_%d : fbCheckWitnessChunk %d %d fbChunkTable_%d = true := by\n",
			c, slice[0].N, len(slice), c)
		b.WriteString("  decide +kernel\n\n")
	}

	fmt.Fprintf(&b, "private theorem fb_witness_chunk_mem {lo count n : Nat} {tbl : List (%s)}\n", tupleType)
	fmt.Fprintf(&b, "    (h : fbCheckWitnessChunk lo count tbl = true) (hlo : lo ≤ n) (hhi : n < lo + count) :\n")
	fmt.Fprintf(&b, "    ∃ t : %s, fbRel n t = true := by\n", tupleType)
	b.WriteString("  have hall := List.all_eq_true.mp h (n - lo) (List.mem_range.mpr (by omega))\n")
	b.WriteString("  have hadd : lo + (n - lo) = n := by omega\n")
	fmt.Fprintf(&b, "  exact ⟨tbl.getD (n - lo) %s, by simpa [hadd] using hall⟩\n\n", zeroTuple)

	fmt.Fprintf(&b, "theorem %s.%s : ∀ n : Nat, %d ≤ n → n ≤ %d → ∃ t : %s, fbRel n t = true := by\n",
		spec.TargetNamespace, spec.TargetName, spec.Min, spec.Max, tupleType)
	b.WriteString("  intro n hlo hhi\n")
	for c := 0; c < numChunks; c++ {
		start := c * spec.ChunkSize
		end := start + spec.ChunkSize
		if end > len(rows) {
			end = len(rows)
		}
		lo := rows[start].N
		cnt := uint64(end - start)
		if c == numChunks-1 {
			fmt.Fprintf(&b, "  exact fb_witness_chunk_mem fb_chunk_%d (by omega) (by omega)\n", c)
		} else {
			fmt.Fprintf(&b, "  by_cases h%d : n < %d\n", c, lo+cnt)
			fmt.Fprintf(&b, "  · exact fb_witness_chunk_mem fb_chunk_%d (by omega) h%d\n", c, c)
		}
	}
	return b.String()
}

func emitPrimeInIntervalLean(spec *FiniteBandSpec, specSHA string, rows []FiniteBandPrime, maxP uint64) string {
	var b strings.Builder
	bound := isqrtUint64(maxP)
	if bound < 2 {
		bound = 2
	}
	fuel := prodTreeFuel(bound)

	fmt.Fprintf(&b, "-- arith-witness finite-band spec %s\n", spec.ID)
	fmt.Fprintf(&b, "-- SHA-256 %s\n", specSHA)
	fmt.Fprintf(&b, "-- predicate prime_in_interval (%s) band [%d, %d] prod_tree_bound %d fuel %d chunk_size %d\n",
		spec.IntervalKind, spec.Min, spec.Max, bound, fuel, spec.ChunkSize)
	fmt.Fprintf(&b, "import %s\n\n", spec.OMAImport)

	// Balanced binary product-tree helper with dynamic depth fuel >= ceil(log2(bound)) + 2.
	b.WriteString("def fbProdTree : Nat → Nat → Nat → Nat\n")
	b.WriteString("  | 0, lo, hi => if lo == hi then lo else 1\n")
	b.WriteString("  | fuel + 1, lo, hi =>\n")
	b.WriteString("    if hi < lo then 1\n")
	b.WriteString("    else if lo == hi then lo\n")
	b.WriteString("    else\n")
	b.WriteString("      let mid := (lo + hi) / 2\n")
	b.WriteString("      fbProdTree fuel lo mid * fbProdTree fuel (mid + 1) hi\n\n")
	fmt.Fprintf(&b, "def fbProdBound : Nat := %d\n", bound)
	fmt.Fprintf(&b, "def fbProdMod : Nat := fbProdTree %d 2 %d\n\n", fuel, bound)

	switch spec.IntervalKind {
	case "cube_plus_n":
		b.WriteString("def fbInInterval (n p : Nat) : Bool := decide (n ^ 3 ≤ p ∧ p ≤ n ^ 3 + n)\n")
	case "square_plus_n":
		b.WriteString("def fbInInterval (n p : Nat) : Bool := decide (n ^ 2 ≤ p ∧ p ≤ n ^ 2 + n)\n")
	case "bertrand":
		b.WriteString("def fbInInterval (n p : Nat) : Bool := decide (n < p ∧ p ≤ 2 * n)\n")
	}
	b.WriteString("def fbIsPrimeCert (p : Nat) : Bool :=\n")
	b.WriteString("  decide (2 ≤ p ∧ ((p ≤ fbProdBound ∧ Nat.Prime p) ∨ (p < (fbProdBound + 1) * (fbProdBound + 1) ∧ Nat.gcd p fbProdMod = 1)))\n\n")

	b.WriteString("private theorem fb_prodTree_dvd : ∀ fuel lo hi d : Nat,\n")
	b.WriteString("    hi - lo < 2 ^ fuel → lo ≤ d → d ≤ hi → d ∣ fbProdTree fuel lo hi\n")
	b.WriteString("  | 0, lo, hi, d, hspan, hlo, hhi => by\n")
	b.WriteString("    have heq : lo = hi := by omega\n")
	b.WriteString("    have hd : d = lo := by omega\n")
	b.WriteString("    subst heq; subst hd; simp [fbProdTree]\n")
	b.WriteString("  | fuel + 1, lo, hi, d, hspan, hlo, hhi => by\n")
	b.WriteString("    have hnotlt : ¬ hi < lo := by omega\n")
	b.WriteString("    by_cases heq : lo = hi\n")
	b.WriteString("    · have hd : d = lo := by omega\n")
	b.WriteString("      subst heq; subst hd; simp [fbProdTree]\n")
	b.WriteString("    · have hpow : 2 ^ (fuel + 1) = 2 ^ fuel + 2 ^ fuel := by\n")
	b.WriteString("        rw [Nat.pow_succ, Nat.mul_two]\n")
	b.WriteString("      simp only [fbProdTree, hnotlt, ↓reduceIte, beq_iff_eq, heq]\n")
	b.WriteString("      by_cases hd : d ≤ (lo + hi) / 2\n")
	b.WriteString("      · exact Nat.dvd_mul_right_of_dvd (fb_prodTree_dvd fuel lo ((lo + hi) / 2) d (by omega) hlo hd) _\n")
	b.WriteString("      · exact Nat.dvd_mul_left_of_dvd (fb_prodTree_dvd fuel ((lo + hi) / 2 + 1) hi d (by omega) (by omega) hhi) _\n\n")

	b.WriteString("private theorem fb_isPrimeCert_prime {p : Nat} (h : fbIsPrimeCert p = true) : Nat.Prime p := by\n")
	b.WriteString("  have h' := of_decide_eq_true h\n")
	b.WriteString("  rcases h' with ⟨h2, ⟨_, hp⟩ | ⟨hlt, hgcd⟩⟩\n")
	b.WriteString("  · exact hp\n")
	b.WriteString("  · by_contra hnp\n")
	b.WriteString("    have hsq : p.minFac * p.minFac ≤ p := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp\n")
	b.WriteString("    have hmf_le : p.minFac ≤ fbProdBound := by\n")
	b.WriteString("      by_contra hgt\n")
	b.WriteString("      have hge : fbProdBound + 1 ≤ p.minFac := by omega\n")
	b.WriteString("      have hmul := Nat.mul_le_mul hge hge\n")
	b.WriteString("      omega\n")
	b.WriteString("    have hmf_ge : 2 ≤ p.minFac := (Nat.minFac_prime (by omega)).two_le\n")
	fmt.Fprintf(&b, "    have hmf_dvd_mod : p.minFac ∣ fbProdMod := fb_prodTree_dvd %d 2 fbProdBound p.minFac (by decide) hmf_ge hmf_le\n", fuel)
	b.WriteString("    have hmf_dvd_gcd : p.minFac ∣ Nat.gcd p fbProdMod := Nat.dvd_gcd (Nat.minFac_dvd p) hmf_dvd_mod\n")
	b.WriteString("    rw [hgcd] at hmf_dvd_gcd\n")
	b.WriteString("    have hle1 : p.minFac ≤ 1 := Nat.le_of_dvd (by decide) hmf_dvd_gcd\n")
	b.WriteString("    omega\n\n")

	b.WriteString("private def fbCheckPrimeChunk (lo count : Nat) (tbl : List Nat) : Bool :=\n")
	b.WriteString("  (List.range count).all (fun i => fbInInterval (lo + i) (tbl.getD i 0) && fbIsPrimeCert (tbl.getD i 0))\n\n")

	numChunks := (len(rows) + spec.ChunkSize - 1) / spec.ChunkSize
	for c := 0; c < numChunks; c++ {
		start := c * spec.ChunkSize
		end := start + spec.ChunkSize
		if end > len(rows) {
			end = len(rows)
		}
		slice := rows[start:end]
		entries := make([]string, len(slice))
		for i, r := range slice {
			entries[i] = fmt.Sprintf("%d", r.P)
		}
		fmt.Fprintf(&b, "private noncomputable def fbPrimeChunk_%d : List Nat := [%s]\n", c, strings.Join(entries, ", "))
		fmt.Fprintf(&b, "private theorem fb_chunk_%d : fbCheckPrimeChunk %d %d fbPrimeChunk_%d = true := by\n",
			c, slice[0].N, len(slice), c)
		b.WriteString("  decide +kernel\n\n")
	}

	b.WriteString("private theorem fb_prime_chunk_mem {lo count n : Nat} {tbl : List Nat}\n")
	b.WriteString("    (h : fbCheckPrimeChunk lo count tbl = true) (hlo : lo ≤ n) (hhi : n < lo + count) :\n")
	b.WriteString("    ∃ p : Nat, fbInInterval n p = true ∧ Nat.Prime p := by\n")
	b.WriteString("  have hall := List.all_eq_true.mp h (n - lo) (List.mem_range.mpr (by omega))\n")
	b.WriteString("  have hadd : lo + (n - lo) = n := by omega\n")
	b.WriteString("  have hpair : fbInInterval n (tbl.getD (n - lo) 0) = true ∧ fbIsPrimeCert (tbl.getD (n - lo) 0) = true := by\n")
	b.WriteString("    simpa [Bool.and_eq_true, hadd] using hall\n")
	b.WriteString("  exact ⟨tbl.getD (n - lo) 0, hpair.1, fb_isPrimeCert_prime hpair.2⟩\n\n")

	fmt.Fprintf(&b, "theorem %s.%s : ∀ n : Nat, %d ≤ n → n ≤ %d → ∃ p : Nat, fbInInterval n p = true ∧ Nat.Prime p := by\n",
		spec.TargetNamespace, spec.TargetName, spec.Min, spec.Max)
	b.WriteString("  intro n hlo hhi\n")
	for c := 0; c < numChunks; c++ {
		start := c * spec.ChunkSize
		end := start + spec.ChunkSize
		if end > len(rows) {
			end = len(rows)
		}
		lo := rows[start].N
		cnt := uint64(end - start)
		if c == numChunks-1 {
			fmt.Fprintf(&b, "  exact fb_prime_chunk_mem fb_chunk_%d (by omega) (by omega)\n", c)
		} else {
			fmt.Fprintf(&b, "  by_cases h%d : n < %d\n", c, lo+cnt)
			fmt.Fprintf(&b, "  · exact fb_prime_chunk_mem fb_chunk_%d (by omega) h%d\n", c, c)
		}
	}
	return b.String()
}

func writeFiniteBandResult(w interface{ Write([]byte) (int, error) }, format, lean string, res *FiniteBandResult) error {
	switch format {
	case "lean":
		if lean == "" {
			var b strings.Builder
			fmt.Fprintf(&b, "-- arith-witness finite-band %s\n", res.ID)
			fmt.Fprintf(&b, "-- status %s\n", res.Status)
			if res.Counterexample != nil {
				fmt.Fprintf(&b, "-- counterexample point %d: %s\n", res.Counterexample.Point, res.Counterexample.Detail)
			}
			_, err := w.Write([]byte(b.String()))
			return err
		}
		_, err := w.Write([]byte(lean))
		return err
	case "markdown":
		var b strings.Builder
		fmt.Fprintf(&b, "# arith-witness finite-band: %s\n\n", res.ID)
		fmt.Fprintf(&b, "- **Predicate:** `%s`\n", res.Predicate)
		fmt.Fprintf(&b, "- **Status:** `%s`\n", res.Status)
		fmt.Fprintf(&b, "- **Band:** `[%d, %d]` (%d points, %d chunks of <= %d)\n", res.BandMin, res.BandMax, res.Points, res.ChunkCount, res.ChunkSize)
		fmt.Fprintf(&b, "- **Spec SHA-256:** `%s`\n", res.SpecSHA256)
		if res.LeanSHA256 != "" {
			fmt.Fprintf(&b, "- **Lean SHA-256:** `%s` (%d bytes, %d bytes/point, max %d points per 512 KiB)\n",
				res.LeanSHA256, res.LeanBytes, res.BytesPerPoint, res.MaxPointsPer512KiB)
		}
		if res.Counterexample != nil {
			fmt.Fprintf(&b, "- **Counterexample:** point `%d` — %s\n", res.Counterexample.Point, res.Counterexample.Detail)
		}
		_, err := w.Write([]byte(b.String()))
		return err
	case "json":
		enc := json.NewEncoder(w)
		enc.SetIndent("", "  ")
		return enc.Encode(res)
	default:
		return fmt.Errorf("invalid format %q", format)
	}
}
