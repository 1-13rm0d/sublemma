package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"math/big"
	"strings"
)

const (
	maxSpecBytes  = 4 << 20
	maxFactors    = 256
	maxSieveHi    = 1_000_000_000_000
	maxSieveSpan  = 1_000_000
	maxWitnesses  = 4096
	maxBlockCount = 4096
	maxPockDepth  = 16
	smallPrimeCap = 1_000_000_000_000 // 10^12 trial division cap for base factors
)

var leanKeywords = map[string]bool{
	"axiom": true, "by": true, "calc": true, "class": true, "def": true,
	"do": true, "else": true, "end": true, "example": true, "for": true,
	"fun": true, "have": true, "if": true, "import": true, "in": true,
	"inductive": true, "instance": true, "lemma": true, "let": true,
	"match": true, "namespace": true, "noncomputable": true, "open": true,
	"private": true, "protected": true, "section": true, "set_option": true,
	"show": true, "sorry": true, "structure": true, "then": true,
	"theorem": true, "true": true, "false": true, "type": true,
	"Type": true, "Prop": true, "Sort": true, "True": true, "False": true,
	"Nat": true, "Int": true, "Real": true, "Bool": true, "Eq": true,
	"And": true, "Or": true, "Not": true, "Unit": true, "Empty": true,
	"Option": true, "List": true, "Fin": true, "Set": true,
	"macro": true, "syntax": true, "elab": true, "attribute": true,
	"abbrev": true, "opaque": true, "partial": true, "unsafe": true,
	"deriving": true, "notation": true, "infix": true, "prefix": true,
	"postfix": true, "local": true, "scoped": true, "export": true,
	"mutual": true, "nomatch": true,
	"universe": true, "variable": true, "where": true, "with": true,
}

func isValidIdent(s string) bool {
	if len(s) == 0 || len(s) > 64 || leanKeywords[s] {
		return false
	}
	for i := 0; i < len(s); i++ {
		c := s[i]
		if i == 0 {
			if !((c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z')) {
				return false
			}
		} else {
			if !((c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '_') {
				return false
			}
		}
	}
	return true
}

// PocklingtonCert is a recursive partial-factor Pocklington primality certificate.
type PocklingtonCert struct {
	N       *big.Int
	Base    *big.Int
	Factors []PrimeFactor
}

type PrimeFactor struct {
	Q     *big.Int
	Exp   int
	Proof *PocklingtonCert // optional recursive certificate when Q > smallPrimeCap
}

// BlockClaim is an optional per-block claim for block_sieve verification.
type BlockClaim struct {
	Lo              uint64
	Hi              uint64
	Count           uint64
	FirstPrime      uint64
	LastPrime       uint64
	HasMarkedPrimes bool
	MarkedPrimes    []uint64 // optional explicit prime list in this block
}

// Spec is the parsed, validated prime-bound-cert input.
type Spec struct {
	Mode        string
	TheoremName string

	// pocklington
	Pocklington *PocklingtonCert

	// block_sieve
	SieveLo      uint64
	SieveHi      uint64
	BlockSize    uint64
	ClaimedCount uint64
	Blocks       []BlockClaim

	// prefix_chain
	NMin          uint64
	NCutoff       uint64
	RatioNum      uint64
	RatioDen      uint64
	WitnessPrimes []uint64

	// interval_witnesses
	IntervalK              int
	Intervals              []OpenInterval
	HasClaimedRows         bool
	ClaimedRows            [][]uint64
	IntervalSelectMode     string
	IntervalCandidateLimit int

	// pocklington_chain
	PockChain *PockChainSpec

	// cheapest_witness
	CheapestWitness *CheapestWitnessSpec

	// weighted_product_bound
	WeightedProduct *WeightedProductSpec

	// forced_exponent_batch
	ForcedBatch *ForcedBatchCLISpec

	// composite_cover
	CompositeCover *CompositeCoverSpec

	// symbolic_seed_chain
	SymbolicSeedChain *SymbolicSeedChainSpec
}

type rawSpec struct {
	Mode        *string `json:"mode"`
	TheoremName *string `json:"theorem_name"`

	// pocklington
	N       json.RawMessage  `json:"n"`
	Base    json.RawMessage  `json:"base"`
	Factors []rawPrimeFactor `json:"factors"`

	// block_sieve (block_size also used by interval_witnesses)
	SieveLo      *uint64         `json:"lo"`
	SieveHi      *uint64         `json:"hi"`
	BlockSize    *uint64         `json:"block_size"`
	ClaimedCount *uint64         `json:"claimed_count"`
	Blocks       []rawBlockClaim `json:"blocks"`

	// prefix_chain
	NMin          *uint64           `json:"n_min"`
	NCutoff       *uint64           `json:"n_cutoff"`
	RatioNum      *uint64           `json:"ratio_num"`
	RatioDen      *uint64           `json:"ratio_den"`
	WitnessPrimes []json.RawMessage `json:"witness_primes"`

	// interval_witnesses
	K           *int                 `json:"k"`
	Intervals   []rawOpenInterval    `json:"intervals"`
	ClaimedRows *[][]json.RawMessage `json:"claimed_rows"`
	SelectMode  *string              `json:"select_mode"`

	// pocklington_chain
	WindowBits  *int               `json:"window_bits"`
	BitmapBound *uint64            `json:"bitmap_bound"`
	Compact     *bool              `json:"compact"`
	Certs       []rawPockChainCert `json:"certs"`

	// cheapest_witness (candidate_limit also used by interval_witnesses with select_mode="cheapest")
	CandidateLimit  *int                `json:"candidate_limit"`
	PrimorialBound  *uint64             `json:"primorial_bound"`
	PollardIters    *int                `json:"pollard_iters"`
	CandidateGroups []rawCandidateGroup `json:"candidate_groups"`

	// weighted_product_bound (target also used by forced_exponent_batch)
	Cutoff            *uint64               `json:"cutoff"`
	Price             *rawExactRat          `json:"price"`
	Budget            *uint64               `json:"budget"`
	Prefactor         *rawExactRat          `json:"prefactor"`
	Target            *rawExactRat          `json:"target"`
	Mandatory         []rawMandatoryPrime   `json:"mandatory"`
	OptionalOverrides []rawOptionalOverride `json:"optional_overrides"`

	// forced_exponent_batch
	CommonUpperBound *rawExactRat                `json:"common_upper_bound"`
	InputFactors     []rawForcedBatchInputFactor `json:"input_factors"`
	FixedTags        []rawForcedBatchTag         `json:"fixed_tags"`
	Proposals        []rawForcedBatchProposal    `json:"proposals"`
	CollisionPrime   *uint64                     `json:"collision_prime"`

	// composite_cover
	Exponent         *int    `json:"exponent"`
	KMin             *int    `json:"k_min"`
	KMax             *int    `json:"k_max"`
	SeedPrimorialCap *int    `json:"seed_primorial_cap"`
	Seed             *string `json:"seed"`
	FermatBase       *int    `json:"fermat_base"`
	ChunkSize        *int    `json:"chunk_size"`

	// symbolic_seed_chain
	SymbolicD      *uint64              `json:"d"`
	FixedSeed      json.RawMessage      `json:"fixed_seed"`
	TargetPrime    json.RawMessage      `json:"target_prime"`
	Arms           []rawSymbolicSeedArm `json:"arms"`
	PrimalityCerts []rawPocklingtonSub  `json:"primality_certs"`
}

type rawOpenInterval struct {
	Lo *uint64 `json:"lo"`
	Hi *uint64 `json:"hi"`
}

type rawPrimeFactor struct {
	Q     json.RawMessage    `json:"q"`
	Exp   *int               `json:"exp"`
	Proof *rawPocklingtonSub `json:"proof"`
}

type rawPocklingtonSub struct {
	N       json.RawMessage  `json:"n"`
	Base    json.RawMessage  `json:"base"`
	Factors []rawPrimeFactor `json:"factors"`
}

type rawBlockClaim struct {
	Lo           *uint64            `json:"lo"`
	Hi           *uint64            `json:"hi"`
	Count        *uint64            `json:"count"`
	FirstPrime   *uint64            `json:"first_prime"`
	LastPrime    *uint64            `json:"last_prime"`
	MarkedPrimes *[]json.RawMessage `json:"marked_primes"`
}

func validateStrictJSON(data []byte) (map[string]bool, error) {
	dec := json.NewDecoder(bytes.NewReader(data))
	dec.UseNumber()
	topKeys := make(map[string]bool)
	if err := walkJSONValue(dec, 0, topKeys); err != nil {
		return nil, err
	}
	var extra any
	if err := dec.Decode(&extra); err != io.EOF {
		return nil, errors.New("trailing data after JSON object")
	}
	return topKeys, nil
}

func walkJSONValue(dec *json.Decoder, depth int, topKeys map[string]bool) error {
	if depth > 64 {
		return errors.New("JSON nesting depth exceeds limit")
	}
	tok, err := dec.Token()
	if err != nil {
		return err
	}
	if tok == nil {
		return errors.New("JSON null is not permitted")
	}
	delim, ok := tok.(json.Delim)
	if !ok {
		return nil
	}
	switch delim {
	case '{':
		var seen []string
		for dec.More() {
			keyTok, err := dec.Token()
			if err != nil {
				return err
			}
			key, ok := keyTok.(string)
			if !ok {
				return errors.New("expected string object key")
			}
			for i := 0; i < len(key); i++ {
				c := key[i]
				if !((c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '_') {
					return fmt.Errorf("noncanonical JSON key %q (must be lowercase ASCII)", key)
				}
			}
			for _, prev := range seen {
				if strings.EqualFold(prev, key) {
					return fmt.Errorf("duplicate JSON key %q", key)
				}
			}
			seen = append(seen, key)
			if depth == 0 && topKeys != nil {
				topKeys[key] = true
			}
			if err := walkJSONValue(dec, depth+1, nil); err != nil {
				return err
			}
		}
		endTok, err := dec.Token()
		if err != nil {
			return err
		}
		if endTok != json.Delim('}') {
			return errors.New("expected closing object delimiter")
		}
	case '[':
		for dec.More() {
			if err := walkJSONValue(dec, depth+1, nil); err != nil {
				return err
			}
		}
		endTok, err := dec.Token()
		if err != nil {
			return err
		}
		if endTok != json.Delim(']') {
			return errors.New("expected closing array delimiter")
		}
	}
	return nil
}

func isUnsignedDigits(s string) bool {
	if s == "" {
		return false
	}
	for i := 0; i < len(s); i++ {
		if s[i] < '0' || s[i] > '9' {
			return false
		}
	}
	return true
}

func parseBigUint(raw json.RawMessage) (*big.Int, error) {
	trimmed := bytes.TrimSpace(raw)
	if len(trimmed) == 0 || bytes.Equal(trimmed, []byte("null")) {
		return nil, errors.New("missing unsigned integer")
	}
	var s string
	if trimmed[0] == '"' {
		if err := json.Unmarshal(trimmed, &s); err != nil {
			return nil, fmt.Errorf("invalid integer string: %w", err)
		}
	} else {
		s = string(trimmed)
	}
	if !isUnsignedDigits(s) {
		return nil, fmt.Errorf("expected unsigned decimal integer, got %q", s)
	}
	if len(s) > 4096 {
		return nil, errors.New("integer literal exceeds 4096 digits")
	}
	n, ok := new(big.Int).SetString(s, 10)
	if !ok {
		return nil, fmt.Errorf("invalid integer %q", s)
	}
	return n, nil
}

func parseUint64JSON(raw json.RawMessage) (uint64, error) {
	n, err := parseBigUint(raw)
	if err != nil {
		return 0, err
	}
	if !n.IsUint64() {
		return 0, fmt.Errorf("integer %s overflows uint64", n.String())
	}
	return n.Uint64(), nil
}

func parsePocklington(rawN, rawBase json.RawMessage, rawFactors []rawPrimeFactor, depth int) (*PocklingtonCert, error) {
	if depth > maxPockDepth {
		return nil, fmt.Errorf("pocklington proof nesting depth exceeds %d", maxPockDepth)
	}
	n, err := parseBigUint(rawN)
	if err != nil {
		return nil, fmt.Errorf("n: %w", err)
	}
	base, err := parseBigUint(rawBase)
	if err != nil {
		return nil, fmt.Errorf("base: %w", err)
	}
	if len(rawFactors) == 0 || len(rawFactors) > maxFactors {
		return nil, fmt.Errorf("factors count %d must be in 1..%d", len(rawFactors), maxFactors)
	}
	factors := make([]PrimeFactor, 0, len(rawFactors))
	for i, rf := range rawFactors {
		q, err := parseBigUint(rf.Q)
		if err != nil {
			return nil, fmt.Errorf("factors[%d].q: %w", i, err)
		}
		if rf.Exp == nil || *rf.Exp <= 0 || *rf.Exp > 16384 {
			return nil, fmt.Errorf("factors[%d].exp must be in 1..16384", i)
		}
		pf := PrimeFactor{Q: q, Exp: *rf.Exp}
		if rf.Proof != nil {
			sub, err := parsePocklington(rf.Proof.N, rf.Proof.Base, rf.Proof.Factors, depth+1)
			if err != nil {
				return nil, fmt.Errorf("factors[%d].proof: %w", i, err)
			}
			if sub.N.Cmp(q) != 0 {
				return nil, fmt.Errorf("factors[%d].proof.n (%s) != q (%s)", i, sub.N.String(), q.String())
			}
			pf.Proof = sub
		}
		factors = append(factors, pf)
	}
	return &PocklingtonCert{N: n, Base: base, Factors: factors}, nil
}

// ParseSpec strictly decodes and validates a prime-bound-cert JSON spec.
func ParseSpec(data []byte) (*Spec, error) {
	if len(data) == 0 {
		return nil, errors.New("empty spec")
	}
	if len(data) > maxSpecBytes {
		return nil, fmt.Errorf("spec size %d exceeds limit %d", len(data), maxSpecBytes)
	}
	topKeys, err := validateStrictJSON(data)
	if err != nil {
		return nil, err
	}
	dec := json.NewDecoder(bytes.NewReader(data))
	dec.DisallowUnknownFields()
	var rs rawSpec
	if err := dec.Decode(&rs); err != nil {
		return nil, fmt.Errorf("decode spec: %w", err)
	}
	if rs.Mode == nil {
		return nil, errors.New("missing required field \"mode\"")
	}
	mode := *rs.Mode
	if mode != "pocklington" && mode != "block_sieve" && mode != "prefix_chain" && mode != "interval_witnesses" && mode != "pocklington_chain" && mode != "cheapest_witness" && mode != "weighted_product_bound" && mode != modeForcedExponentBatch && mode != modeCompositeCover && mode != modeSymbolicSeedChain {
		return nil, fmt.Errorf("unsupported mode %q (want pocklington, block_sieve, prefix_chain, interval_witnesses, pocklington_chain, cheapest_witness, weighted_product_bound, forced_exponent_batch, composite_cover, or symbolic_seed_chain)", mode)
	}
	thmName := "prime_bound"
	if rs.TheoremName != nil {
		if !isValidIdent(*rs.TheoremName) {
			return nil, fmt.Errorf("invalid theorem_name %q", *rs.TheoremName)
		}
		if mode == modeForcedExponentBatch && strings.HasPrefix(*rs.TheoremName, "feBatch_") {
			return nil, fmt.Errorf("invalid theorem_name %q: uses reserved feBatch_ prefix", *rs.TheoremName)
		}
		if mode == modeCompositeCover && strings.HasPrefix(*rs.TheoremName, "cc") {
			return nil, fmt.Errorf("invalid theorem_name %q: uses reserved cc prefix", *rs.TheoremName)
		}
		if mode == modeSymbolicSeedChain && strings.HasPrefix(*rs.TheoremName, "ssc_") {
			return nil, fmt.Errorf("invalid theorem_name %q: uses reserved ssc_ prefix", *rs.TheoremName)
		}
		thmName = *rs.TheoremName
	}

	spec := &Spec{Mode: mode, TheoremName: thmName}

	hasPock := topKeys["n"] || topKeys["base"] || topKeys["factors"]
	hasSieveOnly := topKeys["lo"] || topKeys["hi"] || topKeys["claimed_count"] || topKeys["blocks"]
	hasBlockSize := topKeys["block_size"]
	hasChain := topKeys["n_min"] || topKeys["n_cutoff"] || topKeys["ratio_num"] || topKeys["ratio_den"] || topKeys["witness_primes"]
	hasInterval := topKeys["k"] || topKeys["intervals"] || topKeys["claimed_rows"] || topKeys["select_mode"]
	hasPockChain := topKeys["window_bits"] || topKeys["bitmap_bound"] || topKeys["compact"] || topKeys["certs"]
	hasCheapestOnly := topKeys["primorial_bound"] || topKeys["pollard_iters"] || topKeys["candidate_groups"]
	hasCandidateLimit := topKeys["candidate_limit"]
	hasTarget := topKeys["target"]
	hasWeightedProductOnly := topKeys["cutoff"] || topKeys["price"] || topKeys["budget"] || topKeys["prefactor"] || topKeys["mandatory"] || topKeys["optional_overrides"]
	hasWeightedProduct := hasWeightedProductOnly || hasTarget
	hasForcedBatchOnly := topKeys["common_upper_bound"] || topKeys["input_factors"] || topKeys["fixed_tags"] || topKeys["proposals"] || topKeys["collision_prime"]
	hasCompositeCover := topKeys["exponent"] || topKeys["k_min"] || topKeys["k_max"] || topKeys["seed_primorial_cap"] || topKeys["seed"] || topKeys["fermat_base"] || topKeys["chunk_size"]
	hasSymbolicSeedChain := topKeys["d"] || topKeys["fixed_seed"] || topKeys["target_prime"] || topKeys["arms"] || topKeys["primality_certs"]

	switch mode {
	case "pocklington":
		if hasSieveOnly || hasBlockSize || hasChain || hasInterval || hasPockChain || hasCheapestOnly || hasCandidateLimit || hasWeightedProduct || hasForcedBatchOnly || hasCompositeCover || hasSymbolicSeedChain {
			return nil, errors.New("sieve/prefix_chain/interval_witnesses/pocklington_chain/cheapest_witness/weighted_product_bound/forced_exponent_batch/composite_cover/symbolic_seed_chain fields are not valid in pocklington mode")
		}
		cert, err := parsePocklington(rs.N, rs.Base, rs.Factors, 0)
		if err != nil {
			return nil, err
		}
		spec.Pocklington = cert

	case "block_sieve":
		if hasPock || hasChain || hasInterval || hasPockChain || hasCheapestOnly || hasCandidateLimit || hasWeightedProduct || hasForcedBatchOnly || hasCompositeCover || hasSymbolicSeedChain {
			return nil, errors.New("pocklington/prefix_chain/interval_witnesses/pocklington_chain/cheapest_witness/weighted_product_bound/forced_exponent_batch/composite_cover/symbolic_seed_chain fields are not valid in block_sieve mode")
		}
		if rs.SieveLo == nil || rs.SieveHi == nil || rs.BlockSize == nil || rs.ClaimedCount == nil {
			return nil, errors.New("block_sieve requires lo, hi, block_size, and claimed_count")
		}
		if *rs.SieveLo < 2 || *rs.SieveHi < *rs.SieveLo {
			return nil, fmt.Errorf("invalid sieve interval [%d, %d] (require 2 <= lo <= hi)", *rs.SieveLo, *rs.SieveHi)
		}
		if *rs.SieveHi > maxSieveHi {
			return nil, fmt.Errorf("sieve hi %d exceeds cap %d", *rs.SieveHi, maxSieveHi)
		}
		if *rs.SieveHi-*rs.SieveLo > maxSieveSpan {
			return nil, fmt.Errorf("sieve span %d exceeds cap %d", *rs.SieveHi-*rs.SieveLo, maxSieveSpan)
		}
		if *rs.BlockSize == 0 {
			return nil, errors.New("block_size must be > 0")
		}
		numBlocks := ((*rs.SieveHi - *rs.SieveLo) / *rs.BlockSize) + 1
		if numBlocks > maxBlockCount {
			return nil, fmt.Errorf("generated block count %d exceeds cap %d", numBlocks, maxBlockCount)
		}
		if len(rs.Blocks) > maxBlockCount {
			return nil, fmt.Errorf("blocks count %d exceeds cap %d", len(rs.Blocks), maxBlockCount)
		}
		spec.SieveLo = *rs.SieveLo
		spec.SieveHi = *rs.SieveHi
		spec.BlockSize = *rs.BlockSize
		spec.ClaimedCount = *rs.ClaimedCount
		for i, rb := range rs.Blocks {
			if rb.Lo == nil || rb.Hi == nil || rb.Count == nil || rb.FirstPrime == nil || rb.LastPrime == nil {
				return nil, fmt.Errorf("blocks[%d] requires lo, hi, count, first_prime, last_prime", i)
			}
			bc := BlockClaim{
				Lo:         *rb.Lo,
				Hi:         *rb.Hi,
				Count:      *rb.Count,
				FirstPrime: *rb.FirstPrime,
				LastPrime:  *rb.LastPrime,
			}
			if rb.MarkedPrimes != nil {
				bc.HasMarkedPrimes = true
				bc.MarkedPrimes = make([]uint64, len(*rb.MarkedPrimes))
				for j, rm := range *rb.MarkedPrimes {
					v, err := parseUint64JSON(rm)
					if err != nil {
						return nil, fmt.Errorf("blocks[%d].marked_primes[%d]: %w", i, j, err)
					}
					bc.MarkedPrimes[j] = v
				}
			}
			spec.Blocks = append(spec.Blocks, bc)
		}

	case "prefix_chain":
		if hasPock || hasSieveOnly || hasBlockSize || hasInterval || hasPockChain || hasCheapestOnly || hasCandidateLimit || hasWeightedProduct || hasForcedBatchOnly || hasCompositeCover || hasSymbolicSeedChain {
			return nil, errors.New("pocklington/block_sieve/interval_witnesses/pocklington_chain/cheapest_witness/weighted_product_bound/forced_exponent_batch/composite_cover/symbolic_seed_chain fields are not valid in prefix_chain mode")
		}
		if rs.NMin == nil || rs.NCutoff == nil || rs.RatioNum == nil || rs.RatioDen == nil {
			return nil, errors.New("prefix_chain requires n_min, n_cutoff, ratio_num, and ratio_den")
		}
		if *rs.NMin < 1 || *rs.NCutoff <= *rs.NMin {
			return nil, fmt.Errorf("invalid prefix_chain range [%d, %d)", *rs.NMin, *rs.NCutoff)
		}
		if *rs.RatioDen == 0 || *rs.RatioNum <= *rs.RatioDen {
			return nil, fmt.Errorf("invalid ratio %d/%d (require ratio_num > ratio_den >= 1)", *rs.RatioNum, *rs.RatioDen)
		}
		if len(rs.WitnessPrimes) == 0 || len(rs.WitnessPrimes) > maxWitnesses {
			return nil, fmt.Errorf("witness_primes count %d must be in 1..%d", len(rs.WitnessPrimes), maxWitnesses)
		}
		witnesses := make([]uint64, len(rs.WitnessPrimes))
		for i, rm := range rs.WitnessPrimes {
			v, err := parseUint64JSON(rm)
			if err != nil {
				return nil, fmt.Errorf("witness_primes[%d]: %w", i, err)
			}
			witnesses[i] = v
		}
		spec.NMin = *rs.NMin
		spec.NCutoff = *rs.NCutoff
		spec.RatioNum = *rs.RatioNum
		spec.RatioDen = *rs.RatioDen
		spec.WitnessPrimes = witnesses

	case "interval_witnesses":
		if hasPock || hasSieveOnly || hasChain || hasPockChain || hasCheapestOnly || hasWeightedProduct || hasForcedBatchOnly || hasCompositeCover || hasSymbolicSeedChain {
			return nil, errors.New("pocklington/block_sieve/prefix_chain/pocklington_chain/cheapest_witness/weighted_product_bound/forced_exponent_batch/composite_cover/symbolic_seed_chain fields are not valid in interval_witnesses mode")
		}
		if rs.K == nil {
			return nil, errors.New("interval_witnesses requires positive field \"k\"")
		}
		if *rs.K < 1 || *rs.K > maxIntervalK {
			return nil, fmt.Errorf("k=%d must be in 1..%d", *rs.K, maxIntervalK)
		}
		if len(rs.Intervals) == 0 || len(rs.Intervals) > maxIntervalCount {
			return nil, fmt.Errorf("intervals count %d must be in 1..%d", len(rs.Intervals), maxIntervalCount)
		}
		if len(rs.Intervals)*(*rs.K) > maxIntervalWitnessTotal {
			return nil, fmt.Errorf("total witness budget %d (%d intervals * k=%d) exceeds cap %d", len(rs.Intervals)*(*rs.K), len(rs.Intervals), *rs.K, maxIntervalWitnessTotal)
		}
		blockSize := uint64(defaultIntervalBlock)
		if rs.BlockSize != nil {
			if *rs.BlockSize == 0 || *rs.BlockSize > maxSieveSpan {
				return nil, fmt.Errorf("block_size %d must be in 1..%d", *rs.BlockSize, maxSieveSpan)
			}
			blockSize = *rs.BlockSize
		}
		selectMode := "first"
		if rs.SelectMode != nil {
			if *rs.SelectMode != "first" && *rs.SelectMode != "cheapest" {
				return nil, fmt.Errorf("unsupported select_mode %q (want first or cheapest)", *rs.SelectMode)
			}
			selectMode = *rs.SelectMode
		}
		candLimit := defaultCandidateLimit
		if rs.CandidateLimit != nil {
			if selectMode != "cheapest" {
				return nil, errors.New("candidate_limit is only valid in interval_witnesses when select_mode is \"cheapest\"")
			}
			if *rs.CandidateLimit < 1 || *rs.CandidateLimit > maxCandidateLimit {
				return nil, fmt.Errorf("candidate_limit %d must be in 1..%d", *rs.CandidateLimit, maxCandidateLimit)
			}
			candLimit = *rs.CandidateLimit
		}
		if rs.ClaimedRows != nil && selectMode == "cheapest" {
			return nil, errors.New("select_mode \"cheapest\" cannot be combined with claimed_rows")
		}
		intervals := make([]OpenInterval, len(rs.Intervals))
		for i, riv := range rs.Intervals {
			if riv.Lo == nil || riv.Hi == nil {
				return nil, fmt.Errorf("intervals[%d] requires lo and hi", i)
			}
			if *riv.Lo >= *riv.Hi {
				return nil, fmt.Errorf("intervals[%d] (%d, %d) requires lo < hi", i, *riv.Lo, *riv.Hi)
			}
			if *riv.Hi > maxSieveHi {
				return nil, fmt.Errorf("intervals[%d].hi %d exceeds cap %d", i, *riv.Hi, maxSieveHi)
			}
			if i > 0 && *riv.Lo < intervals[i-1].Hi {
				return nil, fmt.Errorf("intervals[%d].lo %d < previous intervals[%d].hi %d (must be ordered and non-overlapping)", i, *riv.Lo, i-1, intervals[i-1].Hi)
			}
			intervals[i] = OpenInterval{Lo: *riv.Lo, Hi: *riv.Hi}
		}
		if sieveLo, sieveHi, ok := intervalSieveBounds(intervals); ok {
			totalSpan := sieveHi - sieveLo
			if totalSpan > maxIntervalTotalSpan {
				return nil, fmt.Errorf("interval total span %d exceeds cap %d", totalSpan, maxIntervalTotalSpan)
			}
			numBlocks := countIntervalSieveBlocks(sieveLo, sieveHi, blockSize)
			if numBlocks > maxBlockCount {
				return nil, fmt.Errorf("generated interval block count %d exceeds cap %d (increase block_size)", numBlocks, maxBlockCount)
			}
		}
		spec.IntervalK = *rs.K
		spec.Intervals = intervals
		spec.BlockSize = blockSize
		spec.IntervalSelectMode = selectMode
		spec.IntervalCandidateLimit = candLimit
		if rs.ClaimedRows != nil {
			spec.HasClaimedRows = true
			if len(*rs.ClaimedRows) > maxIntervalCount {
				return nil, fmt.Errorf("claimed_rows count %d exceeds cap %d", len(*rs.ClaimedRows), maxIntervalCount)
			}
			claimed := make([][]uint64, len(*rs.ClaimedRows))
			totalClaimed := 0
			for i, rrow := range *rs.ClaimedRows {
				totalClaimed += len(rrow)
				if totalClaimed > maxIntervalWitnessTotal {
					return nil, fmt.Errorf("claimed_rows total witnesses exceed cap %d", maxIntervalWitnessTotal)
				}
				row := make([]uint64, len(rrow))
				for j, rm := range rrow {
					v, err := parseUint64JSON(rm)
					if err != nil {
						return nil, fmt.Errorf("claimed_rows[%d][%d]: %w", i, j, err)
					}
					row[j] = v
				}
				claimed[i] = row
			}
			spec.ClaimedRows = claimed
		}

	case "pocklington_chain":
		if hasPock || hasSieveOnly || hasBlockSize || hasChain || hasInterval || hasCheapestOnly || hasCandidateLimit || hasWeightedProduct || hasForcedBatchOnly || hasCompositeCover || hasSymbolicSeedChain {
			return nil, errors.New("pocklington/sieve/prefix_chain/interval_witnesses/cheapest_witness/weighted_product_bound/forced_exponent_batch/composite_cover/symbolic_seed_chain fields are not valid in pocklington_chain mode")
		}
		pc, err := parsePockChain(rs.WindowBits, rs.BitmapBound, rs.Certs)
		if err != nil {
			return nil, err
		}
		if rs.Compact != nil {
			pc.Compact = *rs.Compact
		}
		spec.PockChain = pc

	case "cheapest_witness":
		if hasPock || hasSieveOnly || hasBlockSize || hasChain || hasInterval || hasPockChain || hasWeightedProduct || hasForcedBatchOnly || hasCompositeCover || hasSymbolicSeedChain {
			return nil, errors.New("pocklington/sieve/prefix_chain/interval_witnesses/pocklington_chain/weighted_product_bound/forced_exponent_batch/composite_cover/symbolic_seed_chain fields are not valid in cheapest_witness mode")
		}
		cw, err := parseCheapestWitness(rs.CandidateLimit, rs.PrimorialBound, rs.PollardIters, rs.CandidateGroups)
		if err != nil {
			return nil, err
		}
		spec.CheapestWitness = cw

	case "weighted_product_bound":
		if hasPock || hasSieveOnly || hasBlockSize || hasChain || hasInterval || hasPockChain || hasCheapestOnly || hasCandidateLimit || hasForcedBatchOnly || hasCompositeCover || hasSymbolicSeedChain {
			return nil, errors.New("pocklington/sieve/prefix_chain/interval_witnesses/pocklington_chain/cheapest_witness/forced_exponent_batch/composite_cover/symbolic_seed_chain fields are not valid in weighted_product_bound mode")
		}
		wp, err := parseWeightedProductSpec(rs.Cutoff, rs.Price, rs.Budget, rs.Prefactor, rs.Target, rs.Mandatory, rs.OptionalOverrides)
		if err != nil {
			return nil, err
		}
		spec.WeightedProduct = wp

	case modeForcedExponentBatch:
		if hasPock || hasSieveOnly || hasBlockSize || hasChain || hasInterval || hasPockChain || hasCheapestOnly || hasCandidateLimit || hasWeightedProductOnly || hasCompositeCover || hasSymbolicSeedChain {
			return nil, errors.New("pocklington/sieve/prefix_chain/interval_witnesses/pocklington_chain/cheapest_witness/weighted_product_bound/composite_cover/symbolic_seed_chain fields are not valid in forced_exponent_batch mode")
		}
		fb, err := parseForcedExponentBatchSpec(&rs)
		if err != nil {
			return nil, err
		}
		spec.ForcedBatch = fb

	case modeCompositeCover:
		if hasPock || hasSieveOnly || hasBlockSize || hasChain || hasInterval || hasPockChain || hasCheapestOnly || hasCandidateLimit || hasWeightedProduct || hasForcedBatchOnly || hasSymbolicSeedChain {
			return nil, errors.New("pocklington/sieve/prefix_chain/interval_witnesses/pocklington_chain/cheapest_witness/weighted_product_bound/forced_exponent_batch/symbolic_seed_chain fields are not valid in composite_cover mode")
		}
		cc, err := parseCompositeCoverSpec(rs)
		if err != nil {
			return nil, err
		}
		spec.CompositeCover = cc

	case modeSymbolicSeedChain:
		if hasPock || hasSieveOnly || hasBlockSize || hasChain || hasInterval || hasPockChain || hasCheapestOnly || hasCandidateLimit || hasWeightedProduct || hasForcedBatchOnly || hasCompositeCover {
			return nil, errors.New("pocklington/sieve/prefix_chain/interval_witnesses/pocklington_chain/cheapest_witness/weighted_product_bound/forced_exponent_batch/composite_cover/symbolic_seed_chain fields are not valid in symbolic_seed_chain mode")
		}
		sc, err := parseSymbolicSeedChainSpec(&rs)
		if err != nil {
			return nil, err
		}
		spec.SymbolicSeedChain = sc
	}

	return spec, nil
}
