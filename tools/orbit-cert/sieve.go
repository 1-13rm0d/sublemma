package main

import (
	"fmt"
	"math/big"
)

const (
	modeModularSieve      = "modular_sieve"
	sieveCertified        = "sieve_certified"
	maxSieveOffsets       = 1024
	maxSieveChunkSize     = 2048
	maxSieveOutputBytes   = 524288
	minBytesPerSieveChunk = 96
)

type sieveSpec struct {
	base           *big.Int
	offsets        []*big.Int
	modulus        *big.Int
	start          int
	stop           int
	chunkSize      int
	maxOutputBytes int
	satIdx         int // smallest index in [0, start] where b^(2^satIdx) > M
}

type setupChunk struct {
	Start    int
	Len      int
	StartRes string
	EndRes   string
}

type sieveChunk struct {
	Start     int    `json:"start"`
	Len       int    `json:"len"`
	StartRes  string `json:"start_residue"`
	EndRes    string `json:"end_residue"`
	Survivors []int  `json:"survivors"`
}

type sieveReport struct {
	Base           string       `json:"base"`
	Offsets        []string     `json:"offsets"`
	Modulus        string       `json:"modulus"`
	Start          int          `json:"start"`
	Stop           int          `json:"stop"`
	ChunkSize      int          `json:"chunk_size"`
	MaxOutputBytes int          `json:"max_output_bytes"`
	StartResidue   string       `json:"start_residue,omitempty"`
	EndResidue     string       `json:"end_residue,omitempty"`
	Survivors      []int        `json:"survivors"`
	SurvivorCount  int          `json:"survivor_count"`
	ChunkCount     int          `json:"chunk_count"`
	Budget         string       `json:"budget,omitempty"`
	setupChunks    []setupChunk // unexported chunked setup table for Lean emission
	chunks         []sieveChunk // unexported full chunk table for Lean emission
}

func markSieveBudgetExhausted(r *report, which string) {
	r.Status = unresolved
	if r.Sieve != nil {
		r.Sieve.Budget = which
		r.Sieve.StartResidue = ""
		r.Sieve.EndResidue = ""
		r.Sieve.Survivors = []int{}
		r.Sieve.SurvivorCount = 0
		r.Sieve.ChunkCount = 0
		r.Sieve.setupChunks = nil
		r.Sieve.chunks = nil
	}
}

func parseModularSieveSpec(obj map[string]any, s *spec) (*spec, error) {
	if s.domain != "nat" {
		return nil, fmt.Errorf("modular_sieve requires domain nat")
	}
	if _, err := fields(obj, "id mode domain base offsets modulus start stop chunk_size max_output_bytes max_steps max_bits max_states"); err != nil {
		return nil, err
	}
	var err error
	for _, limit := range []struct {
		name     string
		dest     *int
		min, max int
	}{
		{"max_steps", &s.maxSteps, 1, maxCount},
		{"max_bits", &s.maxBits, 1, maxBits},
		{"max_states", &s.maxStates, 1, maxCount},
	} {
		*limit.dest, err = count(obj[limit.name], limit.name, limit.min, limit.max)
		if err != nil {
			return nil, err
		}
	}

	sv := &sieveSpec{}
	sv.base, err = integer(obj["base"], "nat")
	if err != nil {
		return nil, fmt.Errorf("base: %w", err)
	}
	if sv.base.Cmp(big.NewInt(2)) < 0 {
		return nil, fmt.Errorf("base must be >= 2")
	}

	rawOffsets, ok := obj["offsets"].([]any)
	if !ok || len(rawOffsets) == 0 || len(rawOffsets) > maxSieveOffsets {
		return nil, fmt.Errorf("offsets must be a nonempty array of 1 to %d positive integers", maxSieveOffsets)
	}
	seenOffsets := make(map[string]bool, len(rawOffsets))
	for _, item := range rawOffsets {
		k, err := integer(item, "nat")
		if err != nil {
			return nil, fmt.Errorf("offsets: %w", err)
		}
		if k.Sign() <= 0 {
			return nil, fmt.Errorf("offsets must be positive integers")
		}
		ks := k.String()
		if seenOffsets[ks] {
			return nil, fmt.Errorf("duplicate offset %s", ks)
		}
		seenOffsets[ks] = true
		sv.offsets = append(sv.offsets, k)
	}

	sv.modulus, err = integer(obj["modulus"], "nat")
	if err != nil {
		return nil, fmt.Errorf("modulus: %w", err)
	}
	if sv.modulus.Cmp(big.NewInt(1)) <= 0 {
		return nil, fmt.Errorf("modulus must be > 1")
	}

	sv.start, err = count(obj["start"], "start", 0, maxCount-1)
	if err != nil {
		return nil, err
	}
	sv.stop, err = count(obj["stop"], "stop", sv.start+1, maxCount)
	if err != nil {
		return nil, err
	}
	sv.chunkSize, err = count(obj["chunk_size"], "chunk_size", 1, maxSieveChunkSize)
	if err != nil {
		return nil, err
	}
	sv.maxOutputBytes, err = count(obj["max_output_bytes"], "max_output_bytes", 1, maxSieveOutputBytes)
	if err != nil {
		return nil, err
	}

	okCap, satIdx := exceedsModulusByCappedSquaring(sv.base, sv.modulus, sv.start)
	if !okCap {
		return nil, fmt.Errorf("modulus must satisfy 1 < M < b^(2^a)")
	}
	sv.satIdx = satIdx

	s.sieve = sv
	return s, nil
}

// exceedsModulusByCappedSquaring checks b^(2^a) > M without constructing b^(2^a)
// (testing v > floor(M / v) before each squaring) and returns the smallest index
// satIdx in [0, a] where b^(2^satIdx) > M.
func exceedsModulusByCappedSquaring(b, m *big.Int, a int) (bool, int) {
	if b.Cmp(m) > 0 {
		return true, 0
	}
	v := new(big.Int).Set(b)
	q := new(big.Int)
	for i := 1; i <= a; i++ {
		q.Quo(m, v)
		if v.Cmp(q) > 0 {
			return true, i
		}
		v.Mul(v, v)
		if v.Cmp(m) > 0 {
			return true, i
		}
	}
	return false, 0
}

func runModularSieve(s *spec, digest string) report {
	sv := s.sieve
	offsetsStr := make([]string, len(sv.offsets))
	for i, k := range sv.offsets {
		offsetsStr[i] = k.String()
	}
	sr := &sieveReport{
		Base:           sv.base.String(),
		Offsets:        offsetsStr,
		Modulus:        sv.modulus.String(),
		Start:          sv.start,
		Stop:           sv.stop,
		ChunkSize:      sv.chunkSize,
		MaxOutputBytes: sv.maxOutputBytes,
		Survivors:      []int{},
	}
	r := report{
		ID:         s.id,
		Mode:       s.mode,
		Domain:     s.domain,
		SpecSHA256: digest,
		Status:     sieveCertified,
		Sieve:      sr,
	}

	failBudget := func(which string) report {
		markSieveBudgetExhausted(&r, which)
		return r
	}

	// Pre-allocation output-size lower-bound check: reject impossible chunk counts
	// before allocating chunk tables or running long replays.
	sieveChunkCount := (sv.stop - sv.start + sv.chunkSize - 1) / sv.chunkSize
	setupChunkCount := 0
	if sv.start > 0 {
		setupChunkCount = (sv.start + sv.chunkSize - 1) / sv.chunkSize
	}
	if int64(sieveChunkCount+setupChunkCount)*minBytesPerSieveChunk > int64(sv.maxOutputBytes) {
		return failBudget("max_output_bytes")
	}

	checkBits := func(v *big.Int) bool {
		return v.BitLen() <= s.maxBits
	}

	if !checkBits(sv.base) || !checkBits(sv.modulus) {
		return failBudget("max_bits")
	}
	for _, k := range sv.offsets {
		if !checkBits(k) {
			return failBudget("max_bits")
		}
	}

	visited := make(map[string]struct{})
	recordState := func(x *big.Int) bool {
		key := x.String()
		if _, ok := visited[key]; !ok {
			if len(visited) >= s.maxStates {
				return false
			}
			visited[key] = struct{}{}
		}
		return true
	}

	// Chunked setup from r = 0 to r = start (counts toward max_steps, max_bits, max_states).
	x := new(big.Int).Mod(sv.base, sv.modulus)
	if !checkBits(x) {
		return failBudget("max_bits")
	}
	if !recordState(x) {
		return failBudget("max_states")
	}

	sq := new(big.Int)
	steps := 0
	var setupChunks []setupChunk
	for sStart := 0; sStart < sv.start; sStart += sv.chunkSize {
		sEnd := sStart + sv.chunkSize
		if sEnd > sv.start {
			sEnd = sv.start
		}
		sc := setupChunk{
			Start:    sStart,
			Len:      sEnd - sStart,
			StartRes: x.String(),
		}
		for i := sStart; i < sEnd; i++ {
			if steps >= s.maxSteps {
				return failBudget("max_steps")
			}
			sq.Mul(x, x)
			if !checkBits(sq) {
				return failBudget("max_bits")
			}
			x = new(big.Int).Mod(sq, sv.modulus)
			steps++
			if !recordState(x) {
				return failBudget("max_states")
			}
		}
		sc.EndRes = x.String()
		setupChunks = append(setupChunks, sc)
	}

	sr.StartResidue = x.String()
	one := big.NewInt(1)
	tmpSum := new(big.Int)
	tmpTerm := new(big.Int)
	tmpProd := new(big.Int)
	tmpGCD := new(big.Int)

	var allSurvivors []int
	var chunks []sieveChunk

	for chunkStart := sv.start; chunkStart < sv.stop; chunkStart += sv.chunkSize {
		chunkEnd := chunkStart + sv.chunkSize
		if chunkEnd > sv.stop {
			chunkEnd = sv.stop
		}
		ch := sieveChunk{
			Start:    chunkStart,
			Len:      chunkEnd - chunkStart,
			StartRes: x.String(),
		}
		for idx := chunkStart; idx < chunkEnd; idx++ {
			if steps >= s.maxSteps {
				return failBudget("max_steps")
			}
			acc := new(big.Int).Mod(one, sv.modulus)
			for _, k := range sv.offsets {
				tmpSum.Add(x, k)
				if !checkBits(tmpSum) {
					return failBudget("max_bits")
				}
				tmpTerm.Mod(tmpSum, sv.modulus)
				tmpProd.Mul(acc, tmpTerm)
				if !checkBits(tmpProd) {
					return failBudget("max_bits")
				}
				acc.Mod(tmpProd, sv.modulus)
			}
			tmpGCD.GCD(nil, nil, sv.modulus, acc)
			if tmpGCD.Cmp(one) == 0 {
				ch.Survivors = append(ch.Survivors, idx)
				allSurvivors = append(allSurvivors, idx)
			}
			sq.Mul(x, x)
			if !checkBits(sq) {
				return failBudget("max_bits")
			}
			x = new(big.Int).Mod(sq, sv.modulus)
			steps++
			if !recordState(x) {
				return failBudget("max_states")
			}
		}
		ch.EndRes = x.String()
		chunks = append(chunks, ch)
	}

	sr.EndResidue = x.String()
	if allSurvivors != nil {
		sr.Survivors = allSurvivors
	}
	sr.SurvivorCount = len(sr.Survivors)
	sr.ChunkCount = len(chunks)
	sr.setupChunks = setupChunks
	sr.chunks = chunks
	r.States = len(visited)
	r.Transitions = steps
	return r
}
