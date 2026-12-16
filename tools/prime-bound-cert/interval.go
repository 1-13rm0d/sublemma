package main

import (
	"fmt"
	"math"
	"math/big"
	"sort"
	"time"
)

const (
	maxIntervalCount        = 4096
	maxIntervalK            = 64
	maxIntervalWitnessTotal = 16384
	maxIntervalTotalSpan    = 10_000_000
	defaultIntervalBlock    = 65536
)

// OpenInterval represents a bounded open integer interval (lo, hi).
type OpenInterval struct {
	Lo uint64 `json:"lo"`
	Hi uint64 `json:"hi"`
}

// IntervalWitnessRow records the deterministic witness primes strictly inside (lo, hi).
type IntervalWitnessRow struct {
	Lo        uint64   `json:"lo"`
	Hi        uint64   `json:"hi"`
	Witnesses []uint64 `json:"witnesses"`
}

func intervalSieveBounds(intervals []OpenInterval) (sieveLo, sieveHi uint64, hasInterior bool) {
	for _, iv := range intervals {
		if iv.Hi <= iv.Lo+1 {
			continue
		}
		lo := iv.Lo + 1
		if lo < 2 {
			lo = 2
		}
		hi := iv.Hi - 1
		if lo > hi {
			continue
		}
		if !hasInterior {
			sieveLo = lo
			sieveHi = hi
			hasInterior = true
		} else {
			if lo < sieveLo {
				sieveLo = lo
			}
			if hi > sieveHi {
				sieveHi = hi
			}
		}
	}
	return sieveLo, sieveHi, hasInterior
}

func countIntervalSieveBlocks(sieveLo, sieveHi, blockSize uint64) uint64 {
	var total uint64
	for rangeLo := sieveLo; rangeLo <= sieveHi; {
		rangeHi := rangeLo + maxSieveSpan - 1
		if rangeHi < rangeLo || rangeHi > sieveHi {
			rangeHi = sieveHi
		}
		total += ((rangeHi - rangeLo) / blockSize) + 1
		if rangeHi == sieveHi {
			break
		}
		rangeLo = rangeHi + 1
	}
	return total
}

// ValidateIntervalWitnessRows validates supplied witness rows against open intervals (lo, hi) and k.
// Rejects wrong row count, shortfall/excess witness counts, endpoint/out-of-bounds witnesses,
// duplicate/unsorted witnesses, and composite witnesses fail-closed.
func ValidateIntervalWitnessRows(intervals []OpenInterval, k int, rows [][]uint64) (string, string) {
	if len(intervals) == 0 || k < 1 {
		return "invalid_interval_query", fmt.Sprintf("require non-empty intervals (got %d) and k >= 1 (got %d)", len(intervals), k)
	}
	if len(rows) != len(intervals) {
		return "row_count_mismatch", fmt.Sprintf("claimed_rows len %d != intervals len %d", len(rows), len(intervals))
	}
	for i, iv := range intervals {
		row := rows[i]
		if len(row) < k {
			return "insufficient_witnesses", fmt.Sprintf("interval[%d] (%d, %d) has %d witness(es) < k=%d", i, iv.Lo, iv.Hi, len(row), k)
		}
		if len(row) > k {
			return "excess_witnesses", fmt.Sprintf("interval[%d] (%d, %d) has %d witness(es) > k=%d", i, iv.Lo, iv.Hi, len(row), k)
		}
		for j, w := range row {
			if w == iv.Lo || w == iv.Hi {
				return "endpoint_witness", fmt.Sprintf("interval[%d] (%d, %d) witness[%d]=%d equals interval endpoint", i, iv.Lo, iv.Hi, j, w)
			}
			if w < iv.Lo || w > iv.Hi {
				return "out_of_bounds_witness", fmt.Sprintf("interval[%d] (%d, %d) witness[%d]=%d is outside open interval", i, iv.Lo, iv.Hi, j, w)
			}
			if j > 0 {
				if w == row[j-1] {
					return "duplicate_witness", fmt.Sprintf("interval[%d] (%d, %d) duplicate witness %d at index %d", i, iv.Lo, iv.Hi, w, j)
				}
				if w < row[j-1] {
					return "unsorted_witnesses", fmt.Sprintf("interval[%d] (%d, %d) witnesses not strictly increasing at index %d (%d < %d)", i, iv.Lo, iv.Hi, j, w, row[j-1])
				}
			}
			if !isPrimeUint64(w) {
				return "composite_witness", fmt.Sprintf("interval[%d] (%d, %d) witness[%d]=%d is not prime", i, iv.Lo, iv.Hi, j, w)
			}
		}
	}
	return "", ""
}

// ExportIntervalWitnesses streams the segmented sieve across consecutive capped ranges and
// blocks without resetting active interval state, returning the first k primes strictly inside
// each ordered open interval (lo, hi).
func ExportIntervalWitnesses(intervals []OpenInterval, k int, blockSize uint64) ([]IntervalWitnessRow, int64, string, string) {
	return ExportIntervalWitnessesWithMode(intervals, k, blockSize, "first", k, defaultWitnessScoreConfig())
}

// ExportIntervalWitnessesWithMode exports k prime witnesses per open interval using either
// "first" (first k primes) or "cheapest" (lowest certificate-cost k primes among the first
// max(k, candidateLimit) primes in each interval, returned sorted ascending).
func ExportIntervalWitnessesWithMode(intervals []OpenInterval, k int, blockSize uint64, selectMode string, candidateLimit int, scoreCfg WitnessScoreConfig) ([]IntervalWitnessRow, int64, string, string) {
	start := time.Now()
	if len(intervals) == 0 || k < 1 {
		return nil, time.Since(start).Milliseconds(), "invalid_interval_query", fmt.Sprintf("require non-empty intervals (got %d) and k >= 1 (got %d)", len(intervals), k)
	}
	if selectMode == "" {
		selectMode = "first"
	}
	if selectMode != "first" && selectMode != "cheapest" {
		return nil, time.Since(start).Milliseconds(), "invalid_select_mode", fmt.Sprintf("unsupported select_mode %q", selectMode)
	}
	collectCap := k
	if selectMode == "cheapest" {
		if candidateLimit > maxCandidateLimit {
			candidateLimit = maxCandidateLimit
		}
		if candidateLimit > collectCap {
			collectCap = candidateLimit
		}
	}
	if blockSize == 0 || blockSize > maxSieveSpan {
		blockSize = defaultIntervalBlock
	}

	rows := make([]IntervalWitnessRow, len(intervals))
	for i, iv := range intervals {
		rows[i] = IntervalWitnessRow{
			Lo:        iv.Lo,
			Hi:        iv.Hi,
			Witnesses: make([]uint64, 0, collectCap),
		}
	}

	sieveLo, sieveHi, hasInterior := intervalSieveBounds(intervals)
	if !hasInterior {
		genMS := time.Since(start).Milliseconds()
		return nil, genMS, "insufficient_witnesses", fmt.Sprintf("interval[0] (%d, %d) has 0 primes < k=%d", intervals[0].Lo, intervals[0].Hi, k)
	}

	root := uint64(math.Sqrt(float64(sieveHi)))
	for root*root > sieveHi {
		root--
	}
	for (root+1)*(root+1) <= sieveHi {
		root++
	}
	basePrimes := smallPrimesUpTo(root)

	// Active interval cursor persists across both consecutive capped sieve ranges and blocks.
	idx := 0
	doneAll := false

	for rangeLo := sieveLo; rangeLo <= sieveHi && !doneAll; {
		rangeHi := rangeLo + maxSieveSpan - 1
		if rangeHi < rangeLo || rangeHi > sieveHi {
			rangeHi = sieveHi
		}

		for lo := rangeLo; lo <= rangeHi && !doneAll; {
			hi := lo + blockSize - 1
			if hi < lo || hi > rangeHi {
				hi = rangeHi
			}
			span := hi - lo + 1
			isComp := make([]bool, span)
			for _, p := range basePrimes {
				mStart := p * p
				if mStart < lo {
					rem := lo % p
					if rem == 0 {
						mStart = lo
					} else {
						mStart = lo + (p - rem)
					}
				}
				for m := mStart; m <= hi; m += p {
					isComp[m-lo] = true
				}
			}

			for off := uint64(0); off < span; off++ {
				if isComp[off] {
					continue
				}
				val := lo + off
				// Advance past any intervals whose upper bound has been reached or exceeded.
				for idx < len(intervals) && val >= intervals[idx].Hi {
					if len(rows[idx].Witnesses) < k {
						genMS := time.Since(start).Milliseconds()
						return nil, genMS, "insufficient_witnesses", fmt.Sprintf("interval[%d] (%d, %d) has only %d prime(s) < k=%d", idx, intervals[idx].Lo, intervals[idx].Hi, len(rows[idx].Witnesses), k)
					}
					idx++
				}
				if idx >= len(intervals) {
					doneAll = true
					break
				}
				if val > intervals[idx].Lo && val < intervals[idx].Hi && len(rows[idx].Witnesses) < collectCap {
					rows[idx].Witnesses = append(rows[idx].Witnesses, val)
					if len(rows[idx].Witnesses) == collectCap {
						idx++
						if idx >= len(intervals) {
							doneAll = true
							break
						}
					}
				}
			}

			if hi == rangeHi {
				break
			}
			lo = hi + 1
		}

		if rangeHi == sieveHi {
			break
		}
		rangeLo = rangeHi + 1
	}

	for i := range rows {
		if len(rows[i].Witnesses) < k {
			genMS := time.Since(start).Milliseconds()
			return nil, genMS, "insufficient_witnesses", fmt.Sprintf("interval[%d] (%d, %d) has only %d prime(s) < k=%d", i, rows[i].Lo, rows[i].Hi, len(rows[i].Witnesses), k)
		}
	}

	if selectMode == "cheapest" {
		primBound := scoreCfg.PrimorialBound
		if primBound < minPrimorialBound || primBound > maxPrimorialBound {
			primBound = defaultPrimorialBound
		}
		primorial, smallPrimes := buildPrimorial(primBound)
		globalBudget := maxAggregatePollardBudget
		for i := range rows {
			cands := rows[i].Witnesses
			if len(cands) > k {
				type scoredCand struct {
					val  uint64
					cost int
				}
				scored := make([]scoredCand, len(cands))
				for j, v := range cands {
					sc := scorePrimeWitnessWithPrimorial(new(big.Int).SetUint64(v), primorial, smallPrimes, scoreCfg.PollardIters, 0, &globalBudget)
					scored[j] = scoredCand{val: v, cost: sc.Cost}
				}
				sort.Slice(scored, func(a, b int) bool {
					if scored[a].cost != scored[b].cost {
						return scored[a].cost < scored[b].cost
					}
					return scored[a].val < scored[b].val
				})
				chosen := make([]uint64, k)
				for j := 0; j < k; j++ {
					chosen[j] = scored[j].val
				}
				sort.Slice(chosen, func(a, b int) bool { return chosen[a] < chosen[b] })
				rows[i].Witnesses = chosen
			}
		}
	}

	rawRows := make([][]uint64, len(rows))
	for i := range rows {
		rawRows[i] = rows[i].Witnesses
	}
	if reason, detail := ValidateIntervalWitnessRows(intervals, k, rawRows); reason != "" {
		genMS := time.Since(start).Milliseconds()
		return nil, genMS, reason, detail
	}

	genMS := time.Since(start).Milliseconds()
	return rows, genMS, "", ""
}

func verifyIntervalWitnesses(spec *Spec, res Result) Result {
	if spec.HasClaimedRows {
		if reason, detail := ValidateIntervalWitnessRows(spec.Intervals, spec.IntervalK, spec.ClaimedRows); reason != "" {
			res.Reason = reason
			res.Detail = detail
			return res
		}
		rows := make([]IntervalWitnessRow, len(spec.Intervals))
		total := 0
		for i, iv := range spec.Intervals {
			w := append([]uint64(nil), spec.ClaimedRows[i]...)
			rows[i] = IntervalWitnessRow{Lo: iv.Lo, Hi: iv.Hi, Witnesses: w}
			total += len(w)
		}
		res.OK = true
		res.IntervalRows = rows
		res.WitnessCount = total
		return res
	}

	selectMode := spec.IntervalSelectMode
	if selectMode == "" {
		selectMode = "first"
	}
	candLimit := spec.IntervalCandidateLimit
	if candLimit == 0 {
		candLimit = defaultCandidateLimit
	}
	rows, _, reason, detail := ExportIntervalWitnessesWithMode(spec.Intervals, spec.IntervalK, spec.BlockSize, selectMode, candLimit, defaultWitnessScoreConfig())
	if reason != "" {
		res.Reason = reason
		res.Detail = detail
		return res
	}
	total := 0
	for _, row := range rows {
		total += len(row.Witnesses)
	}
	res.OK = true
	res.IntervalRows = rows
	res.WitnessCount = total
	return res
}
