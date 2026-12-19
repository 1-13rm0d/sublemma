package main

import (
	"fmt"
	"math"
	"math/big"
	"reflect"
	"testing"
)

func TestMod96AndMod48MasksExhaustive(t *testing.T) {
	for _, tc := range []struct {
		q  int
		k1 []uint64
		k5 []uint64
	}{
		{96, mod96SqMaskK1[:], mod96SqMaskK5[:]},
		{48, mod48SqMaskK1[:], mod48SqMaskK5[:]},
	} {
		period := tc.q / 2
		for j := 0; j < tc.q; j++ {
			if (j+period)*(j+period)%tc.q != j*j%tc.q {
				t.Fatalf("q=%d j=%d: square period is not %d", tc.q, j, period)
			}
		}
		for _, k := range []int{1, 5} {
			table := tc.k1
			if k == 5 {
				table = tc.k5
			}
			for m, mask := range table {
				if mask>>period != 0 {
					t.Fatalf("q=%d k=%d m=%d: bits beyond period: %#x", tc.q, k, m, mask)
				}
				for j := 0; j < tc.q; j++ {
					want := false
					for s := 0; s < tc.q; s++ {
						if (s*s+k*j*j)%tc.q == m {
							want = true
							break
						}
					}
					got := mask&(uint64(1)<<uint(j%period)) != 0
					if got != want {
						t.Fatalf("q=%d k=%d m=%d j=%d: got %t, want %t", tc.q, k, m, j, got, want)
					}
				}
			}
		}
	}
}

type residueMaskWalkResult struct {
	values   []uint64
	atSteps  []int64
	steps    int64
	hitLimit bool
	complete bool
}

// naiveResidueMaskWalk deliberately advances the logical step one value at a
// time, including for values rejected by the mask.
func naiveResidueMaskWalk(lo, hi, mask, period uint64, desc bool, steps *int64, maxSteps int64, hitLimit *bool, fn func(uint64) bool) bool {
	if lo > hi {
		return true
	}
	v, end := lo, hi
	if desc {
		v, end = hi, lo
	}
	for {
		if *steps >= maxSteps {
			*steps = maxSteps
			*hitLimit = true
			return false
		}
		(*steps)++
		if *steps >= maxSteps {
			*steps = maxSteps
			*hitLimit = true
			return false
		}
		if mask&(uint64(1)<<(v%period)) != 0 && !fn(v) {
			return false
		}
		if v == end {
			return true
		}
		if desc {
			v--
		} else {
			v++
		}
	}
}

func runResidueMaskWalk(lo, hi, mask, period uint64, desc, naive bool, start, cap int64, stop int) residueMaskWalkResult {
	r := residueMaskWalkResult{steps: start}
	visit := func(v uint64) bool {
		r.values = append(r.values, v)
		r.atSteps = append(r.atSteps, r.steps)
		return stop == 0 || len(r.values) != stop
	}
	switch {
	case naive:
		r.complete = naiveResidueMaskWalk(lo, hi, mask, period, desc, &r.steps, cap, &r.hitLimit, visit)
	case desc:
		r.complete = walkResidueMaskDesc(hi, lo, mask, period, &r.steps, cap, &r.hitLimit, visit)
	default:
		r.complete = walkResidueMaskAsc(lo, hi, mask, period, &r.steps, cap, &r.hitLimit, visit)
	}
	return r
}

func TestWalkResidueMaskEquivalence(t *testing.T) {
	for _, period := range []uint64{24, 48} {
		full := (uint64(1) << period) - 1
		masks := []uint64{
			0,
			full,
			1,
			uint64(1) << (period / 2),
			uint64(1) << (period - 1),
			0x555555555555 & full,
			0xaaaaaaaaaaaa & full,
			1 | uint64(1)<<(period-1),
			0x810008004021 & full,
		}
		rows := [][2]uint64{
			{1, 0},
			{0, 0},
			{1, 1},
			{period - 1, period - 1},
			{period, period},
			{0, 1},
			{0, period - 1},
			{0, period},
			{3, period - 3},
			{period - 1, period + 1},
			{7, 2*period + 3},
			{period + 5, 3*period - 7},
			{2*period - 3, 5*period + 9},
			{0, 4*period + 5},
			{math.MaxUint64, math.MaxUint64},
			{math.MaxUint64 - 3*period - 7, math.MaxUint64},
		}
		for _, row := range rows {
			lo, hi := row[0], row[1]
			rowLen := int64(0)
			if lo <= hi {
				rowLen = int64(hi-lo) + 1
			}
			for _, mask := range masks {
				for _, desc := range []bool{false, true} {
					const start int64 = 7
					all := runResidueMaskWalk(lo, hi, mask, period, desc, true, start, start+rowLen+2, 0)
					stops := []int{0}
					if n := len(all.values); n != 0 {
						stops = append(stops, 1)
						if n > 2 {
							stops = append(stops, (n+1)/2)
						}
						if n > 1 {
							stops = append(stops, n)
						}
					}
					for cap := int64(0); cap <= start+rowLen+2; cap++ {
						for _, stop := range stops {
							want := runResidueMaskWalk(lo, hi, mask, period, desc, true, start, cap, stop)
							got := runResidueMaskWalk(lo, hi, mask, period, desc, false, start, cap, stop)
							if !reflect.DeepEqual(got, want) {
								t.Fatalf("period=%d row=[%d,%d] mask=%#x desc=%t start=%d cap=%d stop=%d:\ngot  %+v\nwant %+v",
									period, lo, hi, mask, desc, start, cap, stop, got, want)
							}
						}
					}
				}
			}
		}
	}

	// The inclusive length of this row cannot be represented by uint64.
	// A finite cap must still select exactly its evaluable prefix.
	for _, desc := range []bool{false, true} {
		for _, mask := range []uint64{0, 1, (1 << 48) - 1} {
			for _, cap := range []int64{0, 1, 2, 48, 49, 102} {
				want := runResidueMaskWalk(0, math.MaxUint64, mask, 48, desc, true, 0, cap, 0)
				got := runResidueMaskWalk(0, math.MaxUint64, mask, 48, desc, false, 0, cap, 0)
				if !reflect.DeepEqual(got, want) {
					t.Fatalf("full uint64 row mask=%#x desc=%t cap=%d: got %+v, want %+v", mask, desc, cap, got, want)
				}
			}
		}
	}

	for _, desc := range []bool{false, true} {
		for _, cap := range []int64{math.MaxInt64 - 1, math.MaxInt64} {
			want := runResidueMaskWalk(0, 100, (1<<48)-1, 48, desc, true, math.MaxInt64-3, cap, 0)
			got := runResidueMaskWalk(0, 100, (1<<48)-1, 48, desc, false, math.MaxInt64-3, cap, 0)
			if !reflect.DeepEqual(got, want) {
				t.Fatalf("near MaxInt64 desc=%t cap=%d: got %+v, want %+v", desc, cap, got, want)
			}
		}
	}
}

func TestWalkResidueMaskAllocs(t *testing.T) {
	var sum uint64
	visit := func(v uint64) bool {
		sum += v
		return true
	}
	allocs := testing.AllocsPerRun(1000, func() {
		var steps int64
		var limited bool
		walkMod96Asc(3, 256, 0x810008004021, &steps, 1000, &limited, visit)
		walkMod96Desc(256, 3, 0x810008004021, &steps, 1000, &limited, visit)
	})
	if allocs != 0 {
		t.Fatalf("row walkers allocated %g times per run", allocs)
	}
	if sum == 0 {
		t.Fatal("row walkers did not visit any candidates")
	}
}

type maskSearchCase struct {
	n           int64
	maxX        int64
	targetCount int64
	maxSteps    int64
}

type maskSearchResult struct {
	steps     int64
	outcome   string
	witnesses [][4]int64
}

func runMaskSearch(t testing.TB, tc maskSearchCase) maskSearchResult {
	t.Helper()
	rec, err := SearchSquarePlusSquareFactorPair(uint64(tc.n), FactorPairSearchOptions{
		MaxX:        uint64(tc.maxX),
		TargetCount: int(tc.targetCount),
		MaxSteps:    tc.maxSteps,
	})
	if err != nil {
		t.Fatalf("n=%d: search failed: %v", tc.n, err)
	}
	res := maskSearchResult{
		steps:   rec.Coverage.StepsUsed,
		outcome: string(rec.Outcome),
	}
	if len(rec.Witnesses) > 0 {
		res.witnesses = make([][4]int64, len(rec.Witnesses))
		for i, w := range rec.Witnesses {
			res.witnesses[i] = [4]int64{int64(w.X), int64(w.Y), int64(w.Z), int64(w.W)}
		}
	}
	return res
}

// A full mask disables residue pruning without changing the search's row
// construction, exact square checks, witness ordering, or stopping rules.
// These tests deliberately run serially while the tables are substituted.
func runUnmaskedSearch(t testing.TB, tc maskSearchCase) maskSearchResult {
	t.Helper()
	savedK1, savedK5 := mod96SqMaskK1, mod96SqMaskK5
	defer func() {
		mod96SqMaskK1, mod96SqMaskK5 = savedK1, savedK5
	}()
	const full = (uint64(1) << 48) - 1
	for m := range mod96SqMaskK1 {
		mod96SqMaskK1[m] = full
		mod96SqMaskK5[m] = full
	}
	return runMaskSearch(t, tc)
}

func TestSearchSquarePlusSquareFactorPairMaskBoundaryAndBand(t *testing.T) {
	const bigN int64 = 4_000_000_008_000_000_087
	limited := fmt.Sprint(OutcomeResourceLimit)
	for _, tc := range []struct {
		cap    int64
		target int64
		steps  int64
		want   [][4]int64
	}{
		{2, 0, 2, nil},
		{3, 1, 2, [][4]int64{{0, 0, 1, 1}}},
		{3, 0, 3, [][4]int64{{0, 0, 1, 1}, {0, 1, 0, 1}}},
	} {
		got := runMaskSearch(t, maskSearchCase{n: 2, maxSteps: tc.cap, targetCount: tc.target})
		if got.steps != tc.steps || !reflect.DeepEqual(got.witnesses, tc.want) {
			t.Fatalf("n=2 cap=%d target=%d: got %+v, want steps=%d witnesses=%v",
				tc.cap, tc.target, got, tc.steps, tc.want)
		}
		if tc.cap == 2 && got.outcome != limited {
			t.Fatalf("n=2 cap=2: outcome=%s, want %s", got.outcome, limited)
		}
	}

	full := runMaskSearch(t, maskSearchCase{n: 10730903, maxSteps: math.MaxInt64})
	if full.steps != 1448205 || len(full.witnesses) != 49 {
		t.Fatalf("n=10730903: steps=%d witnesses=%d, want 1448205 and 49", full.steps, len(full.witnesses))
	}
	first := runMaskSearch(t, maskSearchCase{n: 10730903, maxSteps: 190078, targetCount: 1})
	if first.steps != 190077 || len(first.witnesses) != 1 || first.witnesses[0] != full.witnesses[0] {
		t.Fatalf("n=10730903 first hit: got %+v, want step 190077 and %v", first, full.witnesses[0])
	}
	before := runMaskSearch(t, maskSearchCase{n: 10730903, maxSteps: 190077, targetCount: 1})
	if before.steps != 190077 || before.outcome != limited || len(before.witnesses) != 0 {
		t.Fatalf("n=10730903 stop before first hit: got %+v", before)
	}

	bigHit := runMaskSearch(t, maskSearchCase{n: bigN, maxX: 1, targetCount: 1, maxSteps: 64})
	if bigHit.steps != 1 || len(bigHit.witnesses) != 1 {
		t.Fatalf("big.Int first hit: got %+v", bigHit)
	}
	m, ok := new(big.Int).SetString("20000000040000000381", 10)
	if !ok {
		t.Fatal("invalid big.Int fixture")
	}
	var scratch big.Int
	if m.IsUint64() || bigMod96(m, &scratch) != 93 {
		t.Fatalf("unexpected big.Int fixture: M=%s M mod 96=%d", m, bigMod96(m, &scratch))
	}
	w := bigHit.witnesses[0][3]
	if w < 0 || w%48 != 34 {
		t.Fatalf("big.Int first hit: w=%d, want w mod 48 = 34", w)
	}
	var remainder big.Int
	remainder.SetInt64(w)
	remainder.Mul(&remainder, &remainder)
	remainder.Mul(&remainder, big.NewInt(5))
	remainder.Sub(m, &remainder)
	if remainder.Cmp(big.NewInt(361)) != 0 || mod96SqMaskK5[93]&(uint64(1)<<34) == 0 {
		t.Fatalf("big.Int first hit: M-5w²=%s mask=%#x", &remainder, mod96SqMaskK5[93])
	}

	for _, band := range [][2]int64{{1, 256}, {4096, 4351}} {
		count := 0
		for n := band[0]; n <= band[1]; n++ {
			tc := maskSearchCase{n: n, maxSteps: math.MaxInt64}
			want := runUnmaskedSearch(t, tc)
			got := runMaskSearch(t, tc)
			if !reflect.DeepEqual(got, want) {
				t.Fatalf("n=%d: masked=%+v, unmasked=%+v", n, got, want)
			}
			count += len(got.witnesses)
		}
		if band[0] == 1 && count != 3101 {
			t.Fatalf("n=1..256: got %d tuples, want 3101", count)
		}
	}

	tc := maskSearchCase{n: 1048577, maxSteps: math.MaxInt64}
	want := runUnmaskedSearch(t, tc)
	got := runMaskSearch(t, tc)
	if !reflect.DeepEqual(got, want) {
		t.Fatalf("n=1048577: masked=%+v, unmasked=%+v", got, want)
	}
	var haveZero, havePositive bool
	for _, tuple := range got.witnesses {
		haveZero = haveZero || tuple[0] == 0
		havePositive = havePositive || tuple[0] > 0
	}
	if !haveZero || !havePositive {
		t.Fatalf("n=1048577: x=0 witnesses=%t positive-x witnesses=%t", haveZero, havePositive)
	}
}

type residueMaskBenchmarkRow struct {
	m      uint64
	bigM   *big.Int
	lo, hi uint64
	k      uint64
	desc   bool
}

type residueMaskBenchmarkResult struct {
	steps    int64
	limited  bool
	count    int64
	checksum uint64
}

type residueMaskBenchmarkWorkload struct {
	rows     []residueMaskBenchmarkRow
	maxSteps int64
	target   int64
}

func residueMaskBenchmarkRows(n uint64, steps int64) []residueMaskBenchmarkRow {
	// Keep the rows independent of the pruning variant. The final row is
	// clipped to the requested logical workload, never to a survivor count.
	rows := make([]residueMaskBenchmarkRow, 0, 512)
	for x := uint64(0); steps > 0 && x*x <= n; x++ {
		m := n - x*x
		hi := uint64(math.Sqrt(float64(m)))
		for (hi+1)*(hi+1) <= m {
			hi++
		}
		for hi*hi > m {
			hi--
		}
		if int64(hi)+1 > steps {
			hi = uint64(steps - 1)
		}
		if x == 0 {
			rows = append(rows, residueMaskBenchmarkRow{m: m, hi: hi, k: 1})
		} else {
			rows = append(rows, residueMaskBenchmarkRow{m: 5 * m, hi: hi, k: 5, desc: true})
		}
		steps -= int64(hi) + 1
	}
	return rows
}

func runResidueMaskBenchmark(work residueMaskBenchmarkWorkload, variant int) residueMaskBenchmarkResult {
	var result residueMaskBenchmarkResult
	var scratch, value, square, remainder, root, five big.Int
	five.SetInt64(5)
	for rowIndex := range work.rows {
		row := &work.rows[rowIndex]
		visit := func(v uint64) bool {
			var s uint64
			if row.bigM == nil {
				r := row.m - row.k*v*v
				s = uint64(math.Sqrt(float64(r)))
				if s*s != r {
					return true
				}
			} else {
				value.SetUint64(v)
				square.Mul(&value, &value)
				square.Mul(&square, &five)
				remainder.Sub(row.bigM, &square)
				if remainder.Sign() < 0 {
					return true
				}
				root.Sqrt(&remainder)
				square.Mul(&root, &root)
				if square.Cmp(&remainder) != 0 {
					return true
				}
				s = root.Uint64()
			}
			result.count++
			result.checksum = result.checksum*1099511628211 ^ uint64(rowIndex)
			result.checksum = result.checksum*1099511628211 ^ v
			result.checksum = result.checksum*1099511628211 ^ s
			result.checksum = result.checksum*1099511628211 ^ uint64(result.steps)
			return work.target == 0 || result.count < work.target
		}

		if variant == 0 {
			// Baseline: advance every logical step and apply only the
			// inexpensive quadratic-residue test modulo 16.
			m := row.m
			if row.bigM != nil {
				m = uint64(row.bigM.Bit(0) | row.bigM.Bit(1)<<1 | row.bigM.Bit(2)<<2 | row.bigM.Bit(3)<<3)
			}
			v, end := row.lo, row.hi
			if row.desc {
				v, end = row.hi, row.lo
			}
			for {
				result.steps++
				if result.steps >= work.maxSteps {
					result.steps = work.maxSteps
					result.limited = true
					return result
				}
				if isPossibleSquareMod16(m-row.k*v*v) && !visit(v) {
					return result
				}
				if v == end {
					break
				}
				if row.desc {
					v--
				} else {
					v++
				}
			}
			continue
		}

		var mask, period uint64
		if variant == 48 {
			period = 24
			m := row.m % 48
			if row.bigM != nil {
				m = scratch.Rem(row.bigM, bigFortyEight).Uint64()
			}
			if row.k == 1 {
				mask = mod48SqMaskK1[m]
			} else {
				mask = mod48SqMaskK5[m]
			}
		} else {
			period = 48
			m := row.m % 96
			if row.bigM != nil {
				m = bigMod96(row.bigM, &scratch)
			}
			if row.k == 1 {
				mask = mod96SqMaskK1[m]
			} else {
				mask = mod96SqMaskK5[m]
			}
		}
		var complete bool
		if row.desc {
			complete = walkResidueMaskDesc(row.hi, row.lo, mask, period, &result.steps, work.maxSteps, &result.limited, visit)
		} else {
			complete = walkResidueMaskAsc(row.lo, row.hi, mask, period, &result.steps, work.maxSteps, &result.limited, visit)
		}
		if !complete {
			return result
		}
	}
	return result
}

var residueMaskBenchmarkSink residueMaskBenchmarkResult

func BenchmarkSquareFactorPairResidueMasks(b *testing.B) {
	const bigN int64 = 4_000_000_008_000_000_087
	bigM := new(big.Int).Mul(big.NewInt(bigN), big.NewInt(5))
	bigM.Sub(bigM, big.NewInt(54))
	if bigM.IsUint64() || bigM.String() != "20000000040000000381" {
		b.Fatalf("invalid big.Int benchmark row: %s", bigM)
	}
	bigRows := []residueMaskBenchmarkRow{
		{bigM: bigM, hi: 2_000_000_002, k: 5, desc: true},
	}

	exhaustive := residueMaskBenchmarkRows(10730903, 1448205)
	x0Rows := make([]residueMaskBenchmarkRow, 0, 1025)
	const x0N uint64 = 1048577
	for y := uint64(0); y*y <= x0N; y++ {
		m := x0N - y*y
		hi := uint64(math.Sqrt(float64(m)))
		x0Rows = append(x0Rows, residueMaskBenchmarkRow{m: m, hi: hi, k: 1})
	}

	for _, tc := range []struct {
		name string
		work residueMaskBenchmarkWorkload
	}{
		{"Exhaustive10730903", residueMaskBenchmarkWorkload{rows: exhaustive, maxSteps: math.MaxInt64}},
		{"X0Heavy1048577", residueMaskBenchmarkWorkload{rows: x0Rows, maxSteps: math.MaxInt64}},
		{"CapInsideGap", residueMaskBenchmarkWorkload{rows: exhaustive, maxSteps: 3275}},
		{"BigIntFirstHit", residueMaskBenchmarkWorkload{rows: bigRows, maxSteps: 64, target: 1}},
		{"BigIntLateExhaustion", residueMaskBenchmarkWorkload{rows: bigRows, maxSteps: 4096}},
	} {
		b.Run(tc.name, func(b *testing.B) {
			want := runResidueMaskBenchmark(tc.work, 0)
			for _, variant := range []struct {
				name string
				mod  int
			}{
				{"BaselineMod16", 0},
				{"Mod48", 48},
				{"Mod96", 96},
			} {
				b.Run(variant.name, func(b *testing.B) {
					got := runResidueMaskBenchmark(tc.work, variant.mod)
					if got != want {
						b.Fatalf("got %+v, baseline %+v", got, want)
					}
					b.ReportAllocs()
					b.ResetTimer()
					for i := 0; i < b.N; i++ {
						got = runResidueMaskBenchmark(tc.work, variant.mod)
					}
					b.StopTimer()
					if got != want {
						b.Fatalf("got %+v, baseline %+v", got, want)
					}
					residueMaskBenchmarkSink = got
					b.ReportMetric(float64(got.steps), "steps/op")
					b.ReportMetric(float64(got.count), "hits/op")
				})
			}
		})
	}
}
