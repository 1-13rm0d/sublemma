package main

import (
	"math"
	"slices"
)

type scanMode string

const (
	scanModeAuto     scanMode = "auto"
	scanModeExact    scanMode = "exact"
	scanModeLSH      scanMode = "lsh"
	autoLSHThreshold          = 256
)

type scanStats struct {
	// Count scorer calls across both passes against all unordered input pairs.
	// A rejected same-name pair may be checked again in the second pass.
	candidatesChecked, totalPairs int64
}

// Zero bands requests an exact scan. Keep the calibrated operating points
// and search the remaining range under a 512-hash per-channel budget.
func selectLSHParams(t float64) (b, r int) {
	switch {
	case !(t >= .25 && t <= 1):
		return 0, 0
	case t == 1:
		return 1, 4
	case t >= .8: // Search for a smaller signature at high thresholds.
	case t >= .6:
		return 13, 3
	case t >= .45:
		return 72, 4
	}
	// With at most four rows per band, minimize signature length subject
	// to 95% ideal MinHash recall and <=5% collisions at Jaccard .15.
	best := 513
	for width := 1; width <= 4; width++ {
		miss, lowMiss := 1-math.Pow(t, float64(width)), 1-math.Pow(.15, float64(width))
		for bands := 1; bands*width < best; bands++ {
			if math.Pow(lowMiss, float64(bands)) < .95 {
				break
			}
			if math.Pow(miss, float64(bands)) <= .05 {
				b, r, best = bands, width, bands*width
				break
			}
		}
	}
	return b, r
}

func splitMix64(x uint64) uint64 {
	x += 0x9e3779b97f4a7c15
	x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9
	x = (x ^ (x >> 27)) * 0x94d049bb133111eb
	return x ^ (x >> 31)
}

type scanIndex struct {
	names, signatures map[string][]int
	links             [][]int32
	seen, candidates  []int
}

func newScanIndex(rows []candidate, b, r int) *scanIndex {
	x := &scanIndex{names: make(map[string][]int), signatures: make(map[string][]int), seen: make([]int, len(rows))}
	for i, a := range rows {
		if a.Root == "" {
			continue
		}
		x.names[a.short] = append(x.names[a.short], i)
		if a.sig != "" && len(a.tokens) > 5 {
			x.signatures[a.sig] = append(x.signatures[a.sig], i)
		}
	}
	x.addChannel(rows, b, r, 0, func(a *candidate) []string { return a.tokens })
	x.addChannel(rows, b, r, 1, func(a *candidate) []string { return a.constants })
	return x
}

// Build one band at a time. Go hashes the array key and compares the
// full tuple on hits. Only the forward links survive each band, so no
// full signature matrix or quadratic list of pairs is retained.
func (x *scanIndex) addChannel(rows []candidate, b, r int, channel uint64, values func(*candidate) []string) {
	intern := make(map[string]uint64)
	sets := make([][]uint64, len(rows))
	for i := range rows {
		if rows[i].Root == "" {
			continue
		}
		words := values(&rows[i])
		sets[i] = make([]uint64, len(words))
		for j, w := range words {
			id := intern[w]
			if id == 0 {
				id = uint64(len(intern)) + 1
				intern[w] = id
			}
			sets[i][j] = id
		}
	}
	if len(intern) == 0 {
		return
	}
	heads := make(map[[4]uint64]int32, len(rows))
	for band := 0; band < b; band++ {
		clear(heads)
		var seeds [4]uint64
		for j := 0; j < r; j++ {
			seeds[j] = splitMix64(channel<<63 | uint64(band*r+j))
		}
		// One-based row numbers fit int32 under maxRows. Zero ends a chain.
		next := make([]int32, len(rows))
		for i := len(rows) - 1; i >= 0; i-- {
			if len(sets[i]) == 0 {
				continue
			}
			var key [4]uint64
			for j, seed := range seeds[:r] {
				h := uint64(math.MaxUint64)
				for _, id := range sets[i] {
					h = min(h, splitMix64(id^seed))
				}
				key[j] = h
			}
			next[i] = heads[key]
			heads[key] = int32(i + 1)
		}
		x.links = append(x.links, next)
	}
}

func (x *scanIndex) gather(rows []candidate, used []bool, i int, named bool) []int {
	a := rows[i]
	if named {
		return x.names[a.short]
	}
	x.candidates = x.candidates[:0]
	add := func(j int) {
		if j > i && x.seen[j] != i+1 && !used[j] && rows[j].Root != a.Root {
			x.seen[j] = i + 1
			x.candidates = append(x.candidates, j)
		}
	}
	if a.short != "" && a.short != "aux" {
		for _, j := range x.names[a.short] {
			add(j)
		}
	}
	for _, j := range x.signatures[a.sig] {
		add(j)
	}
	for _, next := range x.links {
		for p := next[i]; p != 0; p = next[p-1] {
			add(int(p - 1))
		}
	}
	slices.Sort(x.candidates)
	return x.candidates
}
