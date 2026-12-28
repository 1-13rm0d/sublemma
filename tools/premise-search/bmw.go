package main

import (
	"cmp"
	"math"
	"math/bits"
	"slices"
	"sort"
)

// Cover rounding in both cursor-order bounds and key-order scoring.
func upperSum(s float64, n uint64) float64 {
	if s == 0 {
		return 0
	}
	if n > 1<<40 || s < 0x1p-1022 || math.IsNaN(s) {
		return math.Inf(1)
	}
	return math.Nextafter(s*(1+float64(n)*0x1p-51), math.Inf(1))
}

type cursor struct {
	nextBlock     int
	at            efCursor
	keyOrder, bi  int
	block         uint32
	weight, bound float64 // term scale and max BM25, or constant IDF and min mass
	terms         []BlockMaxPostingList
	tf            []uint16
	constants     []ConstBlockMaxList
	ids           *EF
}

func (c *cursor) blockAt(i int) uint32 {
	if c.terms != nil {
		return c.terms[i].Block
	}
	return c.constants[i].Block
}

func (c *cursor) seek(target uint32) {
	n := len(c.terms) + len(c.constants)
	c.bi++
	if c.bi < n && c.blockAt(c.bi) < target {
		c.bi += sort.Search(n-c.bi, func(i int) bool { return c.blockAt(c.bi+i) >= target })
	}
	c.block = math.MaxUint32
	if c.bi < n {
		c.block = c.blockAt(c.bi)
	}
}

type bounds struct {
	raw, inter, minMass float64
	terms, constants    uint64
}

func (b *bounds) add(c *cursor, local bool) {
	v := c.bound
	if c.terms != nil {
		if local {
			v = c.terms[c.bi].MaxBM25
		}
		b.raw += v
		b.terms++
	} else {
		if local {
			v = c.constants[c.bi].MinMass
		}
		if b.constants == 0 || v < b.minMass {
			b.minMass = v
		}
		b.inter += c.weight
		b.constants++
	}
}

// A rounded tie may win on any secondary key. An uncertain denominator
// or non-finite bound must keep the block in play.
func (r *ranking) loses(b bounds, mask byte, first bool) bool {
	raw := upperSum(b.raw, b.terms)
	if first {
		return raw <= r.maxBM25
	}
	if len(r.heap) < r.TopK {
		return false
	}
	var norm, jac float64
	if r.maxBM25 > 0 {
		norm = raw / r.maxBM25
	}
	if b.constants > 0 {
		inter := upperSum(b.inter, b.constants)
		den := r.mass + b.minMass - inter
		if !(den > 0) {
			return false
		}
		jac = inter / den
	}
	boost := 1.0
	if mask&1 != 0 && (mask&2 == 0 || r.SublemmaBoost > 1) {
		boost = r.SublemmaBoost
	}
	upper := (r.BM25Weight*norm + r.JaccardWeight*jac) * boost
	return isFiniteNonNeg(upper) && math.Round(upper*1e6)/1e6 < r.heap[0].score
}

func (r *ranking) bmw(terms, constants []string) {
	idx := r.idx
	lists := make([]cursor, 0, len(terms)+len(constants))
	for _, k := range terms {
		if blocks := idx.TermBlocks[k]; len(blocks) > 0 {
			lists = append(lists, cursor{keyOrder: len(lists), terms: blocks, tf: idx.TermLists[k].TF, ids: idx.TermLists[k].IDs, weight: idx.TermIDF[k] * (bm25K1 + 1), bound: idx.TermMaxBM25[k]})
		}
	}
	nTerms := len(lists)
	for _, k := range constants {
		if blocks := idx.ConstBlocks[k]; len(blocks) > 0 {
			lists = append(lists, cursor{keyOrder: len(lists), constants: blocks, ids: idx.ConstLists[k], weight: idx.ConstIDF[k], bound: idx.ConstMinMass[k]})
		}
	}
	active := make([]*cursor, len(lists))
	r.walk(lists[:nTerms], active[:nTerms], true)
	r.walk(lists, active, false)
}

// Sort equal blocks by original key order so every document accumulates
// exactly the same sequence of floating-point additions as the linear scan.
func compareCursor(a, b *cursor) int {
	if a.block != b.block {
		return cmp.Compare(a.block, b.block)
	}
	return cmp.Compare(a.keyOrder, b.keyOrder)
}

func (r *ranking) walk(lists []cursor, active []*cursor, first bool) {
	idx := r.idx
	for i := range lists {
		c := &lists[i]
		c.nextBlock, c.at = 0, efCursor{}
		c.bi, c.block = 0, c.blockAt(0)
		active[i] = c
	}
	var raw, inter [defaultBlockWidth]float64
	var touched [1]uint32
	scores, overlap, words := raw[:], inter[:], touched[:]
	if idx.BlockWidth > defaultBlockWidth {
		width := min(int(idx.BlockWidth), len(idx.Docs))
		scores, overlap, words = make([]float64, width), make([]float64, width), make([]uint32, 1+(width-1)/32)
	}
	for len(active) > 0 {
		slices.SortFunc(active, compareCursor)
		for len(active) > 0 && active[len(active)-1].block == math.MaxUint32 {
			active = active[:len(active)-1]
		}
		// Before the pivot only lists in the losing prefix can contribute.
		var global bounds
		pivot := uint32(math.MaxUint32)
		for i, c := range active {
			global.add(c, false)
			if i+1 < len(active) && active[i+1].block == c.block {
				continue
			}
			if !r.loses(global, 3, first) {
				pivot = c.block
				break
			}
		}
		if pivot == math.MaxUint32 {
			return
		}
		if active[0].block < pivot {
			for _, c := range active {
				if c.block >= pivot {
					break
				}
				c.seek(pivot)
			}
			continue
		}
		var local bounds
		n := 0
		for _, c := range active {
			if c.block != pivot {
				break
			}
			local.add(c, true)
			n++
		}
		if !r.loses(local, idx.OriginMask[pivot], first) {
			r.scoreBlock(active[:n], pivot*idx.BlockWidth, first, scores, overlap, words)
		}
		for _, c := range active[:n] {
			c.seek(pivot + 1)
		}
	}
}

func (r *ranking) scoreBlock(aligned []*cursor, base uint32, first bool, raw, inter []float64, touched []uint32) {
	idx := r.idx
	inv := bm25B / idx.AvgDocLen
	for _, c := range aligned {
		if c.bi != c.nextBlock {
			c.at = c.ids.seekGEQ(base)
		}
		c.nextBlock = c.bi + 1
		if c.terms != nil {
			c.at = c.ids.scanTo(c.at, int(c.terms[c.bi].End), func(j int, id uint32) {
				i := id - base
				raw[i] += idx.contribution(Posting{id, c.tf[j]}, c.weight, inv)
				touched[i/32] |= 1 << (i % 32)
			})
		} else {
			c.at = c.ids.scanTo(c.at, int(c.constants[c.bi].End), func(_ int, id uint32) {
				i := id - base
				inter[i] += c.weight
				touched[i/32] |= 1 << (i % 32)
			})
		}
	}
	for word, mask := range touched {
		touched[word] = 0
		for ; mask != 0; mask &= mask - 1 {
			i := word*32 + bits.TrailingZeros32(mask)
			id := base + uint32(i)
			if r.eligible(id) {
				if first {
					r.maxBM25 = max(r.maxBM25, raw[i])
				} else {
					r.offer(id, raw[i], inter[i])
				}
			}
			raw[i], inter[i] = 0, 0
		}
	}
}
