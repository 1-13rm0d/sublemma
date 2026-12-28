package main

import (
	"container/heap"
	"math/bits"
	"sort"
)

type premise struct {
	cost     uint64
	features []int
}

// Input positions are unique retrieval ranks (already tied by docID).
// Both query lists and each posting list contain distinct keys.
func (idx *Index) coveragePool(hits []SearchHit, terms, constants []string) ([]premise, []uint64) {
	pool := make([]premise, len(hits))
	for i, h := range hits {
		size := uint64(len(h.DeclName)) + 3 + uint64(len(h.TypeSignature)) // "name : signature"
		pool[i].cost = (size + 3) / 4
	}
	var weights []uint64
	add := func(df int, docAt func(int) uint32) {
		if df == 0 {
			return
		}
		// Integer IDF in bits. At most 32 per feature for uint32 doc IDs.
		feature := len(weights)
		weights = append(weights, uint64(bits.Len(uint(len(idx.Docs)/df))))
		for i, h := range hits {
			j := sort.Search(df, func(j int) bool { return docAt(j) >= h.docID })
			if j < df && docAt(j) == h.docID {
				pool[i].features = append(pool[i].features, feature)
			}
		}
	}
	for _, term := range terms {
		p := idx.Postings[term]
		add(len(p), func(j int) uint32 { return p[j].DocID })
	}
	for _, c := range constants {
		p := idx.ConstPostings[c]
		add(len(p), func(j int) uint32 { return p[j] })
	}
	return pool, weights
}

func (idx *Index) packHits(hits []SearchHit, terms, constants []string, budget int) []SearchHit {
	pool, weights := idx.coveragePool(hits, terms, constants)
	result := celf(pool, weights, uint64(budget))
	selected := result.selection()
	out := make([]SearchHit, len(selected))
	for i, id := range selected {
		out[i] = hits[id]
		out[i].Rank = i + 1
	}
	return out
}

type densityEntry struct {
	id, round  int
	gain, cost uint64
}

type densityHeap []densityEntry

func (h densityHeap) Len() int { return len(h) }
func (h densityHeap) Less(i, j int) bool {
	a, b := h[i], h[j]
	ah, al := bits.Mul64(a.gain, b.cost)
	bh, bl := bits.Mul64(b.gain, a.cost)
	if ah != bh {
		return ah > bh
	}
	if al != bl {
		return al > bl
	}
	return a.id < b.id
}
func (h densityHeap) Swap(i, j int) { h[i], h[j] = h[j], h[i] }
func (h *densityHeap) Push(x any)   { *h = append(*h, x.(densityEntry)) }
func (h *densityHeap) Pop() any {
	last := len(*h) - 1
	x := (*h)[last]
	*h = (*h)[:last]
	return x
}

type celfResult struct {
	greedy      []int
	gain        uint64
	best        int
	bestGain    uint64
	evaluations int
}

func (r celfResult) selection() []int {
	if r.bestGain > r.gain {
		return []int{r.best}
	}
	return r.greedy
}

func celf(pool []premise, weights []uint64, remaining uint64) celfResult {
	var result celfResult
	covered := make([]bool, len(weights))
	marginal := func(p premise) uint64 {
		result.evaluations++
		var gain uint64
		for _, f := range p.features {
			if !covered[f] {
				gain += weights[f]
			}
		}
		return gain
	}
	h := make(densityHeap, 0, len(pool))
	for i, p := range pool {
		if p.cost > remaining {
			continue
		}
		gain := marginal(p)
		if gain > result.bestGain {
			result.best, result.bestGain = i, gain
		}
		h = append(h, densityEntry{id: i, cost: p.cost, gain: gain})
	}
	heap.Init(&h)
	for len(h) > 0 && h[0].gain > 0 && remaining > 0 {
		top := &h[0]
		if top.cost > remaining {
			heap.Pop(&h)
			continue
		}
		// Marginals only decrease. A fresh root beats every stale upper
		// bound, including equal densities ordered by retrieval rank.
		p := pool[top.id]
		if top.round != len(result.greedy) {
			top.gain = marginal(p)
			top.round = len(result.greedy)
			heap.Fix(&h, 0)
			continue
		}
		result.greedy = append(result.greedy, top.id)
		result.gain += top.gain
		remaining -= p.cost
		for _, f := range p.features {
			covered[f] = true
		}
		heap.Pop(&h)
	}
	return result
}
