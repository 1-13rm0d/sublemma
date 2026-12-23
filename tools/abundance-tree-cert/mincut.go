package main

import (
	"math"
	"math/big"
	"slices"
)

// rawCap counts powers of q (at least 3) fitting in sigma, before J/O discounts.
func rawCap(sigma, q *big.Int) uint64 {
	z := new(big.Int).Set(sigma)
	var b uint64
	for z.Cmp(q) >= 0 {
		z.Quo(z, q)
		b++
	}
	return b
}

type multiplicities struct {
	demand []uint64
	caps   [][]uint64
}

func competingCaps(spec Spec, box []SlotBound) (multiplicities, bool) {
	n := len(box)
	if spec.Mode != "odd_perfect" || n < minPrimeSlots || n > maxPrimeSlots {
		return multiplicities{}, false
	}
	m := multiplicities{make([]uint64, n), make([][]uint64, n)}
	for j, b := range box {
		if b.MinPrime < 3 || b.MaxPrime < b.MinPrime || b.MaxPrime > maxPrimeBound || b.MinExp == 0 || b.MaxExp < b.MinExp || b.MaxExp > maxExpBound {
			return multiplicities{}, false
		}
		m.demand[j] = b.MinExp
	}
	for i, src := range box {
		sigma, _ := spec.sigmaPrimePower(src.MaxPrime, src.MaxExp)
		if sigma == nil {
			return multiplicities{}, false
		}
		m.caps[i] = make([]uint64, n)
		for j, dst := range box {
			if i != j && !canExcludeEdgeWithSigma(src, dst, sigma) {
				m.caps[i][j] = rawCap(sigma, new(big.Int).SetUint64(dst.MinPrime))
			}
		}
	}
	return m, true
}

func (m multiplicities) deficient(js []uint64) bool {
	var need, have uint64
	for k, j := range js {
		if j >= uint64(len(m.demand)) || (k > 0 && j <= js[k-1]) || m.demand[j] > math.MaxUint64-need {
			return false
		}
		need += m.demand[j]
	}
	for _, row := range m.caps {
		var best uint64
		for _, j := range js {
			best = max(best, row[j])
		}
		if best > math.MaxUint64-have {
			return false
		}
		have += best
	}
	return have < need
}

func checkLeafM(spec Spec, box []SlotBound, js []uint64) bool {
	m, ok := competingCaps(spec, box)
	return ok && m.deficient(js)
}

type residualArc struct {
	to, reverse int
	capacity    uint64
}
type residualGraph [][]residualArc

func (g residualGraph) add(u, v int, c uint64) {
	g[u] = append(g[u], residualArc{v, len(g[v]), c})
	g[v] = append(g[v], residualArc{u, len(g[u]) - 1, 0})
}

// Edmonds-Karp. The final unsuccessful BFS marks the source side of a minimum cut.
func (g residualGraph) reachableAfterFlow(source, sink int) []bool {
	seen := make([]bool, len(g))
	parent := make([]int, len(g)) // index of reverse arc at the child
	queue := make([]int, 0, len(g))
	for {
		clear(seen)
		seen[source] = true
		queue = append(queue[:0], source)
		for head := 0; head < len(queue) && !seen[sink]; head++ {
			for _, e := range g[queue[head]] {
				if e.capacity > 0 && !seen[e.to] {
					seen[e.to] = true
					parent[e.to] = e.reverse
					queue = append(queue, e.to)
				}
			}
		}
		if !seen[sink] {
			return seen
		}
		delta := uint64(math.MaxUint64)
		for v := sink; v != source; {
			back := g[v][parent[v]]
			delta = min(delta, g[back.to][back.reverse].capacity)
			v = back.to
		}
		for v := sink; v != source; {
			back := &g[v][parent[v]]
			g[back.to][back.reverse].capacity -= delta
			// Each residual pair sums to its original capacity, so this cannot overflow.
			back.capacity += delta
			v = back.to
		}
	}
}

// For sink-side recipients S, the forced level arcs in each row telescope
// to max(row[S]). The remaining cut cost is demand outside S.
func (m multiplicities) minCut() []uint64 {
	n := len(m.demand)
	if n == 0 || n > maxPrimeSlots || len(m.caps) != n {
		return nil
	}
	source, sink := n, n+1
	g := make(residualGraph, n+2)
	high := uint64(1)
	for j, d := range m.demand {
		if d == 0 || d > math.MaxUint64-high {
			return nil
		}
		high += d
		g.add(j, sink, d)
	}
	for _, row := range m.caps {
		if len(row) != n {
			return nil
		}
		levels := slices.Clone(row)
		slices.Sort(levels)
		var prev uint64
		for _, t := range levels {
			if t == prev {
				continue
			}
			v := len(g)
			g = append(g, nil)
			g.add(source, v, t-prev)
			prev = t
			for j, x := range row {
				if x >= t {
					g.add(v, j, high)
				}
			}
		}
	}
	seen := g.reachableAfterFlow(source, sink)
	var js []uint64
	for j := range m.demand {
		if !seen[j] {
			js = append(js, uint64(j))
		}
	}
	if !m.deficient(js) {
		return nil
	}
	return js
}
