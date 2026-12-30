package main

import (
	"errors"
	"math/big"
	"slices"
)

// Active classes and selected nodes occupy disjoint slots in live.
// Every slot comes from a validated bag of at most eight vertices.
type bagState struct {
	live, sat uint8
	reach     uint64
}

func bit(i int) uint8          { return 1 << i }
func reachBit(i, j int) uint64 { return 1 << (8*i + j) }

func (s *bagState) close(checkCycles bool) bool {
	for k := 0; k < maxBagSize; k++ {
		row := (s.reach >> (8 * k)) & 255
		if row == 0 {
			continue
		}
		for i := 0; i < maxBagSize; i++ {
			if s.reach&reachBit(i, k) != 0 {
				s.reach |= row << (8 * i)
			}
		}
	}
	return !checkCycles || s.reach&0x8040201008040201 == 0
}

type choice struct {
	cost    *big.Rat
	witness [maxNodes / 64]uint64
}

func (c *choice) charge(i int, g *incidence) {
	c.cost = new(big.Rat).Add(c.cost, g.costs[i])
	c.witness[i/64] |= 1 << (i % 64)
}

func (c choice) better(old choice) bool {
	if old.cost == nil {
		return true
	}
	if cmp := c.cost.Cmp(old.cost); cmp != 0 {
		return cmp < 0
	}
	return slices.Compare(c.witness[:], old.witness[:]) < 0
}

type bagTable map[bagState]choice

func (t bagTable) put(s bagState, c choice) {
	if c.better(t[s]) {
		t[s] = c
	}
}

// Add exactly the incidences newly visible at this introduction.
// Nonnegative costs allow pruning redundant providers of the same class.
func (p extractionProblem) introduce(g *incidence, b niceBag, s bagState, on, checkCycles bool) (bagState, bool) {
	v := b.Vertex
	_, node := g.nodes[v]
	if on {
		s.live |= bit(g.slot[v])
	} else if node {
		return s, true
	}
	for _, w := range b.Bag {
		id, c := v, w
		if !node {
			id, c = w, v
		}
		n, ok := g.nodes[id]
		if !ok {
			continue
		}
		i, j := g.slot[id], g.slot[c]
		if s.live&bit(i) == 0 {
			continue
		}
		owner, child := p.Nodes[n].Class == c, g.children[id][c]
		if !owner && !child {
			continue
		}
		if s.live&bit(j) == 0 {
			return s, false
		}
		if owner {
			if s.sat&bit(j) != 0 {
				return s, false
			}
			s.sat |= bit(j)
			s.reach |= reachBit(j, i)
		}
		if child {
			s.reach |= reachBit(i, j)
		}
	}
	ok := s.close(checkCycles)
	return s, ok
}

const (
	maxStates = 100000 // cumulative across all bags
	maxPairs  = 2000000
)

func (p extractionProblem) extract(checkCycles bool) (extractionCert, error) {
	g, err := p.validate()
	if err != nil {
		return extractionCert{}, err
	}
	tables := map[string]bagTable{}
	states, pairs := 0, 0
	for idx := len(g.order) - 1; idx >= 0; idx-- {
		b := g.order[idx]
		t := bagTable{}
		tables[b.ID] = t
		if b.Kind == "leaf" {
			t[bagState{}] = choice{cost: new(big.Rat)}
		} else {
			left := tables[b.Children[0]]
			switch b.Kind {
			case "intro":
				for s, c := range left {
					for _, on := range []bool{false, true} {
						if next, ok := p.introduce(g, b, s, on, checkCycles); ok {
							t.put(next, c)
						}
					}
				}
			case "forget":
				i := g.slot[b.Vertex]
				n, node := g.nodes[b.Vertex]
				for s, c := range left {
					if s.live&bit(i) != 0 {
						if node {
							c.charge(n, g)
						} else if s.sat&bit(i) == 0 {
							continue
						}
					}
					s.live &^= bit(i)
					s.sat &^= bit(i)
					// Closure already records paths through the forgotten vertex.
					s.reach &^= (uint64(255) << (8 * i)) | (uint64(0x0101010101010101) << i)
					t.put(s, c)
				}
			case "join":
				right := tables[b.Children[1]]
				for a, x := range left {
					var common uint8
					for _, id := range b.Bag {
						if n, ok := g.nodes[id]; ok && a.live&bit(g.slot[id]) != 0 {
							owner := p.Nodes[n].Class
							if slices.Contains(b.Bag, owner) {
								common |= bit(g.slot[owner])
							}
						}
					}
					for d, y := range right {
						pairs++
						if pairs > maxPairs {
							return extractionCert{}, errors.New("join pair limit exceeded")
						}
						if a.live != d.live || a.sat&d.sat != common {
							continue
						}
						s := bagState{a.live, a.sat | d.sat, a.reach | d.reach}
						if !s.close(checkCycles) {
							continue
						}
						z := choice{cost: new(big.Rat).Add(x.cost, y.cost)}
						for i := range z.witness {
							z.witness[i] = x.witness[i] | y.witness[i]
						}
						t.put(s, z)
						if states+len(t) > maxStates {
							return extractionCert{}, errors.New("DP state limit exceeded")
						}
					}
				}
			}
		}
		states += len(t)
		if states > maxStates {
			return extractionCert{}, errors.New("DP state limit exceeded")
		}
		for _, id := range b.Children {
			delete(tables, id)
		}
	}
	var best choice
	root := g.order[0]
	for s, c := range tables[root.ID] {
		if s.live&bit(g.slot[p.Root]) == 0 {
			continue
		}
		active := s.live
		for _, v := range root.Bag {
			if n, ok := g.nodes[v]; ok && active&bit(g.slot[v]) != 0 {
				active &^= bit(g.slot[v])
				c.charge(n, g)
			}
		}
		if active == s.sat && c.better(best) {
			best = c
		}
	}
	if best.cost == nil {
		return extractionCert{}, errors.New("no feasible extraction")
	}
	cert := extractionCert{extractionProblem: p, Total: best.cost.RatString()}
	for i, u := range p.Nodes {
		if best.witness[i/64]&(1<<(i%64)) != 0 {
			cert.Selected = append(cert.Selected, u.ID)
		}
	}
	slices.Sort(cert.Selected)
	return cert, nil
}
