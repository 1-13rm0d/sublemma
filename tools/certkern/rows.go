package certkern

import (
	"math/big"
	"sort"
)

// Graph is a 10-vertex graph as adjacency bitmasks; f(x)=1 iff x contains an edge.
type Graph [10]int

func (g Graph) F(x int) bool {
	for v := 0; v < 10; v++ {
		if x>>v&1 == 1 && g[v]&x != 0 {
			return true
		}
	}
	return false
}

// Crit returns the critical vertices of x (v ∈ x with f(x - v) = 0).
func (g Graph) Crit(x int) int {
	c := 0
	for v := 0; v < 10; v++ {
		if x>>v&1 == 1 && !g.F(x&^(1<<v)) {
			c |= 1 << v
		}
	}
	return c
}

// Up returns the true upward neighbours y+v of y.
func (g Graph) Up(y int) []int {
	var r []int
	for v := 0; v < 10; v++ {
		if y>>v&1 == 0 && g.F(y|1<<v) {
			r = append(r, y|1<<v)
		}
	}
	return r
}

func (g Graph) Edges() []int {
	var r []int
	for x := 0; x < 1024; x++ {
		if popc(x) == 2 && g.F(x) {
			r = append(r, x)
		}
	}
	return r
}

func popc(x int) int {
	n := 0
	for ; x > 0; x &= x - 1 {
		n++
	}
	return n
}

func sortedUniq(L []int) []int {
	sort.Ints(L)
	var r []int
	for i, x := range L {
		if i == 0 || x != L[i-1] {
			r = append(r, x)
		}
	}
	return r
}

// RowData is the per-graph numeric data of a search certificate.
type RowData struct {
	NN           uint
	AA, TG       N
	HX, HY       N
	RawP         []N
	SegsX, SegsY []Seg
}

// BuildRows reproduces the row sampling recovered from L_meta_136408/136410:
//   - rows 0..63: the 64 "free" inputs (x only, AA=0, TG=f(x));
//   - X region: for every true x with a critical vertex, ascending, one segment
//     whose rows are (x, y) for y ∈ {x - v : v critical}; for an edge minterm
//     {a,b} the ys are instead {∅,{a},{b}} ∪ maximal independent sets;
//   - Y region: for every independent set y, ascending, one segment with rows
//     (x, y) for x ∈ upward true neighbours of y (∪ all edges if y is maximal
//     or empty);
//   - each segment is followed by an all-zero separator row (AA=0).
func BuildRows(g Graph, free []int) RowData {
	type pr struct{ x, y int }
	var rows []pr
	var aa []bool
	for _, x := range free {
		rows = append(rows, pr{x, -1})
		aa = append(aa, false)
	}
	edges := g.Edges()
	var maxInd []int
	for y := 0; y < 1024; y++ {
		if !g.F(y) && len(g.Up(y)) == 10-popc(y) {
			maxInd = append(maxInd, y)
		}
	}
	var sx, sy []Seg
	var start uint
	if len(rows) > 0 {
		start = uint(len(rows) - 1)
	} else {
		rows = append(rows, pr{})
		aa = append(aa, false)
	}
	for x := 0; x < 1024; x++ {
		if !g.F(x) || g.Crit(x) == 0 {
			continue
		}
		var ys []int
		if popc(x) == 2 {
			ys = append(ys, 0)
			for v := 0; v < 10; v++ {
				if x>>v&1 == 1 {
					ys = append(ys, 1<<v)
				}
			}
			ys = append(ys, maxInd...)
		} else {
			c := g.Crit(x)
			for v := 0; v < 10; v++ {
				if c>>v&1 == 1 {
					ys = append(ys, x&^(1<<v))
				}
			}
		}
		for _, y := range sortedUniq(ys) {
			rows = append(rows, pr{x, y})
			aa = append(aa, true)
		}
		rows = append(rows, pr{0, 0})
		aa = append(aa, false)
		end := uint(len(rows) - 1)
		sx = append(sx, Seg{start, end})
		start = end
	}
	isMax := map[int]bool{}
	for _, y := range maxInd {
		isMax[y] = true
	}
	for y := 0; y < 1024; y++ {
		if g.F(y) {
			continue
		}
		xs := g.Up(y)
		if y == 0 || isMax[y] {
			xs = append(xs, edges...)
		}
		for _, x := range sortedUniq(xs) {
			rows = append(rows, pr{x, y})
			aa = append(aa, true)
		}
		rows = append(rows, pr{0, 0})
		aa = append(aa, false)
		end := uint(len(rows) - 1)
		sy = append(sy, Seg{start, end})
		start = end
	}
	NN := uint(len(rows))
	d := RowData{NN: NN, AA: new(big.Int), TG: new(big.Int), SegsX: sx, SegsY: sy}
	raw := make([]*big.Int, 10)
	for i := range raw {
		raw[i] = new(big.Int)
	}
	for j, r := range rows {
		if aa[j] {
			d.AA.SetBit(d.AA, j, 1)
		}
		if r.y != -1 || g.F(r.x) {
			if g.F(r.x) && (aa[j] || r.y == -1) {
				d.TG.SetBit(d.TG, j, 1)
			}
		}
		for i := 0; i < 10; i++ {
			if r.x>>i&1 == 1 {
				raw[i].SetBit(raw[i], j, 1)
			}
			if r.y > 0 && r.y>>i&1 == 1 {
				raw[i].SetBit(raw[i], int(NN)+j, 1)
			}
		}
	}
	d.RawP = raw
	d.HX = BitsOf(sx)
	d.HY = BitsOf(sy)
	return d
}

// FreeRows extracts the x part of rows 0..63 of a certificate.
func (c *Cert) FreeRows() []int {
	var r []int
	for j := 0; j < 64; j++ {
		x := 0
		for i, w := range c.K.RawP {
			x |= int(w.Bit(j)) << i
		}
		r = append(r, x)
	}
	return r
}

// GraphOfCert parses the `def f` line edge list of a certificate.
func ParseGraph(edges [][2]int) Graph {
	var g Graph
	for _, e := range edges {
		g[e[0]] |= 1 << e[1]
		g[e[1]] |= 1 << e[0]
	}
	return g
}

// NewCertFromRows builds an in-memory certificate kernel from generated rows.
func NewCertFromRows(d RowData) *Cert {
	return &Cert{K: NewK(d.NN, d.AA, d.HX, d.HY, d.TG, d.RawP), SegsX: d.SegsX, SegsY: d.SegsY,
		Rows: map[string][]Row{}, Pairs: map[string][]Pair{}, Abbrev: map[string]string{}, Defs: map[string]string{}}
}
