package main

import (
	"maps"
	"math/big"
	"reflect"
)

const (
	maxTaylorNodes   = 256
	maxTaylorVars    = 16
	maxTaylorOrder   = 32
	maxTaylorDepth   = 24
	maxTaylorBoxes   = 4096
	maxTaylorExpCeil = 64
	maxTaylorPowExp  = 64
	maxTaylorRatBits = 4096
)

type TaylorNode struct {
	Op    string  `json:"op"`
	Args  []int   `json:"args,omitempty"`
	Name  *string `json:"name,omitempty"`
	Value *string `json:"value,omitempty"`
	Exp   *int    `json:"exp,omitempty"`
}
type TaylorCertNode struct {
	Axis      *string             `json:"axis,omitempty"`
	Mid       *string             `json:"mid,omitempty"`
	Left      *TaylorCertNode     `json:"left,omitempty"`
	Right     *TaylorCertNode     `json:"right,omitempty"`
	Box       map[string][]string `json:"box,omitzero"`
	Enclosure []string            `json:"enclosure,omitempty"`
}
type box map[string]interval

func (x interval) strings() []string { return []string{x.Lo.RatString(), x.Hi.RatString()} }

func (b box) strings() map[string][]string {
	out := map[string][]string{}
	for k, x := range b {
		out[k] = x.strings()
	}
	return out
}

func (b box) split() (string, string, box, box) {
	axis := ""
	width := integer(0)
	for k, x := range b {
		w := x.width()
		if cmp := w.Cmp(width); cmp > 0 || cmp == 0 && k < axis {
			axis = k
			width = w
		}
	}
	require(axis != "", "degenerate split")
	x := b[axis]
	m := x.mid()
	require(x.Lo.Cmp(m) < 0 && m.Cmp(x.Hi) < 0, "invalid split")
	l, r := maps.Clone(b), maps.Clone(b)
	l[axis] = interval{x.Lo, m}
	r[axis] = interval{m, x.Hi}
	return axis, m.RatString(), l, r
}

type taylorProblem struct {
	dag                         []TaylorNode
	constants                   map[int]*big.Rat
	poly                        []*big.Rat
	order, center, depth, limit int
	relation                    string
}

func prepareTaylor(s Spec) (taylorProblem, box) {
	p := taylorProblem{dag: s.TaylorDAG, constants: map[int]*big.Rat{}, relation: s.Relation, depth: s.MaxDepth}
	if p.depth == 0 && !s.hasField("max_depth") {
		p.depth = maxTaylorDepth
	}
	require(p.depth >= 0 && p.depth <= maxTaylorDepth, "invalid max_depth")
	p.limit = bounded(s.MaxBoxes, maxTaylorBoxes, 1, maxTaylorBoxes)
	p.order = bounded(s.TaylorOrder, 8, 0, maxTaylorOrder)
	p.center = bounded(s.TaylorCenterOrder, p.order, 0, maxTaylorOrder)
	require(len(s.TaylorDomain) > 0 && len(s.TaylorDomain) <= maxTaylorVars, "invalid Taylor domain")
	b := box{}
	for k, v := range s.TaylorDomain {
		require(problemIDRE.MatchString(k) && len(v) == 2, "invalid variable or interval")
		x := interval{rational(v[0]), rational(v[1])}
		require(x.Lo.Cmp(x.Hi) <= 0, "reversed interval")
		b[k] = x
	}
	if s.TaylorPolyCoeffs != nil {
		require(len(b) == 1 && p.dag == nil && len(s.TaylorPolyCoeffs) > 0 && len(s.TaylorPolyCoeffs) <= maxHornerDegree+1, "invalid polynomial input")
		for _, v := range s.TaylorPolyCoeffs {
			p.poly = append(p.poly, rational(v))
		}
		return p, b
	}
	require(len(p.dag) > 0 && len(p.dag) <= maxTaylorNodes, "invalid DAG length")
	for i, node := range p.dag {
		require((node.Name != nil) == (node.Op == "var") && (node.Value != nil) == (node.Op == "const") && (node.Exp != nil) == (node.Op == "pow"), "invalid node fields")
		arity := 0
		switch node.Op {
		case "const":
			p.constants[i] = rational(*node.Value)
		case "var":
			_, ok := b[*node.Name]
			require(ok, "unknown variable")
		case "neg", "exp", "sin", "log":
			arity = 1
		case "pow":
			arity = 1
			bounded(node.Exp, 0, 0, maxTaylorPowExp)
		case "add", "sub", "mul", "div":
			arity = 2
		default:
			panic(rejection("unknown op"))
		}
		require(len(node.Args) == arity, "invalid arity")
		for _, j := range node.Args {
			require(j >= 0 && j < i, "invalid DAG edge")
		}
	}
	return p, b
}

func (p taylorProblem) eval(b box) (interval, cost) {
	var c cost
	if p.poly != nil {
		for _, x := range b {
			return polyRange(x, p.poly, p.order), c
		}
	}
	vals := make([]interval, len(p.dag))
	for i, v := range p.dag {
		var x, y interval
		if len(v.Args) > 0 {
			x = vals[v.Args[0]]
		}
		if len(v.Args) > 1 {
			y = vals[v.Args[1]]
		}
		switch v.Op {
		case "const":
			vals[i] = point(p.constants[i])
		case "var":
			vals[i] = b[*v.Name]
		case "exp":
			vals[i] = interval{expEndpoint(x.Lo, p.order, false), expEndpoint(x.Hi, p.order, true)}
		case "sin":
			vals[i] = sinRange(x, p.order)
		case "log":
			vals[i] = logRange(x, p.order, p.center)
		default:
			vals[i] = c.apply(v.Op, x, y, bounded(v.Exp, 0, 0, maxTaylorPowExp))
		}
	}
	require(c.ops <= 8*len(vals) && c.cmps <= 8*len(vals), "operation budget")
	return vals[len(vals)-1], c
}

func (p taylorProblem) build(b box, d int, count *int) *TaylorCertNode {
	*count++
	require(*count <= p.limit, "MAX_BOXES")
	x, _ := p.eval(b)
	if accepts(x.Lo, p.relation) {
		return &TaylorCertNode{Box: b.strings(), Enclosure: x.strings()}
	}
	require(accepts(x.Hi, p.relation), "NONPOSITIVE_BOX")
	center := box{}
	for k, v := range b {
		center[k] = point(v.mid())
	}
	y, _ := p.eval(center)
	require(accepts(y.Hi, p.relation), "NONPOSITIVE_BOX")
	require(d < p.depth, "MAX_DEPTH")
	axis, mid, l, r := b.split()
	return &TaylorCertNode{Axis: &axis, Mid: &mid, Left: p.build(l, d+1, count), Right: p.build(r, d+1, count)}
}

func (p taylorProblem) replay(node *TaylorCertNode, b box, d int, count *int, res *CertResult) {
	*count++
	require(node != nil && *count <= p.limit && d <= p.depth, "invalid tree size")
	if node.Axis != nil {
		require(node.Mid != nil && node.Box == nil && node.Enclosure == nil, "invalid split fields")
		axis, mid, l, r := b.split()
		require(*node.Axis == axis && *node.Mid == mid, "invalid split axis or midpoint")
		p.replay(node.Left, l, d+1, count, res)
		p.replay(node.Right, r, d+1, count, res)
		return
	}
	require(node.Mid == nil && node.Left == nil && node.Right == nil && reflect.DeepEqual(node.Box, b.strings()), "invalid leaf coverage")
	x, c := p.eval(b)
	require(reflect.DeepEqual(node.Enclosure, x.strings()) && accepts(x.Lo, p.relation), "invalid leaf enclosure or positivity")
	res.TotalLeaves++
	res.MaxDepthReached = max(res.MaxDepthReached, d)
	res.TaylorOps = c.ops
	res.TaylorComparisons = c.cmps
}

func verifyTaylor(s Spec, res *CertResult) {
	p, b := prepareTaylor(s)
	tree := s.TaylorCertificate
	if tree == nil {
		tree = p.build(b, 0, new(int))
	}
	p.replay(tree, b, 0, new(int), res)
	res.TaylorCertificate = tree
	res.OK = true
	res.CoverageOK = true
}
