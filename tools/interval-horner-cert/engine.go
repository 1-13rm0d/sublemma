package main

import (
	"errors"
	"fmt"
	"math/big"
)

// SplitAxis identifies which coordinate axis a BoxTree internal node splits.
type SplitAxis uint8

const (
	AxisLeaf SplitAxis = iota
	AxisQ
	AxisR
	AxisH
)

// BoxNode is a certified dyadic box-splitting tree node.
type BoxNode struct {
	Axis   SplitAxis
	KDeg   int      // leaf adaptive Horner degree
	Mid    *big.Int // split coordinate for internal nodes
	Left   *BoxNode
	Right  *BoxNode
	Leaves int
}

// CertResult summarizes a verified interval-horner-cert run.
type CertResult struct {
	TaylorCertificate *TaylorCertNode `json:"taylor_certificate,omitempty"`
	TaylorOps         int             `json:"taylor_ops,omitempty"`
	TaylorComparisons int             `json:"taylor_comparisons,omitempty"`
	PolyaResult
	OK                    bool                         `json:"ok"`
	ID                    string                       `json:"id"`
	Mode                  string                       `json:"mode"`
	Sense                 string                       `json:"sense,omitempty"`
	Strict                bool                         `json:"strict,omitempty"`
	Relation              string                       `json:"relation,omitempty"`
	Target                string                       `json:"target"`
	Scale                 string                       `json:"scale,omitempty"`
	Degree                *int                         `json:"degree,omitempty"`
	DomainLower           string                       `json:"domain_lower,omitempty"`
	DomainUpper           string                       `json:"domain_upper,omitempty"`
	CoverageOK            bool                         `json:"coverage_ok,omitempty"`
	VerifiedCount         int                          `json:"verified_count,omitempty"`
	MinBernsteinCoeff     string                       `json:"min_bernstein_coeff,omitempty"`
	BernsteinSubintervals []BernsteinSubintervalResult `json:"bernstein_subintervals,omitempty"`
	Reason                string                       `json:"reason,omitempty"`
	TotalLeaves           int                          `json:"total_leaves,omitempty"`
	MaxDepthReached       int                          `json:"max_depth_reached,omitempty"`
	NumChunks             int                          `json:"num_chunks,omitempty"`
	MaxChunkLeaves        int                          `json:"max_chunk_leaves,omitempty"`
	NumBands              int                          `json:"num_bands,omitempty"`
	Hierarchical          bool                         `json:"hierarchical,omitempty"`
	MaxLeavesPerChunk     int                          `json:"max_leaves_per_chunk,omitempty"`
	Namespace             string                       `json:"namespace,omitempty"`
	Theorem               string                       `json:"theorem,omitempty"`
	EmittedPath           string                       `json:"emitted_path,omitempty"`
	EmittedBytes          int                          `json:"emitted_bytes,omitempty"`
}

// VerifiedCert bundles the parsed spec, certified BoxTree, and chunking metadata.
type VerifiedCert struct {
	Spec   *ParsedSpec
	Root   *BoxNode
	Result CertResult
}

func cloneBig(z *big.Int) *big.Int {
	return new(big.Int).Set(z)
}

// floorDiv computes Euclidean floor division floor(p / q) for q > 0.
// Matches Lean 4's Int.ediv (p / q) for q > 0.
func floorDiv(p, q *big.Int) *big.Int {
	quo, rem := new(big.Int).QuoRem(p, q, new(big.Int))
	if rem.Sign() < 0 {
		quo.Sub(quo, big.NewInt(1))
	}
	return quo
}

// ceilDiv computes ceiling division ceil(p / q) = -floorDiv(-p, q) for q > 0.
func ceilDiv(p, q *big.Int) *big.Int {
	negP := new(big.Int).Neg(p)
	res := floorDiv(negP, q)
	return res.Neg(res)
}

func minBig(a, b *big.Int) *big.Int {
	if a.Cmp(b) <= 0 {
		return cloneBig(a)
	}
	return cloneBig(b)
}

func maxBig(a, b *big.Int) *big.Int {
	if a.Cmp(b) >= 0 {
		return cloneBig(a)
	}
	return cloneBig(b)
}

func absMaxInterval(iv IntInterval) *big.Int {
	a := new(big.Int).Abs(iv.Lo)
	b := new(big.Int).Abs(iv.Hi)
	return maxBig(a, b)
}

func ivAdd(a, b IntInterval) IntInterval {
	return IntInterval{
		Lo: new(big.Int).Add(a.Lo, b.Lo),
		Hi: new(big.Int).Add(a.Hi, b.Hi),
	}
}

func ivMul(a, b IntInterval, scale *big.Int) IntInterval {
	p1 := new(big.Int).Mul(a.Lo, b.Lo)
	p2 := new(big.Int).Mul(a.Lo, b.Hi)
	p3 := new(big.Int).Mul(a.Hi, b.Lo)
	p4 := new(big.Int).Mul(a.Hi, b.Hi)
	loP := minBig(minBig(p1, p2), minBig(p3, p4))
	hiP := maxBig(maxBig(p1, p2), maxBig(p3, p4))
	return IntInterval{
		Lo: floorDiv(loP, scale),
		Hi: ceilDiv(hiP, scale),
	}
}

func ivPow(a IntInterval, exp int, scale *big.Int) IntInterval {
	res := IntInterval{Lo: cloneBig(scale), Hi: cloneBig(scale)}
	for i := 0; i < exp; i++ {
		res = ivMul(res, a, scale)
	}
	return res
}

// evalHornerInterval evaluates the scaled univariate Horner polynomial
// b_0 + (q/S)*(b_1 + (q/S)*(...)) using exact interval arithmetic with
// adaptive degree kDeg: the prefix [0..kDeg-1] is evaluated by exact interval
// Horner, and any remaining tail [kDeg..d] + seed is enclosed conservatively
// by exact interval magnitude bounds.
func evalHornerInterval(coeffs []*big.Int, seed *big.Int, kDeg int, q IntInterval, scale *big.Int) IntInterval {
	n := len(coeffs)
	if kDeg > n {
		kDeg = n
	}
	// Compute sound enclosure of the tail starting at index kDeg.
	var acc IntInterval
	if kDeg == n {
		acc = IntInterval{Lo: cloneBig(seed), Hi: cloneBig(seed)}
	} else {
		// Exact conservative magnitude bound on the tail:
		// |tail(q)| <= sum_{j=kDeg}^{n-1} |b_j| * M^(j-kDeg) + |seed| * M^(n-kDeg),
		// where M = max(|q.Lo|, |q.Hi|) / S rounded up at each step.
		mAbs := absMaxInterval(q)
		tailRad := new(big.Int).Abs(seed)
		for j := n - 1; j >= kDeg; j-- {
			prod := new(big.Int).Mul(mAbs, tailRad)
			tailRad = new(big.Int).Add(new(big.Int).Abs(coeffs[j]), ceilDiv(prod, scale))
		}
		acc = IntInterval{Lo: new(big.Int).Neg(tailRad), Hi: tailRad}
	}
	// Exact interval Horner steps from kDeg-1 down to 0.
	for j := kDeg - 1; j >= 0; j-- {
		scaled := ivMul(q, acc, scale)
		acc = IntInterval{
			Lo: new(big.Int).Add(coeffs[j], scaled.Lo),
			Hi: new(big.Int).Add(coeffs[j], scaled.Hi),
		}
	}
	return acc
}

// evalTermsInterval evaluates the scaled multivariate polynomial sum over (q, r, h).
func evalTermsInterval(terms []ParsedTerm, q, r, h IntInterval, scale *big.Int) IntInterval {
	acc := IntInterval{Lo: big.NewInt(0), Hi: big.NewInt(0)}
	for _, t := range terms {
		mon := IntInterval{Lo: cloneBig(t.Coeff), Hi: cloneBig(t.Coeff)}
		if t.EQ > 0 {
			mon = ivMul(mon, ivPow(q, t.EQ, scale), scale)
		}
		if t.ER > 0 {
			mon = ivMul(mon, ivPow(r, t.ER, scale), scale)
		}
		if t.EH > 0 {
			mon = ivMul(mon, ivPow(h, t.EH, scale), scale)
		}
		acc = ivAdd(acc, mon)
	}
	return acc
}

func (ps *ParsedSpec) evalBox(kDeg int, q, r, h IntInterval) IntInterval {
	if len(ps.HornerCoeffs) > 0 {
		return evalHornerInterval(ps.HornerCoeffs, ps.Seed, kDeg, q, ps.Scale)
	}
	return evalTermsInterval(ps.Terms, q, r, h, ps.Scale)
}

func (ps *ParsedSpec) checkLeaf(kDeg int, q, r, h IntInterval) bool {
	if kDeg < 1 || kDeg > ps.KDeg {
		return false
	}
	iv := ps.evalBox(kDeg, q, r, h)
	if ps.Sense == "ge" {
		if ps.Strict {
			return iv.Lo.Cmp(ps.Target) > 0
		}
		return iv.Lo.Cmp(ps.Target) >= 0
	}
	if ps.Strict {
		return iv.Hi.Cmp(ps.Target) < 0
	}
	return iv.Hi.Cmp(ps.Target) <= 0
}

func intervalWidth(iv IntInterval) *big.Int {
	return new(big.Int).Sub(iv.Hi, iv.Lo)
}

func midpoint(iv IntInterval) *big.Int {
	sum := new(big.Int).Add(iv.Lo, iv.Hi)
	return floorDiv(sum, big.NewInt(2))
}

func (ps *ParsedSpec) chooseSplitAxis(q, r, h IntInterval) (SplitAxis, *big.Int, bool) {
	wq := intervalWidth(q)
	wr := intervalWidth(r)
	wh := intervalWidth(h)

	bestAxis := AxisLeaf
	bestWidth := big.NewInt(0)
	if wq.Sign() > 0 && wq.Cmp(bestWidth) > 0 {
		bestAxis = AxisQ
		bestWidth = wq
	}
	if wr.Sign() > 0 && wr.Cmp(bestWidth) > 0 {
		bestAxis = AxisR
		bestWidth = wr
	}
	if wh.Sign() > 0 && wh.Cmp(bestWidth) > 0 {
		bestAxis = AxisH
		bestWidth = wh
	}
	if bestAxis == AxisLeaf {
		return AxisLeaf, nil, false
	}
	var iv IntInterval
	switch bestAxis {
	case AxisQ:
		iv = q
	case AxisR:
		iv = r
	case AxisH:
		iv = h
	}
	m := midpoint(iv)
	// Ensure strict progress on both sides; for width == 1, midpoint == lo, so
	// splitting at lo would leave [lo, hi] unchanged on the right.
	if m.Cmp(iv.Lo) <= 0 || m.Cmp(iv.Hi) >= 0 {
		return AxisLeaf, nil, false
	}
	return bestAxis, m, true
}

// Certify runs exact dyadic branch-and-bound with adaptive Horner degree escalation,
// independently re-verifies the resulting BoxTree, and computes chunking/band stats.
func Certify(spec Spec) (*VerifiedCert, error) {
	ps, err := validateSpec(spec)
	if err != nil {
		return nil, err
	}

	leavesUsed := 0
	maxDepthReached := 0
	var build func(q, r, h IntInterval, depth int) (*BoxNode, error)
	build = func(q, r, h IntInterval, depth int) (*BoxNode, error) {
		if depth > maxDepthReached {
			maxDepthReached = depth
		}
		// Adaptive Horner degree escalation from MinKDeg to KDeg.
		for k := ps.MinKDeg; k <= ps.KDeg; k++ {
			if ps.checkLeaf(k, q, r, h) {
				leavesUsed++
				if leavesUsed > ps.MaxLeaves {
					return nil, fmt.Errorf("branch-and-bound exceeded max_leaves (%d)", ps.MaxLeaves)
				}
				return &BoxNode{Axis: AxisLeaf, KDeg: k, Leaves: 1}, nil
			}
		}
		if depth >= ps.MaxDepth {
			return nil, fmt.Errorf("branch-and-bound exceeded max_depth (%d) without certifying box", ps.MaxDepth)
		}
		axis, mid, ok := ps.chooseSplitAxis(q, r, h)
		if !ok {
			return nil, errors.New("box cannot be split further and fails enclosure bound")
		}
		var left, right *BoxNode
		var err error
		switch axis {
		case AxisQ:
			left, err = build(IntInterval{Lo: q.Lo, Hi: mid}, r, h, depth+1)
			if err != nil {
				return nil, err
			}
			right, err = build(IntInterval{Lo: mid, Hi: q.Hi}, r, h, depth+1)
		case AxisR:
			left, err = build(q, IntInterval{Lo: r.Lo, Hi: mid}, h, depth+1)
			if err != nil {
				return nil, err
			}
			right, err = build(q, IntInterval{Lo: mid, Hi: r.Hi}, h, depth+1)
		case AxisH:
			left, err = build(q, r, IntInterval{Lo: h.Lo, Hi: mid}, depth+1)
			if err != nil {
				return nil, err
			}
			right, err = build(q, r, IntInterval{Lo: mid, Hi: h.Hi}, depth+1)
		}
		if err != nil {
			return nil, err
		}
		return &BoxNode{
			Axis:   axis,
			Mid:    mid,
			Left:   left,
			Right:  right,
			Leaves: left.Leaves + right.Leaves,
		}, nil
	}

	root, err := build(ps.Q, ps.R, ps.H, 0)
	if err != nil {
		return nil, err
	}

	// Independent fail-closed replay of the full BoxTree before returning.
	if err := VerifyTree(ps, root, ps.Q, ps.R, ps.H); err != nil {
		return nil, fmt.Errorf("internal replay verification failed: %w", err)
	}

	chunks := partitionChunks(root, ps.Q, ps.R, ps.H, ps.MaxLeavesPerChunk)
	maxChunkLeaves := 0
	for _, ch := range chunks {
		if ch.Node.Leaves > maxChunkLeaves {
			maxChunkLeaves = ch.Node.Leaves
		}
	}
	numBands := 1
	hierarchical := len(chunks) > 1
	if hierarchical {
		numBands = (len(chunks) + ps.MaxChunksPerBand - 1) / ps.MaxChunksPerBand
	}
	mode := "horner"
	if len(ps.Terms) > 0 {
		mode = "terms"
	}
	res := CertResult{
		OK:                true,
		ID:                ps.ID,
		Mode:              mode,
		Sense:             ps.Sense,
		Strict:            ps.Strict,
		Target:            ps.Target.String(),
		Scale:             ps.Scale.String(),
		TotalLeaves:       root.Leaves,
		MaxDepthReached:   maxDepthReached,
		NumChunks:         len(chunks),
		MaxChunkLeaves:    maxChunkLeaves,
		NumBands:          numBands,
		Hierarchical:      hierarchical,
		MaxLeavesPerChunk: ps.MaxLeavesPerChunk,
		Namespace:         ps.Namespace,
		Theorem:           ps.Theorem,
	}
	return &VerifiedCert{Spec: ps, Root: root, Result: res}, nil
}

// VerifyTree independently replays a BoxNode certificate against a ParsedSpec.
func VerifyTree(ps *ParsedSpec, node *BoxNode, q, r, h IntInterval) error {
	if node == nil {
		return errors.New("nil BoxNode")
	}
	switch node.Axis {
	case AxisLeaf:
		if !ps.checkLeaf(node.KDeg, q, r, h) {
			return fmt.Errorf("leaf enclosure check failed on q=[%s,%s] r=[%s,%s] h=[%s,%s] (kDeg=%d)",
				q.Lo, q.Hi, r.Lo, r.Hi, h.Lo, h.Hi, node.KDeg)
		}
		return nil
	case AxisQ:
		if node.Mid == nil || q.Lo.Cmp(node.Mid) > 0 || node.Mid.Cmp(q.Hi) > 0 {
			return errors.New("invalid splitQ midpoint")
		}
		if err := VerifyTree(ps, node.Left, IntInterval{Lo: q.Lo, Hi: node.Mid}, r, h); err != nil {
			return err
		}
		return VerifyTree(ps, node.Right, IntInterval{Lo: node.Mid, Hi: q.Hi}, r, h)
	case AxisR:
		if node.Mid == nil || r.Lo.Cmp(node.Mid) > 0 || node.Mid.Cmp(r.Hi) > 0 {
			return errors.New("invalid splitR midpoint")
		}
		if err := VerifyTree(ps, node.Left, q, IntInterval{Lo: r.Lo, Hi: node.Mid}, h); err != nil {
			return err
		}
		return VerifyTree(ps, node.Right, q, IntInterval{Lo: node.Mid, Hi: r.Hi}, h)
	case AxisH:
		if node.Mid == nil || h.Lo.Cmp(node.Mid) > 0 || node.Mid.Cmp(h.Hi) > 0 {
			return errors.New("invalid splitH midpoint")
		}
		if err := VerifyTree(ps, node.Left, q, r, IntInterval{Lo: h.Lo, Hi: node.Mid}); err != nil {
			return err
		}
		return VerifyTree(ps, node.Right, q, r, IntInterval{Lo: node.Mid, Hi: h.Hi})
	default:
		return errors.New("unknown BoxNode axis")
	}
}
