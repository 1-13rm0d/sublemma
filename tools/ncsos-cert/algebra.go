package main

import (
	"errors"
	"fmt"
	"math/big"
	"sort"

	"github.com/1-13rm0d/sublemma/tools/internal/certkit"
)

// Fail-closed resource and arithmetic caps enforced across parsing,
// verification, and Lean emission.
const (
	DefaultMaxSpecBytes int64 = 4 << 20 // 4 MiB
	MaxAlphabetSize           = 32
	MaxWordLen                = 16
	MaxPolyTerms              = 4096
	MaxRelations              = 256
	MaxGramBlocks             = 32
	MaxGramDim                = 64
	MaxSquares                = 256
	MaxIdealMultipliers       = 512
	MaxRewriteSteps           = 8192
	MaxAttainmentDim          = 16
	MaxInputDigits            = certkit.DefaultMaxDigits
	MaxBitLen                 = 16384
)

// Word is an ordered noncommutative monomial over generator indices 0..N-1.
type Word []int

// Term is a nonzero rational coefficient paired with an ordered word.
type Term struct {
	Coeff *big.Rat
	Word  Word
}

// NCPoly is a canonical noncommutative polynomial over Q: terms are sorted
// strictly by compareWords with no duplicate words and no zero coefficients.
type NCPoly struct {
	Terms []Term
}

func compareWords(a, b Word) int {
	n := len(a)
	if len(b) < n {
		n = len(b)
	}
	for i := 0; i < n; i++ {
		if a[i] < b[i] {
			return -1
		}
		if a[i] > b[i] {
			return 1
		}
	}
	if len(a) < len(b) {
		return -1
	}
	if len(a) > len(b) {
		return 1
	}
	return 0
}

func cloneWord(w Word) Word {
	if len(w) == 0 {
		return nil
	}
	out := make(Word, len(w))
	copy(out, w)
	return out
}

func concatWords(a, b Word) Word {
	if len(a)+len(b) == 0 {
		return nil
	}
	out := make(Word, 0, len(a)+len(b))
	out = append(out, a...)
	out = append(out, b...)
	return out
}

func adjointWord(w Word, adjMap []int) Word {
	if len(w) == 0 {
		return nil
	}
	out := make(Word, len(w))
	for i := range w {
		out[len(w)-1-i] = adjMap[w[i]]
	}
	return out
}

func cloneRat(r *big.Rat) *big.Rat {
	return new(big.Rat).Set(r)
}

func polyZero() NCPoly {
	return NCPoly{}
}

func polyConst(c *big.Rat) NCPoly {
	if c == nil || c.Sign() == 0 {
		return polyZero()
	}
	return NCPoly{Terms: []Term{{Coeff: cloneRat(c), Word: nil}}}
}

func polyWord(c *big.Rat, w Word) NCPoly {
	if c == nil || c.Sign() == 0 {
		return polyZero()
	}
	return NCPoly{Terms: []Term{{Coeff: cloneRat(c), Word: cloneWord(w)}}}
}

func (p NCPoly) IsZero() bool {
	return len(p.Terms) == 0
}

// canonicalizeTerms sorts and merges terms into a canonical NCPoly, enforcing
// term count and bit-length caps.
func canonicalizeTerms(terms []Term, maxTerms, maxBits int) (NCPoly, error) {
	if len(terms) == 0 {
		return polyZero(), nil
	}
	cp := make([]Term, 0, len(terms))
	for _, t := range terms {
		if t.Coeff == nil || t.Coeff.Sign() == 0 {
			continue
		}
		if _, err := certkit.CheckRatBits(t.Coeff, "poly.coeff", maxBits); err != nil {
			return polyZero(), err
		}
		cp = append(cp, Term{Coeff: cloneRat(t.Coeff), Word: cloneWord(t.Word)})
	}
	if len(cp) == 0 {
		return polyZero(), nil
	}
	sort.Slice(cp, func(i, j int) bool {
		return compareWords(cp[i].Word, cp[j].Word) < 0
	})
	merged := make([]Term, 0, len(cp))
	for _, t := range cp {
		if len(merged) > 0 && compareWords(merged[len(merged)-1].Word, t.Word) == 0 {
			merged[len(merged)-1].Coeff.Add(merged[len(merged)-1].Coeff, t.Coeff)
			if _, err := certkit.CheckRatBits(merged[len(merged)-1].Coeff, "poly.sum", maxBits); err != nil {
				return polyZero(), err
			}
			if merged[len(merged)-1].Coeff.Sign() == 0 {
				merged = merged[:len(merged)-1]
			}
		} else {
			if len(merged)+1 > maxTerms {
				return polyZero(), fmt.Errorf("polynomial term count exceeds limit %d", maxTerms)
			}
			merged = append(merged, t)
		}
	}
	return NCPoly{Terms: merged}, nil
}

func polyAdd(a, b NCPoly, maxTerms, maxBits int) (NCPoly, error) {
	if a.IsZero() {
		return b, nil
	}
	if b.IsZero() {
		return a, nil
	}
	out := make([]Term, 0, len(a.Terms)+len(b.Terms))
	i, j := 0, 0
	for i < len(a.Terms) && j < len(b.Terms) {
		cmp := compareWords(a.Terms[i].Word, b.Terms[j].Word)
		switch {
		case cmp < 0:
			out = append(out, Term{Coeff: cloneRat(a.Terms[i].Coeff), Word: cloneWord(a.Terms[i].Word)})
			i++
		case cmp > 0:
			out = append(out, Term{Coeff: cloneRat(b.Terms[j].Coeff), Word: cloneWord(b.Terms[j].Word)})
			j++
		default:
			sum := new(big.Rat).Add(a.Terms[i].Coeff, b.Terms[j].Coeff)
			if _, err := certkit.CheckRatBits(sum, "polyAdd", maxBits); err != nil {
				return polyZero(), err
			}
			if sum.Sign() != 0 {
				out = append(out, Term{Coeff: sum, Word: cloneWord(a.Terms[i].Word)})
			}
			i++
			j++
		}
		if len(out) > maxTerms {
			return polyZero(), fmt.Errorf("polynomial term count exceeds limit %d", maxTerms)
		}
	}
	for ; i < len(a.Terms); i++ {
		out = append(out, Term{Coeff: cloneRat(a.Terms[i].Coeff), Word: cloneWord(a.Terms[i].Word)})
		if len(out) > maxTerms {
			return polyZero(), fmt.Errorf("polynomial term count exceeds limit %d", maxTerms)
		}
	}
	for ; j < len(b.Terms); j++ {
		out = append(out, Term{Coeff: cloneRat(b.Terms[j].Coeff), Word: cloneWord(b.Terms[j].Word)})
		if len(out) > maxTerms {
			return polyZero(), fmt.Errorf("polynomial term count exceeds limit %d", maxTerms)
		}
	}
	return NCPoly{Terms: out}, nil
}

func polyNeg(a NCPoly) NCPoly {
	if a.IsZero() {
		return polyZero()
	}
	out := make([]Term, len(a.Terms))
	for i, t := range a.Terms {
		out[i] = Term{Coeff: new(big.Rat).Neg(t.Coeff), Word: cloneWord(t.Word)}
	}
	return NCPoly{Terms: out}
}

func polySub(a, b NCPoly, maxTerms, maxBits int) (NCPoly, error) {
	return polyAdd(a, polyNeg(b), maxTerms, maxBits)
}

func polyScale(c *big.Rat, a NCPoly, maxBits int) (NCPoly, error) {
	if c == nil || c.Sign() == 0 || a.IsZero() {
		return polyZero(), nil
	}
	out := make([]Term, len(a.Terms))
	for i, t := range a.Terms {
		prod := new(big.Rat).Mul(c, t.Coeff)
		if _, err := certkit.CheckRatBits(prod, "polyScale", maxBits); err != nil {
			return polyZero(), err
		}
		out[i] = Term{Coeff: prod, Word: cloneWord(t.Word)}
	}
	return NCPoly{Terms: out}, nil
}

func polyMul(a, b NCPoly, maxWordLen, maxTerms, maxBits int) (NCPoly, error) {
	if a.IsZero() || b.IsZero() {
		return polyZero(), nil
	}
	acc := make([]Term, 0, len(a.Terms)*len(b.Terms))
	for _, ta := range a.Terms {
		for _, tb := range b.Terms {
			if len(ta.Word)+len(tb.Word) > maxWordLen {
				return polyZero(), fmt.Errorf("product word length %d exceeds limit %d", len(ta.Word)+len(tb.Word), maxWordLen)
			}
			prod := new(big.Rat).Mul(ta.Coeff, tb.Coeff)
			if _, err := certkit.CheckRatBits(prod, "polyMul", maxBits); err != nil {
				return polyZero(), err
			}
			acc = append(acc, Term{Coeff: prod, Word: concatWords(ta.Word, tb.Word)})
			if len(acc) > maxTerms*4 {
				var err error
				var partial NCPoly
				partial, err = canonicalizeTerms(acc, maxTerms, maxBits)
				if err != nil {
					return polyZero(), err
				}
				acc = partial.Terms
			}
		}
	}
	return canonicalizeTerms(acc, maxTerms, maxBits)
}

func polyAdjoint(a NCPoly, adjMap []int, maxTerms, maxBits int) (NCPoly, error) {
	if a.IsZero() {
		return polyZero(), nil
	}
	raw := make([]Term, len(a.Terms))
	for i, t := range a.Terms {
		raw[i] = Term{Coeff: cloneRat(t.Coeff), Word: adjointWord(t.Word, adjMap)}
	}
	return canonicalizeTerms(raw, maxTerms, maxBits)
}

func polyEqual(a, b NCPoly) bool {
	if len(a.Terms) != len(b.Terms) {
		return false
	}
	for i := range a.Terms {
		if compareWords(a.Terms[i].Word, b.Terms[i].Word) != 0 {
			return false
		}
		if a.Terms[i].Coeff.Cmp(b.Terms[i].Coeff) != 0 {
			return false
		}
	}
	return true
}

// IdealStep records a single atomic two-sided ideal witness term:
// (Left.Coeff * Left.Word) * rel[RelIdx] * Right.
type IdealStep struct {
	RelIdx int
	Left   Term
	Right  Word
}

// reduceWithWitness reduces p modulo ONLY the declared rewrite relations
// (involution, projector, zero_product, commute, anticommute), recording the
// exact two-sided ideal step for every rewrite so that in the free *-algebra:
//
//	p == rem + sum_i (steps[i].Left * rel[steps[i].RelIdx] * steps[i].Right).
func reduceWithWitness(p NCPoly, rels []Relation, maxWordLen, maxTerms, maxSteps, maxBits int) (NCPoly, []IdealStep, error) {
	type rewriteIndex struct {
		involution  map[int]int
		projector   map[int]int
		zeroProd    map[[2]int]int
		commute     map[[2]int]int // key: [hi, lo] with hi > lo -> relIdx (rel is lo*hi - hi*lo)
		anticommute map[[2]int]int // key: [hi, lo] with hi > lo -> relIdx (rel is lo*hi + hi*lo)
	}
	idx := rewriteIndex{
		involution:  make(map[int]int),
		projector:   make(map[int]int),
		zeroProd:    make(map[[2]int]int),
		commute:     make(map[[2]int]int),
		anticommute: make(map[[2]int]int),
	}
	for i, r := range rels {
		switch r.Kind {
		case relInvolution:
			if _, ok := idx.involution[r.A]; !ok {
				idx.involution[r.A] = i
			}
		case relProjector:
			if _, ok := idx.projector[r.A]; !ok {
				idx.projector[r.A] = i
			}
		case relZeroProduct:
			key := [2]int{r.A, r.B}
			if _, ok := idx.zeroProd[key]; !ok {
				idx.zeroProd[key] = i
			}
		case relCommute:
			lo, hi := r.A, r.B
			if lo > hi {
				lo, hi = hi, lo
			}
			key := [2]int{hi, lo}
			if _, ok := idx.commute[key]; !ok {
				idx.commute[key] = i
			}
		case relAnticommute:
			lo, hi := r.A, r.B
			if lo > hi {
				lo, hi = hi, lo
			}
			key := [2]int{hi, lo}
			if _, ok := idx.anticommute[key]; !ok {
				idx.anticommute[key] = i
			}
		}
	}

	var steps []IdealStep
	var irreducible []Term

	queue := make([]Term, len(p.Terms))
	for i, t := range p.Terms {
		queue[i] = Term{Coeff: cloneRat(t.Coeff), Word: cloneWord(t.Word)}
	}

	for len(queue) > 0 {
		cur := queue[len(queue)-1]
		queue = queue[:len(queue)-1]
		if cur.Coeff.Sign() == 0 {
			continue
		}

		rewrote := false
		w := cur.Word
		for pos := 0; pos+1 < len(w); pos++ {
			g1, g2 := w[pos], w[pos+1]
			u := cloneWord(w[:pos])
			v := cloneWord(w[pos+2:])

			if g1 == g2 {
				if rIdx, ok := idx.involution[g1]; ok {
					// c * u * g * g * v = c * u * v + (c * u) * (g*g - 1) * v
					steps = append(steps, IdealStep{RelIdx: rIdx, Left: Term{Coeff: cloneRat(cur.Coeff), Word: u}, Right: v})
					queue = append(queue, Term{Coeff: cur.Coeff, Word: concatWords(u, v)})
					rewrote = true
					break
				}
				if rIdx, ok := idx.projector[g1]; ok {
					// c * u * g * g * v = c * u * g * v + (c * u) * (g*g - g) * v
					steps = append(steps, IdealStep{RelIdx: rIdx, Left: Term{Coeff: cloneRat(cur.Coeff), Word: u}, Right: v})
					nw := make(Word, 0, len(u)+1+len(v))
					nw = append(nw, u...)
					nw = append(nw, g1)
					nw = append(nw, v...)
					queue = append(queue, Term{Coeff: cur.Coeff, Word: nw})
					rewrote = true
					break
				}
			}
			if rIdx, ok := idx.zeroProd[[2]int{g1, g2}]; ok {
				// c * u * g1 * g2 * v = (c * u) * (g1*g2) * v
				steps = append(steps, IdealStep{RelIdx: rIdx, Left: Term{Coeff: cloneRat(cur.Coeff), Word: u}, Right: v})
				rewrote = true
				break
			}
			if g1 > g2 {
				if rIdx, ok := idx.commute[[2]int{g1, g2}]; ok {
					// rel is (A*B - B*A). If rel.A == g2 && rel.B == g1, rel = g2*g1 - g1*g2,
					// so c * u * g1 * g2 * v = c * u * g2 * g1 * v + (-c * u) * (g2*g1 - g1*g2) * v.
					// If rel.A == g1 && rel.B == g2, rel = g1*g2 - g2*g1,
					// so c * u * g1 * g2 * v = c * u * g2 * g1 * v + (c * u) * (g1*g2 - g2*g1) * v.
					stepCoeff := cloneRat(cur.Coeff)
					if rels[rIdx].A == g2 && rels[rIdx].B == g1 {
						stepCoeff.Neg(stepCoeff)
					}
					steps = append(steps, IdealStep{RelIdx: rIdx, Left: Term{Coeff: stepCoeff, Word: u}, Right: v})
					nw := make(Word, 0, len(w))
					nw = append(nw, u...)
					nw = append(nw, g2, g1)
					nw = append(nw, v...)
					queue = append(queue, Term{Coeff: cur.Coeff, Word: nw})
					rewrote = true
					break
				}
				if rIdx, ok := idx.anticommute[[2]int{g1, g2}]; ok {
					// rel is (g2*g1 + g1*g2) (same either way).
					// c * u * g1 * g2 * v = (-c) * u * g2 * g1 * v + (c * u) * (g2*g1 + g1*g2) * v.
					steps = append(steps, IdealStep{RelIdx: rIdx, Left: Term{Coeff: cloneRat(cur.Coeff), Word: u}, Right: v})
					nw := make(Word, 0, len(w))
					nw = append(nw, u...)
					nw = append(nw, g2, g1)
					nw = append(nw, v...)
					queue = append(queue, Term{Coeff: new(big.Rat).Neg(cur.Coeff), Word: nw})
					rewrote = true
					break
				}
			}
		}

		if rewrote {
			if len(steps) > maxSteps {
				return polyZero(), nil, fmt.Errorf("rewrite step count exceeds limit %d", maxSteps)
			}
			continue
		}
		irreducible = append(irreducible, cur)
	}

	rem, err := canonicalizeTerms(irreducible, maxTerms, maxBits)
	if err != nil {
		return polyZero(), nil, err
	}
	return rem, steps, nil
}

// QuadRat represents an element c0 + c1*sqrt(d1) + c2*sqrt(d2) + c3*sqrt(d1*d2)
// in Q[a, b] / (a^2 - d1, b^2 - d2). When d1 == 0, c1 and c3 must be zero;
// when d2 == 0, c2 and c3 must be zero.
type QuadRat struct {
	C [4]*big.Rat
}

func quadRatZero() QuadRat {
	return QuadRat{C: [4]*big.Rat{big.NewRat(0, 1), big.NewRat(0, 1), big.NewRat(0, 1), big.NewRat(0, 1)}}
}

func quadRatFromRat(r *big.Rat) QuadRat {
	return QuadRat{C: [4]*big.Rat{cloneRat(r), big.NewRat(0, 1), big.NewRat(0, 1), big.NewRat(0, 1)}}
}

func quadRatEqual(x, y QuadRat) bool {
	for i := 0; i < 4; i++ {
		if x.C[i].Cmp(y.C[i]) != 0 {
			return false
		}
	}
	return true
}

func quadRatAdd(x, y QuadRat, maxBits int) (QuadRat, error) {
	var out QuadRat
	for i := 0; i < 4; i++ {
		out.C[i] = new(big.Rat).Add(x.C[i], y.C[i])
		if _, err := certkit.CheckRatBits(out.C[i], "quadRatAdd", maxBits); err != nil {
			return quadRatZero(), err
		}
	}
	return out, nil
}

func quadRatScale(s *big.Rat, x QuadRat, maxBits int) (QuadRat, error) {
	var out QuadRat
	for i := 0; i < 4; i++ {
		out.C[i] = new(big.Rat).Mul(s, x.C[i])
		if _, err := certkit.CheckRatBits(out.C[i], "quadRatScale", maxBits); err != nil {
			return quadRatZero(), err
		}
	}
	return out, nil
}

func quadRatMul(x, y QuadRat, d1, d2 *big.Rat, maxBits int) (QuadRat, error) {
	// Basis: e0 = 1, e1 = a (a^2 = d1), e2 = b (b^2 = d2), e3 = a*b.
	d12 := new(big.Rat).Mul(d1, d2)
	mul := func(a, b *big.Rat) *big.Rat { return new(big.Rat).Mul(a, b) }

	c0 := new(big.Rat).Add(mul(x.C[0], y.C[0]), mul(d1, mul(x.C[1], y.C[1])))
	c0.Add(c0, mul(d2, mul(x.C[2], y.C[2])))
	c0.Add(c0, mul(d12, mul(x.C[3], y.C[3])))

	c1 := new(big.Rat).Add(mul(x.C[0], y.C[1]), mul(x.C[1], y.C[0]))
	c1.Add(c1, mul(d2, mul(x.C[2], y.C[3])))
	c1.Add(c1, mul(d2, mul(x.C[3], y.C[2])))

	c2 := new(big.Rat).Add(mul(x.C[0], y.C[2]), mul(x.C[2], y.C[0]))
	c2.Add(c2, mul(d1, mul(x.C[1], y.C[3])))
	c2.Add(c2, mul(d1, mul(x.C[3], y.C[1])))

	c3 := new(big.Rat).Add(mul(x.C[0], y.C[3]), mul(x.C[3], y.C[0]))
	c3.Add(c3, mul(x.C[1], y.C[2]))
	c3.Add(c3, mul(x.C[2], y.C[1]))

	out := QuadRat{C: [4]*big.Rat{c0, c1, c2, c3}}
	for i := 0; i < 4; i++ {
		if _, err := certkit.CheckRatBits(out.C[i], "quadRatMul", maxBits); err != nil {
			return quadRatZero(), err
		}
	}
	return out, nil
}

// QuadMat is a dim x dim matrix over QuadRat.
type QuadMat [][]QuadRat

func quadMatZero(dim int) QuadMat {
	m := make(QuadMat, dim)
	for i := 0; i < dim; i++ {
		m[i] = make([]QuadRat, dim)
		for j := 0; j < dim; j++ {
			m[i][j] = quadRatZero()
		}
	}
	return m
}

func quadMatEye(dim int) QuadMat {
	m := quadMatZero(dim)
	one := quadRatFromRat(big.NewRat(1, 1))
	for i := 0; i < dim; i++ {
		m[i][i] = one
	}
	return m
}

func quadMatEqual(a, b QuadMat) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if len(a[i]) != len(b[i]) {
			return false
		}
		for j := range a[i] {
			if !quadRatEqual(a[i][j], b[i][j]) {
				return false
			}
		}
	}
	return true
}

func quadMatTranspose(a QuadMat) QuadMat {
	n := len(a)
	out := quadMatZero(n)
	for i := 0; i < n; i++ {
		for j := 0; j < n; j++ {
			out[i][j] = a[j][i]
		}
	}
	return out
}

func quadMatAdd(a, b QuadMat, maxBits int) (QuadMat, error) {
	n := len(a)
	out := quadMatZero(n)
	for i := 0; i < n; i++ {
		for j := 0; j < n; j++ {
			v, err := quadRatAdd(a[i][j], b[i][j], maxBits)
			if err != nil {
				return nil, err
			}
			out[i][j] = v
		}
	}
	return out, nil
}

func quadMatScale(s *big.Rat, a QuadMat, maxBits int) (QuadMat, error) {
	n := len(a)
	out := quadMatZero(n)
	for i := 0; i < n; i++ {
		for j := 0; j < n; j++ {
			v, err := quadRatScale(s, a[i][j], maxBits)
			if err != nil {
				return nil, err
			}
			out[i][j] = v
		}
	}
	return out, nil
}

func quadMatMul(a, b QuadMat, d1, d2 *big.Rat, maxBits int) (QuadMat, error) {
	n := len(a)
	out := quadMatZero(n)
	for i := 0; i < n; i++ {
		for j := 0; j < n; j++ {
			acc := quadRatZero()
			for k := 0; k < n; k++ {
				p, err := quadRatMul(a[i][k], b[k][j], d1, d2, maxBits)
				if err != nil {
					return nil, err
				}
				acc, err = quadRatAdd(acc, p, maxBits)
				if err != nil {
					return nil, err
				}
			}
			out[i][j] = acc
		}
	}
	return out, nil
}

func quadMatTrace(a QuadMat, maxBits int) (QuadRat, error) {
	acc := quadRatZero()
	for i := range a {
		var err error
		acc, err = quadRatAdd(acc, a[i][i], maxBits)
		if err != nil {
			return quadRatZero(), err
		}
	}
	return acc, nil
}

func evalPolyQuadMat(p NCPoly, ops []QuadMat, dim int, d1, d2 *big.Rat, maxBits int) (QuadMat, error) {
	acc := quadMatZero(dim)
	for _, t := range p.Terms {
		prod := quadMatEye(dim)
		for _, g := range t.Word {
			if g < 0 || g >= len(ops) {
				return nil, errors.New("generator index out of bounds in matrix evaluation")
			}
			var err error
			prod, err = quadMatMul(prod, ops[g], d1, d2, maxBits)
			if err != nil {
				return nil, err
			}
		}
		scaled, err := quadMatScale(t.Coeff, prod, maxBits)
		if err != nil {
			return nil, err
		}
		acc, err = quadMatAdd(acc, scaled, maxBits)
		if err != nil {
			return nil, err
		}
	}
	return acc, nil
}

func bigLCM(a, b *big.Int, maxBits int) (*big.Int, error) {
	if a.Sign() == 0 || b.Sign() == 0 {
		return big.NewInt(1), nil
	}
	g := new(big.Int).GCD(nil, nil, a, b)
	q := new(big.Int).Quo(a, g)
	res := new(big.Int).Mul(q, b)
	res.Abs(res)
	if res.BitLen() > maxBits {
		return nil, fmt.Errorf("common denominator bit length %d exceeds limit %d", res.BitLen(), maxBits)
	}
	return res, nil
}

func scaledInt(r *big.Rat, denom *big.Int, maxBits int) (*big.Int, error) {
	q := new(big.Int).Quo(denom, r.Denom())
	out := new(big.Int).Mul(r.Num(), q)
	if out.BitLen() > maxBits {
		return nil, fmt.Errorf("scaled integer bit length %d exceeds limit %d", out.BitLen(), maxBits)
	}
	return out, nil
}
