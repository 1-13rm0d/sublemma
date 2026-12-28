package main

import (
	"fmt"
	"math/big"
	"sort"
	"strings"

	"github.com/1-13rm0d/sublemma/tools/internal/certkit"
)

const (
	maxVars      = 64
	maxTerms     = 8192
	maxDegree    = 32
	maxSquares   = 2048
	maxGroupSize = 256
	maxSpecBytes = 4 << 20
	maxRatDigits = 1024
	maxRatBits   = 4096
)

// sosReservedNames lists Mathlib and SOSCert-specific names that must not be
// shadowed by user-supplied variable or theorem identifiers (on top of the
// canonical Lean 4.36 denylist in internal/certkit).
var sosReservedNames = []string{
	"Real", "Set", "type", "SOSCert",
	"sq_nonneg", "nonneg_of_mul_nonneg_right", "lt_of_le_of_ne",
	"Ne", "sub_eq_zero", "mul_zero", "add_zero",
}

func validateSOSIdent(s, field string) error {
	if len(s) == 0 || len(s) > 64 {
		return fmt.Errorf("invalid %s %q: length must be 1..64", field, s)
	}
	c0 := s[0]
	if !((c0 >= 'A' && c0 <= 'Z') || (c0 >= 'a' && c0 <= 'z')) {
		return fmt.Errorf("invalid %s %q: must start with ASCII letter", field, s)
	}
	return certkit.ValidateTheoremName(s, field, sosReservedNames)
}

// ParseRat parses an exact rational in canonical decimal integer ("-3") or fraction ("3/5") form,
// enforcing digit and bit-length caps and rejecting "-0", "+5", and leading zeros ("007").
func ParseRat(s string) (*big.Rat, error) {
	return certkit.ParseCanonicalRatString(s, "rational", maxRatDigits, maxRatBits)
}

func formatRat(r *big.Rat) string {
	if r == nil {
		return "0"
	}
	if r.IsInt() {
		return r.Num().String()
	}
	return r.RatString()
}

// MonomialKey encodes a dense exponent vector into a deterministic comparable string key.
func monomialKey(exps []int) string {
	var b strings.Builder
	for i, e := range exps {
		if i > 0 {
			b.WriteByte(',')
		}
		fmt.Fprintf(&b, "%d", e)
	}
	return b.String()
}

// Poly represents an exact sparse multivariate polynomial over Q[x_0, ..., x_{n-1}].
type Poly struct {
	nVars int
	terms map[string]*polyTerm
}

type polyTerm struct {
	exps  []int
	coeff *big.Rat
}

func newPoly(nVars int) *Poly {
	return &Poly{
		nVars: nVars,
		terms: make(map[string]*polyTerm),
	}
}

func constPoly(nVars int, c *big.Rat) *Poly {
	p := newPoly(nVars)
	if c != nil && c.Sign() != 0 {
		exps := make([]int, nVars)
		p.addTerm(exps, c)
	}
	return p
}

func (p *Poly) clone() *Poly {
	out := newPoly(p.nVars)
	for k, t := range p.terms {
		e := make([]int, len(t.exps))
		copy(e, t.exps)
		out.terms[k] = &polyTerm{exps: e, coeff: new(big.Rat).Set(t.coeff)}
	}
	return out
}

func (p *Poly) addTerm(exps []int, coeff *big.Rat) error {
	if coeff == nil || coeff.Sign() == 0 {
		return nil
	}
	deg := 0
	for _, e := range exps {
		if e < 0 {
			return fmt.Errorf("negative exponent %d", e)
		}
		if e > maxDegree || deg > maxDegree-e {
			return fmt.Errorf("polynomial degree exceeds cap %d", maxDegree)
		}
		deg += e
	}
	k := monomialKey(exps)
	if existing, ok := p.terms[k]; ok {
		existing.coeff.Add(existing.coeff, coeff)
		if existing.coeff.Sign() == 0 {
			delete(p.terms, k)
		}
		return nil
	}
	if len(p.terms) >= maxTerms {
		return fmt.Errorf("polynomial term count exceeds cap %d", maxTerms)
	}
	eCopy := make([]int, len(exps))
	copy(eCopy, exps)
	p.terms[k] = &polyTerm{exps: eCopy, coeff: new(big.Rat).Set(coeff)}
	return nil
}

func (p *Poly) Add(other *Poly) (*Poly, error) {
	out := p.clone()
	for _, t := range other.terms {
		if err := out.addTerm(t.exps, t.coeff); err != nil {
			return nil, err
		}
	}
	return out, nil
}

func (p *Poly) Sub(other *Poly) (*Poly, error) {
	out := p.clone()
	for _, t := range other.terms {
		neg := new(big.Rat).Neg(t.coeff)
		if err := out.addTerm(t.exps, neg); err != nil {
			return nil, err
		}
	}
	return out, nil
}

func (p *Poly) Scale(c *big.Rat) *Poly {
	out := newPoly(p.nVars)
	if c == nil || c.Sign() == 0 {
		return out
	}
	for k, t := range p.terms {
		e := make([]int, len(t.exps))
		copy(e, t.exps)
		out.terms[k] = &polyTerm{exps: e, coeff: new(big.Rat).Mul(t.coeff, c)}
	}
	return out
}

func (p *Poly) Mul(other *Poly) (*Poly, error) {
	out := newPoly(p.nVars)
	exps := make([]int, p.nVars)
	prod := new(big.Rat)
	for _, ta := range p.terms {
		for _, tb := range other.terms {
			for i := 0; i < p.nVars; i++ {
				exps[i] = ta.exps[i] + tb.exps[i]
			}
			prod.Mul(ta.coeff, tb.coeff)
			if err := out.addTerm(exps, prod); err != nil {
				return nil, err
			}
		}
	}
	return out, nil
}

// MulBoolean multiplies two polynomials and immediately reduces modulo <x_i^2 - x_i>.
func (p *Poly) MulBoolean(other *Poly) (*Poly, error) {
	out := newPoly(p.nVars)
	exps := make([]int, p.nVars)
	prod := new(big.Rat)
	for _, ta := range p.terms {
		for _, tb := range other.terms {
			for i := 0; i < p.nVars; i++ {
				if ta.exps[i]+tb.exps[i] > 0 {
					exps[i] = 1
				} else {
					exps[i] = 0
				}
			}
			prod.Mul(ta.coeff, tb.coeff)
			if err := out.addTerm(exps, prod); err != nil {
				return nil, err
			}
		}
	}
	return out, nil
}

// ReduceBoolean reduces every exponent e_i >= 2 to 1 (modulo x_i^2 - x_i = 0).
func (p *Poly) ReduceBoolean() (*Poly, error) {
	out := newPoly(p.nVars)
	exps := make([]int, p.nVars)
	for _, t := range p.terms {
		for i, e := range t.exps {
			if e > 0 {
				exps[i] = 1
			} else {
				exps[i] = 0
			}
		}
		if err := out.addTerm(exps, t.coeff); err != nil {
			return nil, err
		}
	}
	return out, nil
}

// Permute applies variable permutation perm (newIndex = perm[oldIndex]) to p.
func (p *Poly) Permute(perm []int) (*Poly, error) {
	out := newPoly(p.nVars)
	exps := make([]int, p.nVars)
	for _, t := range p.terms {
		for i := range exps {
			exps[i] = 0
		}
		for i, e := range t.exps {
			exps[perm[i]] = e
		}
		if err := out.addTerm(exps, t.coeff); err != nil {
			return nil, err
		}
	}
	return out, nil
}

// Eval evaluates p at the given rational point (indexed by variable index).
func (p *Poly) Eval(vals []*big.Rat) *big.Rat {
	acc := new(big.Rat)
	for _, t := range p.terms {
		termVal := new(big.Rat).Set(t.coeff)
		for i, e := range t.exps {
			if e == 0 {
				continue
			}
			v := vals[i]
			if v.Sign() == 0 {
				termVal.SetInt64(0)
				break
			}
			pow := ratPow(v, e)
			termVal.Mul(termVal, pow)
		}
		acc.Add(acc, termVal)
	}
	return acc
}

func ratPow(base *big.Rat, exp int) *big.Rat {
	res := big.NewRat(1, 1)
	b := new(big.Rat).Set(base)
	for e := exp; e > 0; e >>= 1 {
		if e&1 == 1 {
			res.Mul(res, b)
		}
		if e > 1 {
			b.Mul(b, b)
		}
	}
	return res
}

func (p *Poly) IsZero() bool {
	return len(p.terms) == 0
}

func (p *Poly) IsConstant() (*big.Rat, bool) {
	if len(p.terms) == 0 {
		return new(big.Rat), true
	}
	if len(p.terms) > 1 {
		return nil, false
	}
	zeroKey := monomialKey(make([]int, p.nVars))
	t, ok := p.terms[zeroKey]
	if !ok {
		return nil, false
	}
	return new(big.Rat).Set(t.coeff), true
}

func (p *Poly) AllIntegerCoeffs() bool {
	for _, t := range p.terms {
		if !t.coeff.IsInt() {
			return false
		}
	}
	return true
}

// sortedTerms returns terms in deterministic graded reverse-lex / lex order.
func (p *Poly) sortedTerms() []*polyTerm {
	out := make([]*polyTerm, 0, len(p.terms))
	for _, t := range p.terms {
		out = append(out, t)
	}
	sort.Slice(out, func(i, j int) bool {
		di, dj := 0, 0
		for _, e := range out[i].exps {
			di += e
		}
		for _, e := range out[j].exps {
			dj += e
		}
		if di != dj {
			return di > dj
		}
		for k := 0; k < len(out[i].exps); k++ {
			if out[i].exps[k] != out[j].exps[k] {
				return out[i].exps[k] > out[j].exps[k]
			}
		}
		return false
	})
	return out
}

func (p *Poly) Equal(other *Poly) bool {
	if p.nVars != other.nVars || len(p.terms) != len(other.terms) {
		return false
	}
	for k, ta := range p.terms {
		tb, ok := other.terms[k]
		if !ok || ta.coeff.Cmp(tb.coeff) != 0 {
			return false
		}
	}
	return true
}

// FirstDiff returns a human-readable description of the first differing monomial between p and other.
func (p *Poly) FirstDiff(other *Poly, vars []string) string {
	diff, err := p.Sub(other)
	if err != nil {
		return err.Error()
	}
	if diff.IsZero() {
		return ""
	}
	t := diff.sortedTerms()[0]
	k := monomialKey(t.exps)
	var lc, rc string
	if lt, ok := p.terms[k]; ok {
		lc = formatRat(lt.coeff)
	} else {
		lc = "0"
	}
	if rt, ok := other.terms[k]; ok {
		rc = formatRat(rt.coeff)
	} else {
		rc = "0"
	}
	return fmt.Sprintf("monomial %s: lhs=%s rhs=%s", formatMonomial(t.exps, vars), lc, rc)
}

func formatMonomial(exps []int, vars []string) string {
	var parts []string
	for i, e := range exps {
		if e == 0 {
			continue
		}
		if e == 1 {
			parts = append(parts, vars[i])
		} else {
			parts = append(parts, fmt.Sprintf("%s^%d", vars[i], e))
		}
	}
	if len(parts) == 0 {
		return "1"
	}
	return strings.Join(parts, "*")
}

// LeanExpr renders p as an exact Lean 4 expression over ℝ using the given variable names.
func (p *Poly) LeanExpr(vars []string) string {
	terms := p.sortedTerms()
	if len(terms) == 0 {
		return "(0 : ℝ)"
	}
	var b strings.Builder
	for i, t := range terms {
		neg := t.coeff.Sign() < 0
		absCoeff := new(big.Rat).Abs(t.coeff)
		if i == 0 {
			if neg {
				b.WriteString("-")
			}
		} else {
			if neg {
				b.WriteString(" - ")
			} else {
				b.WriteString(" + ")
			}
		}
		mon := leanMonomial(t.exps, vars)
		if mon == "" {
			b.WriteString(leanRat(absCoeff))
		} else if absCoeff.Cmp(big.NewRat(1, 1)) == 0 {
			b.WriteString(mon)
		} else {
			b.WriteString(leanRat(absCoeff))
			b.WriteString(" * ")
			b.WriteString(mon)
		}
	}
	return b.String()
}

func leanMonomial(exps []int, vars []string) string {
	var parts []string
	for i, e := range exps {
		if e == 0 {
			continue
		}
		if e == 1 {
			parts = append(parts, vars[i])
		} else {
			parts = append(parts, fmt.Sprintf("%s ^ %d", vars[i], e))
		}
	}
	return strings.Join(parts, " * ")
}

// ReduceBooleanWithCofactors returns (reduced, cofactors) such that
// p(x) - reduced(x) = sum_k cofactors[k](x) * (x_k^2 - x_k) exactly in Q[x].
func (p *Poly) ReduceBooleanWithCofactors() (*Poly, []*Poly, error) {
	red := newPoly(p.nVars)
	cofactors := make([]*Poly, p.nVars)
	for k := 0; k < p.nVars; k++ {
		cofactors[k] = newPoly(p.nVars)
	}
	for _, t := range p.terms {
		curExps := make([]int, p.nVars)
		copy(curExps, t.exps)
		for k := 0; k < p.nVars; k++ {
			ek := curExps[k]
			if ek < 2 {
				continue
			}
			// x_k^ek - x_k = (x_k^2 - x_k) * sum_{j=0}^{ek-2} x_k^j
			for j := 0; j <= ek-2; j++ {
				qExps := make([]int, p.nVars)
				copy(qExps, curExps)
				qExps[k] = j
				if err := cofactors[k].addTerm(qExps, t.coeff); err != nil {
					return nil, nil, err
				}
			}
			curExps[k] = 1
		}
		if err := red.addTerm(curExps, t.coeff); err != nil {
			return nil, nil, err
		}
	}
	return red, cofactors, nil
}

func leanRat(r *big.Rat) string {
	if r.IsInt() {
		return fmt.Sprintf("(%s : ℝ)", r.Num().String())
	}
	return fmt.Sprintf("((%s : ℝ) / (%s : ℝ))", r.Num().String(), r.Denom().String())
}

// ceilRat returns ceil(r) as a *big.Int.
func ceilRat(r *big.Rat) *big.Int {
	if r.IsInt() {
		return new(big.Int).Set(r.Num())
	}
	q, rem := new(big.Int).QuoRem(r.Num(), r.Denom(), new(big.Int))
	if rem.Sign() > 0 {
		q.Add(q, big.NewInt(1))
	}
	return q
}
