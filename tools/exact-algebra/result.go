package main

import (
	"cmp"
	"math/big"
)

type minorWitness struct {
	Rows        []int          `json:"rows"`
	Matrix      [][]string     `json:"matrix"`
	Determinant string         `json:"determinant"`
	Certificate detCertificate `json:"certificate"`
}

type scalarReport struct {
	Coeff            string `json:"coeff"`
	Radicand         string `json:"radicand"`
	Sign             int    `json:"sign"`
	SquaredMagnitude string `json:"squared_magnitude"`
}

func (x radical) evaluate(b *budget) (scalarReport, *big.Rat) {
	sign := x.coeff.Sign() * x.radicand.Sign()
	square := new(big.Rat)
	if sign != 0 {
		// A reduced fraction stays reduced when squared. The final product
		// can cross-cancel, so apply its limit to the reduced rational.
		if 2*x.coeff.Num().BitLen()-1 > b.bits || 2*x.coeff.Denom().BitLen()-1 > b.bits {
			budgetExceeded("max_bits")
		}
		square = b.mul(b.mul(x.coeff, x.coeff), x.radicand)
	}
	return scalarReport{x.coeff.RatString(), x.radicand.RatString(), sign, square.RatString()}, square
}

type result struct {
	Mode         string          `json:"mode"`
	Status       string          `json:"status"`
	SpecSHA256   string          `json:"spec_sha256"`
	Determinant  string          `json:"determinant,omitempty"`
	Certificate  *detCertificate `json:"certificate,omitempty"`
	Rank         *int            `json:"rank,omitempty"`
	NullVector   []string        `json:"null_vector,omitempty"`
	Minor        *minorWitness   `json:"minor,omitempty"`
	Relation     string          `json:"relation,omitempty"`
	Order        string          `json:"order,omitempty"`
	LHS          any             `json:"lhs,omitempty"`
	RHS          any             `json:"rhs,omitempty"`
	DifferenceAt []int           `json:"difference_at,omitempty"`
	Point        *[]int          `json:"point,omitempty"`
	LHSAtPoint   string          `json:"lhs_at_point,omitempty"`
	RHSAtPoint   string          `json:"rhs_at_point,omitempty"`

	kernel []*big.Rat
	minor  matrix
}

func (s *spec) solve(digest string) result {
	b := &s.b
	r := result{Mode: s.mode, SpecSHA256: digest}
	switch s.mode {
	case "det":
		d, cert := determinant(s.a, b)
		r.Determinant, r.Certificate = d.RatString(), &cert
		r.Status = "nonsingular"
		if d.Sign() == 0 {
			r.Status = "singular"
			r.setKernel(eliminate(s.a, nil, b), s.a.cols(), b)
		}
	case "nullvec":
		e := eliminate(s.a, nil, b)
		n := s.a.cols()
		rank := len(e.pivots)
		r.Rank = &rank
		if rank < n {
			r.Status = "singular"
			r.setKernel(e, n, b)
		} else {
			r.Status = "nonsingular"
			rows := e.originalRows[:n]
			r.minor = make(matrix, n)
			for i, row := range rows {
				r.minor[i] = s.a[row]
			}
			d, cert := determinant(r.minor, b)
			if d.Sign() == 0 {
				executionError("computed full-rank minor is singular")
			}
			r.Minor = &minorWitness{rows, r.minor.strings(), d.RatString(), cert}
		}
	case "matrix_identity":
		left, right := s.lhs.evaluate(b), s.rhs.evaluate(b)
		r.Relation, r.LHS, r.RHS = s.relation, left.output(), right.output()
		var order int
		if left.scalar != nil {
			order = left.scalar.Cmp(right.scalar)
		} else {
			r.DifferenceAt = firstDifference(left.matrix, right.matrix)
			if r.DifferenceAt != nil {
				order = 1
			}
		}
		r.Status = relationStatus(s.relation, order)
	case "scalar_compare":
		left, leftSquare := s.left.evaluate(b)
		right, rightSquare := s.right.evaluate(b)
		order := cmp.Compare(left.Sign, right.Sign)
		if order == 0 {
			order = leftSquare.Cmp(rightSquare)
			if left.Sign < 0 {
				order = -order
			}
		}
		r.Relation, r.LHS, r.RHS = s.relation, left, right
		r.Order = map[int]string{-1: "<", 0: "=", 1: ">"}[order]
		r.Status = relationStatus(s.relation, order)
	case "poly_identity":
		p, q := normalize(s.p, b), normalize(s.q, b)
		r.LHS, r.RHS = p.output(), q.output()
		diff := make(polynomial)
		for key, t := range p {
			diff[key] = t
		}
		for _, key := range keys(q) {
			t := q[key]
			diff.add(term{t.powers, new(big.Rat).Neg(t.coeff)}, b)
		}
		r.Status = "equal"
		if len(diff) != 0 {
			r.Status = "unequal"
			point := counterexample(diff, len(s.vars), b)
			r.Point = &point
			r.LHSAtPoint = evaluatePolynomial(p, point, b).RatString()
			r.RHSAtPoint = evaluatePolynomial(q, point, b).RatString()
			if r.LHSAtPoint == r.RHSAtPoint {
				executionError("computed polynomial witness does not separate the sides")
			}
		}
	}
	return r
}

func relationStatus(relation string, order int) string {
	if relation == "=" && order == 0 || relation == "!=" && order != 0 ||
		relation == "<" && order < 0 || relation == "<=" && order <= 0 ||
		relation == ">" && order > 0 || relation == ">=" && order >= 0 {
		return "proved"
	}
	return "refuted"
}

func (r *result) setKernel(e echelon, n int, b *budget) {
	r.kernel = e.kernel(n, b)
	r.NullVector = rationalStrings(r.kernel)
}
