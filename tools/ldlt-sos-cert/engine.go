package main

import (
	"fmt"
	"math/big"
)

type Result struct {
	OK           bool     `json:"ok"`
	Mode         string   `json:"mode"`
	Rank         int      `json:"rank"`
	Reason       string   `json:"reason,omitempty"`
	Detail       string   `json:"detail,omitempty"`
	Witness      []string `json:"witness"`
	WitnessValue string   `json:"witness_value,omitempty"`
	Namespace    string   `json:"namespace"`
	Theorem      string   `json:"theorem"`
	EmittedPath  string   `json:"emitted_path,omitempty"`
	EmittedBytes int      `json:"emitted_bytes,omitempty"`
}
type Factor struct {
	D *big.Rat
	V []*big.Rat
}
type VerifiedCert struct {
	Result            Result
	Q                 [][]*big.Rat
	A, B, Alpha, Beta []*big.Rat
	F, R, UTilde      upoly
	Factors           []Factor
}

func zeros(n int) []*big.Rat {
	v := make([]*big.Rat, n)
	for i := range v {
		v[i] = rat(0)
	}
	return v
}

func mul(a, b *big.Rat) *big.Rat { return new(big.Rat).Mul(a, b) }

func dot(x, y []*big.Rat) *big.Rat {
	s := rat(0)
	for i, a := range x {
		if a.Sign() != 0 {
			s.Add(s, mul(a, y[i]))
		}
	}
	return s
}

func form(q [][]*big.Rat, x []*big.Rat) *big.Rat {
	s := rat(0)
	for i, row := range q {
		s.Add(s, mul(x[i], dot(row, x)))
	}
	return s
}

// Rows retain the original coordinate order. A pivot row is normalized
// to one at its pivot and zero at every earlier pivot.
func pivotedLDLT(q [][]*big.Rat) ([]Factor, []*big.Rat) {
	n := len(q)
	a := make([][]*big.Rat, n)
	for i, row := range q {
		a[i] = append([]*big.Rat(nil), row...)
	}
	var fs []Factor
	var pivots []int
	negative := func(w []*big.Rat) ([]Factor, []*big.Rat) {
		for j := len(fs) - 1; j >= 0; j-- {
			w[pivots[j]].Neg(dot(fs[j].V, w))
		}
		if form(q, w).Sign() >= 0 {
			panic("LDLT direction check failed")
		}
		return nil, w
	}
	for {
		p := -1
		for i, row := range a {
			if row[i].Sign() < 0 {
				w := zeros(n)
				w[i] = rat(1)
				return negative(w)
			}
			if row[i].Sign() > 0 {
				p = i
			}
		}
		if p < 0 {
			for i, row := range a {
				for j, x := range row[:i] {
					if x.Sign() != 0 {
						w := zeros(n)
						w[i] = rat(1)
						w[j] = rat(-int64(x.Sign()))
						return negative(w)
					}
				}
			}
			break
		}
		d := a[p][p]
		v := zeros(n)
		for i, x := range a[p] {
			v[i].Quo(x, d)
		}
		fs = append(fs, Factor{d, v})
		pivots = append(pivots, p)
		for i, x := range v {
			if x.Sign() == 0 {
				continue
			}
			dx := mul(d, x)
			for j, y := range v[:i+1] {
				if y.Sign() == 0 {
					continue
				}
				t := new(big.Rat).Sub(a[i][j], mul(dx, y))
				a[i][j], a[j][i] = t, t
			}
		}
	}
	for _, f := range fs {
		if f.D.Sign() <= 0 {
			panic("nonpositive weight")
		}
	}
	for i, row := range q {
		reconstructed := zeros(n)
		for _, f := range fs {
			if f.V[i].Sign() == 0 {
				continue
			}
			dx := mul(f.D, f.V[i])
			for j, y := range f.V {
				if y.Sign() != 0 {
					reconstructed[j].Add(reconstructed[j], mul(dx, y))
				}
			}
		}
		for j, x := range row {
			if x.Cmp(reconstructed[j]) != 0 {
				panic("LDLT reconstruction failed")
			}
		}
	}
	return fs, nil
}

// Reduce [Q | rhs | I]. An inconsistent row supplies a left kernel
// vector, also a right kernel vector because Q is symmetric.
func solveSymmetricLinear(q [][]*big.Rat, rhs []*big.Rat) (bool, []*big.Rat, []*big.Rat) {
	n := len(q)
	rows := make([][]*big.Rat, n)
	for i, row := range q {
		r := zeros(2*n + 1)
		for j, x := range row {
			r[j].Set(x)
		}
		r[n].Set(rhs[i])
		r[n+1+i].SetInt64(1)
		rows[i] = r
	}
	var cols []int
	for j := range n {
		p := len(cols)
		i := p
		for i < n && rows[i][j].Sign() == 0 {
			i++
		}
		if i == n {
			continue
		}
		rows[p], rows[i] = rows[i], rows[p]
		pivot := rows[p]
		d := new(big.Rat).Set(pivot[j])
		for _, x := range pivot[j:] {
			x.Quo(x, d)
		}
		for k, row := range rows {
			if k == p || row[j].Sign() == 0 {
				continue
			}
			c := new(big.Rat).Set(row[j])
			for l := j; l < len(row); l++ {
				if pivot[l].Sign() != 0 {
					row[l].Sub(row[l], mul(c, pivot[l]))
				}
			}
		}
		cols = append(cols, j)
	}
	for _, row := range rows[len(cols):] {
		if row[n].Sign() == 0 {
			continue
		}
		kernel := row[n+1:]
		if dot(rhs, kernel).Sign() == 0 {
			panic("invalid obstruction")
		}
		for _, r := range q {
			if dot(r, kernel).Sign() != 0 {
				panic("invalid kernel")
			}
		}
		return false, nil, kernel
	}
	x := zeros(n)
	for i, j := range cols {
		x[j] = rows[i][n]
	}
	for i, r := range q {
		if dot(r, x).Cmp(rhs[i]) != 0 {
			panic("invalid solution")
		}
	}
	return true, x, nil
}

// Re-evaluate sparse terms directly, independently of coefficient extraction.
func (s Spec) original(w []*big.Rat) *big.Rat {
	number := func(str string) *big.Rat { x, _ := parseRat(str); return x }
	value := rat(0)
	if s.Mode == "quadratic" {
		if s.C != "" {
			value.Set(number(s.C))
		}
		for i, row := range s.Q {
			for j, x := range row {
				value.Add(value, mul(number(x), mul(w[i], w[j])))
			}
			if len(s.B) > 0 {
				value.Add(value, mul(rat(2), mul(number(s.B[i]), w[i])))
			}
		}
		return value
	}
	for i := len(s.UCoeffs) - 1; i >= 0; i-- {
		value.Mul(value, w[s.K]).Add(value, number(s.UCoeffs[i]))
	}
	for _, term := range s.QTerms {
		x := number(term.Coeff)
		for i, e := range term.Exponents {
			for range e {
				x.Mul(x, w[i])
			}
		}
		value.Add(value, x)
	}
	return value
}

func Certify(s Spec) (*VerifiedCert, error) {
	v, err := s.prepare()
	if err != nil {
		return nil, err
	}
	refute := func(reason, detail string, t *big.Rat, z []*big.Rat, expected *big.Rat) (*VerifiedCert, error) {
		w := z
		if s.Mode == "schur_split" {
			w = append([]*big.Rat{}, z[:s.K]...)
			w = append(w, t)
			w = append(w, z[s.K:]...)
		}
		value := s.original(w)
		if value.Sign() >= 0 || value.Cmp(expected) != 0 {
			return nil, fmt.Errorf("witness verification failed")
		}
		v.Result.Reason = reason
		v.Result.Detail = detail
		v.Result.Witness = make([]string, len(w))
		for i, x := range w {
			v.Result.Witness[i] = x.RatString()
		}
		v.Result.WitnessValue = value.RatString()
		return v, nil
	}
	// Restrict to z = scale * direction. For a kernel obstruction this
	// is linear. At least one of t=0,1 avoids cancellation of A and B.
	along := func(reason string, direction []*big.Rat) (*VerifiedCert, error) {
		t := rat(0)
		linear := dot(v.B, direction)
		if linear.Sign() == 0 {
			t = rat(1)
			linear = dot(v.A, direction)
		}
		line := upoly{upolyEval(v.F, t), mul(rat(2), linear), form(v.Q, direction)}
		scale := findNegativeRational(line)
		if scale == nil {
			return nil, fmt.Errorf("failed to scale negative direction")
		}
		z := zeros(len(direction))
		for i, x := range direction {
			z[i].Mul(scale, x)
		}
		return refute(reason, "", t, z, upolyEval(line, scale))
	}
	var neg, ker []*big.Rat
	v.Factors, neg = pivotedLDLT(v.Q)
	if neg != nil {
		return along("Q_NOT_PSD", neg)
	}
	v.Result.Rank = len(v.Factors)
	var ok bool
	ok, v.Alpha, ker = solveSymmetricLinear(v.Q, v.A)
	if !ok {
		return along("A_NOT_IN_IMAGE_Q", ker)
	}
	ok, v.Beta, ker = solveSymmetricLinear(v.Q, v.B)
	if !ok {
		return along("B_NOT_IN_IMAGE_Q", ker)
	}
	v.R = upolyTrim(upoly{dot(v.Beta, v.B), mul(rat(2), dot(v.Alpha, v.B)), dot(v.Alpha, v.A)})
	v.UTilde = upolySub(v.F, v.R)
	// Reconstruct the constant, t and t^2 terms via the actual squares.
	// The matrix and both linear coefficients were checked above.
	expanded := v.UTilde
	for _, f := range v.Factors {
		shift := upoly{dot(f.V, v.Beta), dot(f.V, v.Alpha)}
		expanded = upolyAdd(expanded, upolyMul(upoly{f.D}, upolyMul(shift, shift)))
	}
	if len(upolySub(expanded, v.F)) != 0 {
		return nil, fmt.Errorf("completion of squares failed")
	}
	if valid, detail := upolyIsGloballyNonneg(v.UTilde); !valid {
		reason := "U_TILDE_NOT_NONNEG"
		if s.Mode == "quadratic" {
			reason = "CONSTANT_NEGATIVE"
			detail = ""
		}
		t := findNegativeRational(v.UTilde)
		if t == nil {
			return nil, fmt.Errorf("missing residual witness")
		}
		z := zeros(len(v.Q))
		for i := range z {
			z[i].Mul(v.Alpha[i], t).Add(z[i], v.Beta[i]).Neg(z[i])
		}
		return refute(reason, detail, t, z, upolyEval(v.UTilde, t))
	}
	v.Result.OK = true
	return v, nil
}
