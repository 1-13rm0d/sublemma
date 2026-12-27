package main

import (
	"fmt"
	"math/big"
	"strings"
)

const (
	maxGroupOrder      = 64
	maxCyclotomicOrder = 32
	maxDim             = 6
	maxFactors         = 6
)

// CycloField represents the exact cyclotomic field Q[zeta_m] = Q[x] / (Phi_m(x)).
type CycloField struct {
	Order  int
	Phi    int
	Poly   []*big.Int // monic Phi_m(x) of degree Phi, Poly[Phi] == 1
	Powers []Cyclo    // Powers[k] = zeta_m^k mod Phi_m(x) for 0 <= k < Order
}

// Cyclo is an exact element of Q[zeta_m] represented as sum_{i=0}^{Phi-1} Coeffs[i] * zeta_m^i.
type Cyclo struct {
	Coeffs []*big.Rat
}

func newCycloField(m int) (*CycloField, error) {
	if m < 1 || m > maxCyclotomicOrder {
		return nil, fmt.Errorf("cyclotomic order %d out of range [1, %d]", m, maxCyclotomicOrder)
	}
	poly, err := cyclotomicPoly(m)
	if err != nil {
		return nil, err
	}
	phi := len(poly) - 1
	cf := &CycloField{
		Order: m,
		Phi:   phi,
		Poly:  poly,
	}
	cf.Powers = make([]Cyclo, m)
	cf.Powers[0] = cf.One()
	for k := 1; k < m; k++ {
		cf.Powers[k] = cf.mulByX(cf.Powers[k-1])
	}
	return cf, nil
}

// cyclotomicPoly computes the exact monic m-th cyclotomic polynomial Phi_m(x) in Z[x].
func cyclotomicPoly(m int) ([]*big.Int, error) {
	divisors := make([]int, 0)
	for d := 1; d <= m; d++ {
		if m%d == 0 {
			divisors = append(divisors, d)
		}
	}
	polys := make(map[int][]*big.Int, len(divisors))
	for _, d := range divisors {
		num := make([]*big.Int, d+1)
		for i := range num {
			num[i] = new(big.Int)
		}
		num[0] = big.NewInt(-1)
		num[d] = big.NewInt(1)
		for _, k := range divisors {
			if k < d && d%k == 0 {
				var err error
				num, err = polyDivExactInt(num, polys[k])
				if err != nil {
					return nil, fmt.Errorf("internal cyclotomic polynomial division Phi_%d / Phi_%d: %w", d, k, err)
				}
			}
		}
		polys[d] = num
	}
	return polys[m], nil
}

// polyDivExactInt divides polynomial a by monic polynomial b in Z[x], requiring zero remainder.
func polyDivExactInt(a, b []*big.Int) ([]*big.Int, error) {
	degA := len(a) - 1
	degB := len(b) - 1
	if degB < 0 || b[degB].Cmp(big.NewInt(1)) != 0 {
		return nil, fmt.Errorf("divisor must be monic")
	}
	if degA < degB {
		return nil, fmt.Errorf("dividend degree %d < divisor degree %d", degA, degB)
	}
	rem := make([]*big.Int, len(a))
	for i, c := range a {
		rem[i] = new(big.Int).Set(c)
	}
	q := make([]*big.Int, degA-degB+1)
	for i := range q {
		q[i] = new(big.Int)
	}
	for i := degA; i >= degB; i-- {
		if rem[i].Sign() == 0 {
			continue
		}
		coeff := new(big.Int).Set(rem[i])
		q[i-degB] = coeff
		for j := 0; j <= degB; j++ {
			prod := new(big.Int).Mul(coeff, b[j])
			rem[i-degB+j].Sub(rem[i-degB+j], prod)
		}
	}
	for i := 0; i < degB; i++ {
		if rem[i].Sign() != 0 {
			return nil, fmt.Errorf("non-zero remainder at degree %d", i)
		}
	}
	return q, nil
}

func (cf *CycloField) Zero() Cyclo {
	c := make([]*big.Rat, cf.Phi)
	for i := range c {
		c[i] = new(big.Rat)
	}
	return Cyclo{Coeffs: c}
}

func (cf *CycloField) One() Cyclo {
	z := cf.Zero()
	z.Coeffs[0].SetInt64(1)
	return z
}

func (cf *CycloField) FromInt64(v int64) Cyclo {
	z := cf.Zero()
	z.Coeffs[0].SetInt64(v)
	return z
}

func (cf *CycloField) FromRat(r *big.Rat) Cyclo {
	z := cf.Zero()
	z.Coeffs[0].Set(r)
	return z
}

func (cf *CycloField) FromCoeffs(coeffs []*big.Rat) (Cyclo, error) {
	if len(coeffs) != cf.Phi {
		return Cyclo{}, fmt.Errorf("expected %d cyclotomic coefficients for Q[zeta_%d], got %d", cf.Phi, cf.Order, len(coeffs))
	}
	out := make([]*big.Rat, cf.Phi)
	for i, c := range coeffs {
		out[i] = new(big.Rat).Set(c)
	}
	return Cyclo{Coeffs: out}, nil
}

func (cf *CycloField) Power(exp int) Cyclo {
	r := exp % cf.Order
	if r < 0 {
		r += cf.Order
	}
	return cf.Clone(cf.Powers[r])
}

func (cf *CycloField) Clone(a Cyclo) Cyclo {
	out := make([]*big.Rat, cf.Phi)
	for i := 0; i < cf.Phi; i++ {
		out[i] = new(big.Rat).Set(a.Coeffs[i])
	}
	return Cyclo{Coeffs: out}
}

func (cf *CycloField) Add(a, b Cyclo) Cyclo {
	out := make([]*big.Rat, cf.Phi)
	for i := 0; i < cf.Phi; i++ {
		out[i] = new(big.Rat).Add(a.Coeffs[i], b.Coeffs[i])
	}
	return Cyclo{Coeffs: out}
}

func (cf *CycloField) Sub(a, b Cyclo) Cyclo {
	out := make([]*big.Rat, cf.Phi)
	for i := 0; i < cf.Phi; i++ {
		out[i] = new(big.Rat).Sub(a.Coeffs[i], b.Coeffs[i])
	}
	return Cyclo{Coeffs: out}
}

func (cf *CycloField) ScaleRat(s *big.Rat, a Cyclo) Cyclo {
	out := make([]*big.Rat, cf.Phi)
	for i := 0; i < cf.Phi; i++ {
		out[i] = new(big.Rat).Mul(s, a.Coeffs[i])
	}
	return Cyclo{Coeffs: out}
}

func (cf *CycloField) ScaleInt64(s int64, a Cyclo) Cyclo {
	return cf.ScaleRat(big.NewRat(s, 1), a)
}

func (cf *CycloField) mulByX(a Cyclo) Cyclo {
	d := cf.Phi
	buf := make([]*big.Rat, d+1)
	buf[0] = new(big.Rat)
	for i := 0; i < d; i++ {
		buf[i+1] = new(big.Rat).Set(a.Coeffs[i])
	}
	return cf.reduce(buf)
}

func (cf *CycloField) Mul(a, b Cyclo) Cyclo {
	d := cf.Phi
	buf := make([]*big.Rat, 2*d-1)
	for i := range buf {
		buf[i] = new(big.Rat)
	}
	prod := new(big.Rat)
	cf.mulAccumRaw(buf, prod, a, b)
	return cf.reduce(buf)
}

func (cf *CycloField) mulAccumRaw(buf []*big.Rat, prod *big.Rat, a, b Cyclo) {
	d := cf.Phi
	for i := 0; i < d; i++ {
		if a.Coeffs[i].Sign() == 0 {
			continue
		}
		for j := 0; j < d; j++ {
			if b.Coeffs[j].Sign() == 0 {
				continue
			}
			prod.Mul(a.Coeffs[i], b.Coeffs[j])
			buf[i+j].Add(buf[i+j], prod)
		}
	}
}

func (cf *CycloField) reduce(buf []*big.Rat) Cyclo {
	d := cf.Phi
	term := new(big.Rat)
	polyRat := new(big.Rat)
	for deg := len(buf) - 1; deg >= d; deg-- {
		if buf[deg].Sign() == 0 {
			continue
		}
		lead := new(big.Rat).Set(buf[deg])
		buf[deg].SetInt64(0)
		for j := 0; j < d; j++ {
			if cf.Poly[j].Sign() == 0 {
				continue
			}
			polyRat.SetInt(cf.Poly[j])
			term.Mul(lead, polyRat)
			buf[deg-d+j].Sub(buf[deg-d+j], term)
		}
	}
	out := make([]*big.Rat, d)
	for i := 0; i < d; i++ {
		if i < len(buf) {
			out[i] = new(big.Rat).Set(buf[i])
		} else {
			out[i] = new(big.Rat)
		}
	}
	return Cyclo{Coeffs: out}
}

// Conj computes exact complex conjugation: zeta_m^k -> zeta_m^{(m - k) mod m}.
func (cf *CycloField) Conj(a Cyclo) Cyclo {
	acc := cf.Zero()
	for k := 0; k < cf.Phi; k++ {
		if a.Coeffs[k].Sign() == 0 {
			continue
		}
		invK := (cf.Order - k) % cf.Order
		scaled := cf.ScaleRat(a.Coeffs[k], cf.Powers[invK])
		acc = cf.Add(acc, scaled)
	}
	return acc
}

// NormSq computes |a|^2 = a * conj(a) in Q[zeta_m].
func (cf *CycloField) NormSq(a Cyclo) Cyclo {
	return cf.Mul(a, cf.Conj(a))
}

func (cf *CycloField) Equal(a, b Cyclo) bool {
	if len(a.Coeffs) != cf.Phi || len(b.Coeffs) != cf.Phi {
		return false
	}
	for i := 0; i < cf.Phi; i++ {
		if a.Coeffs[i].Cmp(b.Coeffs[i]) != 0 {
			return false
		}
	}
	return true
}

func (cf *CycloField) IsZero(a Cyclo) bool {
	for i := 0; i < cf.Phi; i++ {
		if a.Coeffs[i].Sign() != 0 {
			return false
		}
	}
	return true
}

func (cf *CycloField) IsRat(a Cyclo) bool {
	for i := 1; i < cf.Phi; i++ {
		if a.Coeffs[i].Sign() != 0 {
			return false
		}
	}
	return true
}

func (cf *CycloField) Format(a Cyclo) string {
	parts := make([]string, len(a.Coeffs))
	for i, c := range a.Coeffs {
		parts[i] = formatRat(c)
	}
	if len(parts) == 1 {
		return parts[0]
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func formatRat(r *big.Rat) string {
	if r.IsInt() {
		return r.Num().String()
	}
	return r.RatString()
}

func lcmBigInt(a, b *big.Int) *big.Int {
	if a.Sign() == 0 || b.Sign() == 0 {
		return big.NewInt(0)
	}
	g := new(big.Int).GCD(nil, nil, a, b)
	q := new(big.Int).Quo(a, g)
	return new(big.Int).Mul(q, b)
}

func lcmDenomSlice(vals []Cyclo) *big.Int {
	d := big.NewInt(1)
	for _, v := range vals {
		for _, c := range v.Coeffs {
			d = lcmBigInt(d, c.Denom())
		}
	}
	return d
}

func lcmDenomMatrix(mat [][]Cyclo) *big.Int {
	d := big.NewInt(1)
	for _, row := range mat {
		d = lcmBigInt(d, lcmDenomSlice(row))
	}
	return d
}
