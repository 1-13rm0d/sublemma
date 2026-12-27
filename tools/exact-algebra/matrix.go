package main

import "math/big"

type matrix [][]*big.Rat

func newMatrix(rows, cols int) matrix {
	a := make(matrix, rows)
	for i := range a {
		a[i] = make([]*big.Rat, cols)
	}
	return a
}

func (a matrix) cols() int { return len(a[0]) }

func (a matrix) strings() [][]string {
	out := make([][]string, len(a))
	for i := range a {
		out[i] = rationalStrings(a[i])
	}
	return out
}

func rationalStrings(v []*big.Rat) []string {
	out := make([]string, len(v))
	for i, x := range v {
		out[i] = x.RatString()
	}
	return out
}

func (b *budget) add(x, y *big.Rat) *big.Rat {
	b.spend()
	return b.rational(new(big.Rat).Add(x, y))
}

func (b *budget) sub(x, y *big.Rat) *big.Rat {
	b.spend()
	return b.rational(new(big.Rat).Sub(x, y))
}

func (b *budget) mul(x, y *big.Rat) *big.Rat {
	b.spend()
	return b.rational(new(big.Rat).Mul(x, y))
}

func (b *budget) quo(x, y *big.Rat) *big.Rat {
	b.spend()
	return b.rational(new(big.Rat).Quo(x, y))
}

func identity(n int) matrix {
	out := newMatrix(n, n)
	for i := range out {
		for j := range out[i] {
			out[i][j] = new(big.Rat)
		}
		out[i][i].SetInt64(1)
	}
	return out
}

func multiply(a, c matrix, b *budget) matrix {
	out := newMatrix(len(a), c.cols())
	for i := range out {
		for j := range out[i] {
			sum := new(big.Rat)
			for k := range c {
				sum = b.add(sum, b.mul(a[i][k], c[k][j]))
			}
			out[i][j] = sum
		}
	}
	return out
}

type pivot struct {
	Column   int    `json:"column"`
	SwapWith int    `json:"swap_with"`
	Value    string `json:"value"`
}

type detCertificate struct {
	Method   string  `json:"method"`
	SwapSign int     `json:"swap_sign"`
	Pivots   []pivot `json:"pivots"`
}

func determinant(a matrix, b *budget) (*big.Rat, detCertificate) {
	for _, row := range a {
		for _, x := range row {
			if !x.IsInt() {
				return rationalDet(a, b)
			}
		}
	}
	return bareiss(a, b)
}

func bareiss(a matrix, b *budget) (*big.Rat, detCertificate) {
	n := len(a)
	z := make([][]*big.Int, n)
	for i, row := range a {
		z[i] = make([]*big.Int, n)
		for j, x := range row {
			z[i][j] = x.Num()
		}
	}
	cert := detCertificate{"bareiss", 1, []pivot{}}
	previous := big.NewInt(1)
	for k := range n {
		row := k
		for row < n && z[row][k].Sign() == 0 {
			row++
		}
		if row == n {
			return new(big.Rat), cert
		}
		z[k], z[row] = z[row], z[k]
		if row != k {
			cert.SwapSign = -cert.SwapSign
		}
		p := z[k][k]
		cert.Pivots = append(cert.Pivots, pivot{k, row, p.String()})
		for i := k + 1; i < n; i++ {
			for j := k + 1; j < n; j++ {
				b.spend()
				left := b.integer(new(big.Int).Mul(p, z[i][j]))
				right := b.integer(new(big.Int).Mul(z[i][k], z[k][j]))
				numerator := b.integer(left.Sub(left, right))
				q, r := new(big.Int), new(big.Int)
				q.QuoRem(numerator, previous, r)
				if r.Sign() != 0 {
					executionError("nonexact Bareiss division")
				}
				z[i][j] = b.integer(q)
			}
			z[i][k] = new(big.Int)
		}
		previous = p
	}
	d := new(big.Rat).SetInt(previous)
	if cert.SwapSign < 0 {
		d.Neg(d)
	}
	return d, cert
}

type echelon struct {
	a, lower     matrix
	pivots       []pivot
	originalRows []int
	swapSign     int
}

func eliminate(a, rhs matrix, b *budget) echelon {
	return gaussian(a, rhs, false, b)
}

func gaussian(a, rhs matrix, recordLower bool, b *budget) echelon {
	m, n := len(a), a.cols()
	e := echelon{
		a: make(matrix, m), pivots: []pivot{},
		originalRows: make([]int, m), swapSign: 1,
	}
	if recordLower {
		e.lower = identity(m)
	}
	for i, row := range a {
		e.a[i] = append([]*big.Rat(nil), row...)
		e.originalRows[i] = i
		if rhs != nil {
			e.a[i] = append(e.a[i], rhs[i]...)
		}
	}
	for col := 0; col < n && len(e.pivots) < m; col++ {
		k := len(e.pivots)
		row := k
		for row < m && e.a[row][col].Sign() == 0 {
			row++
		}
		if row == m {
			continue
		}
		e.a[k], e.a[row] = e.a[row], e.a[k]
		e.originalRows[k], e.originalRows[row] = e.originalRows[row], e.originalRows[k]
		if row != k {
			e.swapSign = -e.swapSign
			if recordLower {
				for j := range k {
					e.lower[k][j], e.lower[row][j] = e.lower[row][j], e.lower[k][j]
				}
			}
		}
		p := e.a[k][col]
		e.pivots = append(e.pivots, pivot{col, row, p.RatString()})
		for i := k + 1; i < m; i++ {
			if e.a[i][col].Sign() == 0 {
				continue
			}
			factor := b.quo(e.a[i][col], p)
			if recordLower {
				e.lower[i][k] = factor
			}
			e.a[i][col] = new(big.Rat)
			for j := col + 1; j < len(e.a[i]); j++ {
				e.a[i][j] = b.sub(e.a[i][j], b.mul(factor, e.a[k][j]))
			}
		}
	}
	return e
}

func rationalDet(a matrix, b *budget) (*big.Rat, detCertificate) {
	e := eliminate(a, nil, b)
	cert := detCertificate{"gaussian", e.swapSign, e.pivots}
	if len(e.pivots) != len(a) {
		return new(big.Rat), cert
	}
	product := new(big.Rat).SetInt64(int64(e.swapSign))
	for i := range a {
		product = b.mul(product, e.a[i][i])
	}
	return product, cert
}

func (e echelon) backSubstitute(v, rhs []*big.Rat, b *budget) {
	for i := len(e.pivots) - 1; i >= 0; i-- {
		col := e.pivots[i].Column
		sum := rhs[i]
		for j := col + 1; j < len(v); j++ {
			sum = b.sub(sum, b.mul(e.a[i][j], v[j]))
		}
		v[col] = b.quo(sum, e.a[i][col])
	}
}

func zeroVector(n int) []*big.Rat {
	v := make([]*big.Rat, n)
	for i := range v {
		v[i] = new(big.Rat)
	}
	return v
}

func (e echelon) kernel(n int, b *budget) []*big.Rat {
	free := 0
	for _, p := range e.pivots {
		if p.Column != free {
			break
		}
		free++
	}
	v := zeroVector(n)
	v[free].SetInt64(1)
	e.backSubstitute(v, zeroVector(len(e.pivots)), b)
	return v
}

func inverse(a matrix, b *budget) matrix {
	n := len(a)
	e := eliminate(a, identity(n), b)
	if len(e.pivots) != n {
		executionError("inverse of a singular matrix")
	}
	out := newMatrix(n, n)
	for j := range n {
		rhs := make([]*big.Rat, n)
		for i := range n {
			rhs[i] = e.a[i][n+j]
		}
		v := zeroVector(n)
		e.backSubstitute(v, rhs, b)
		for i := range n {
			out[i][j] = v[i]
		}
	}
	return out
}
