package main

import (
	"fmt"
	"slices"
)

// AbelianGroup represents a finite abelian group Z/m_1Z x ... x Z/m_kZ.
type AbelianGroup struct {
	Kind     string // "cyclic", "f2_vec", "fp_vec", "product"
	Moduli   []int
	Prime    int // set when Kind == "fp_vec"
	Dim      int // set when Kind == "f2_vec" or "fp_vec"
	Order    int
	Exponent int
}

func gcdInt(a, b int) int {
	if a < 0 {
		a = -a
	}
	if b < 0 {
		b = -b
	}
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

func lcmIntBounded(a, b, limit int) (int, error) {
	if a <= 0 || b <= 0 {
		return 0, fmt.Errorf("group modulus must be positive")
	}
	g := gcdInt(a, b)
	q := a / g
	if q > limit/b {
		return 0, fmt.Errorf("group exponent exceeds limit %d", limit)
	}
	return q * b, nil
}

func isPrimeInt(p int) bool {
	if p < 2 {
		return false
	}
	for d := 2; d*d <= p; d++ {
		if p%d == 0 {
			return false
		}
	}
	return true
}

func newAbelianGroup(kind string, order, prime, dim int, moduli []int) (*AbelianGroup, error) {
	var mods []int
	switch kind {
	case "cyclic":
		if order < 1 || order > maxGroupOrder {
			return nil, fmt.Errorf("cyclic order %d out of range [1, %d]", order, maxGroupOrder)
		}
		mods = []int{order}
	case "f2_vec":
		if dim < 1 || dim > maxDim {
			return nil, fmt.Errorf("f2_vec dim %d out of range [1, %d]", dim, maxDim)
		}
		mods = make([]int, dim)
		for i := range mods {
			mods[i] = 2
		}
	case "fp_vec":
		if !isPrimeInt(prime) || prime > maxGroupOrder {
			return nil, fmt.Errorf("fp_vec prime %d must be a prime <= %d", prime, maxGroupOrder)
		}
		if dim < 1 || dim > maxDim {
			return nil, fmt.Errorf("fp_vec dim %d out of range [1, %d]", dim, maxDim)
		}
		mods = make([]int, dim)
		for i := range mods {
			mods[i] = prime
		}
	case "product":
		if len(moduli) < 1 || len(moduli) > maxFactors {
			return nil, fmt.Errorf("product moduli count %d out of range [1, %d]", len(moduli), maxFactors)
		}
		mods = slices.Clone(moduli)
		for i, m := range mods {
			if m < 1 || m > maxGroupOrder {
				return nil, fmt.Errorf("product modulus[%d] = %d out of range [1, %d]", i, m, maxGroupOrder)
			}
		}
	default:
		return nil, fmt.Errorf("unsupported group kind %q", kind)
	}

	totalOrder := 1
	exponent := 1
	for _, m := range mods {
		if totalOrder > maxGroupOrder/m {
			return nil, fmt.Errorf("group order exceeds maximum %d", maxGroupOrder)
		}
		totalOrder *= m
		var err error
		exponent, err = lcmIntBounded(exponent, m, maxCyclotomicOrder)
		if err != nil {
			return nil, err
		}
	}
	return &AbelianGroup{
		Kind:     kind,
		Moduli:   mods,
		Prime:    prime,
		Dim:      dim,
		Order:    totalOrder,
		Exponent: exponent,
	}, nil
}

// Element converts a lexicographic index in [0, Order) to its coordinate tuple.
func (g *AbelianGroup) Element(idx int) []int {
	coords := make([]int, len(g.Moduli))
	rem := idx
	for i := len(g.Moduli) - 1; i >= 0; i-- {
		m := g.Moduli[i]
		coords[i] = rem % m
		rem /= m
	}
	return coords
}

// Index converts a coordinate tuple into its lexicographic index in [0, Order).
func (g *AbelianGroup) Index(coords []int) (int, error) {
	if len(coords) != len(g.Moduli) {
		return 0, fmt.Errorf("expected %d coordinates, got %d", len(g.Moduli), len(coords))
	}
	idx := 0
	for i, c := range coords {
		m := g.Moduli[i]
		if c < 0 || c >= m {
			return 0, fmt.Errorf("coordinate[%d] = %d out of range [0, %d)", i, c, m)
		}
		idx = idx*m + c
	}
	return idx, nil
}

// Elements returns all |G| group elements in lexicographic order.
func (g *AbelianGroup) Elements() [][]int {
	elems := make([][]int, g.Order)
	for i := 0; i < g.Order; i++ {
		elems[i] = g.Element(i)
	}
	return elems
}

// SubIdx returns the index of (Element(a) - Element(b)) in G.
func (g *AbelianGroup) SubIdx(a, b int) int {
	ca := g.Element(a)
	cb := g.Element(b)
	diff := make([]int, len(g.Moduli))
	for i, m := range g.Moduli {
		d := (ca[i] - cb[i]) % m
		if d < 0 {
			d += m
		}
		diff[i] = d
	}
	idx, _ := g.Index(diff)
	return idx
}

// Pairing returns the exponent e in [0, Exponent) such that chi(x) = zeta_M^e.
func (g *AbelianGroup) Pairing(chiIdx, elemIdx int) int {
	chi := g.Element(chiIdx)
	elem := g.Element(elemIdx)
	sum := 0
	for i, m := range g.Moduli {
		scale := g.Exponent / m
		sum += chi[i] * elem[i] * scale
	}
	return sum % g.Exponent
}

// CanonicalCharMatrix builds the exact |G| x |G| character matrix M[chi][x] = zeta_M^{<chi, x>}.
func (g *AbelianGroup) CanonicalCharMatrix(cf *CycloField) [][]Cyclo {
	mat := make([][]Cyclo, g.Order)
	for chi := 0; chi < g.Order; chi++ {
		row := make([]Cyclo, g.Order)
		for x := 0; x < g.Order; x++ {
			row[x] = cf.Power(g.Pairing(chi, x))
		}
		mat[chi] = row
	}
	return mat
}
