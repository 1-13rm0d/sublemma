package main

import (
	"fmt"
	"math/big"
)

const (
	statusVerified = "verified"
	statusRejected = "rejected"
)

type GroupSummary struct {
	Kind     string `json:"kind"`
	Moduli   []int  `json:"moduli"`
	Order    int    `json:"order"`
	Exponent int    `json:"exponent"`
}

type CapSizeCheck struct {
	Size          int    `json:"size"`
	ParsevalSum   int    `json:"parseval_sum"`
	MinFiberTotal *int   `json:"min_fiber_total,omitempty"`
	MaxFiberTotal *int   `json:"max_fiber_total,omitempty"`
	Contradicted  bool   `json:"contradicted"`
	Detail        string `json:"detail"`
}

type Report struct {
	ID                   string         `json:"id"`
	Mode                 string         `json:"mode"`
	Status               string         `json:"status"`
	SpecSHA256           string         `json:"spec_sha256"`
	Group                GroupSummary   `json:"group"`
	CyclotomicOrder      int            `json:"cyclotomic_order"`
	CyclotomicDegree     int            `json:"cyclotomic_degree"`
	OrthogonalityOK      bool           `json:"orthogonality_ok"`
	ParsevalOK           *bool          `json:"parseval_ok,omitempty"`
	InversionOK          *bool          `json:"inversion_ok,omitempty"`
	ConvolutionOK        *bool          `json:"convolution_ok,omitempty"`
	CosetOK              *bool          `json:"coset_ok,omitempty"`
	ParsevalLHS          string         `json:"parseval_lhs,omitempty"`
	ParsevalRHS          string         `json:"parseval_rhs,omitempty"`
	FourierTransform     []string       `json:"fourier_transform,omitempty"`
	Convolution          []string       `json:"convolution,omitempty"`
	CosetFibers          []string       `json:"coset_fibers,omitempty"`
	ClaimedBound         *int           `json:"claimed_bound,omitempty"`
	CapChecks            []CapSizeCheck `json:"cap_checks,omitempty"`
	CounterexampleValid  *bool          `json:"counterexample_valid,omitempty"`
	CounterexamplePoints [][]int        `json:"counterexample_points,omitempty"`
	Reason               string         `json:"reason,omitempty"`

	// Unexported verified artifacts for Lean emission.
	charMat     [][]Cyclo
	fHat        []Cyclo
	hHat        []Cyclo
	conv        []Cyclo
	convHat     []Cyclo
	cosetFibers []Cyclo
	cosetIdx    int
}

func boolPtr(b bool) *bool { return &b }
func intPtr(v int) *int    { return &v }

func verifySpec(s *Spec, specSHA256 string) Report {
	r := Report{
		ID:         s.ID,
		Mode:       s.Mode,
		Status:     statusRejected,
		SpecSHA256: specSHA256,
		Group: GroupSummary{
			Kind:     s.Group.Kind,
			Moduli:   s.Group.Moduli,
			Order:    s.Group.Order,
			Exponent: s.Group.Exponent,
		},
		CyclotomicOrder:  s.Field.Order,
		CyclotomicDegree: s.Field.Phi,
	}

	mat := s.CharMatrix
	if mat == nil {
		mat = s.Group.CanonicalCharMatrix(s.Field)
	}
	if err := checkOrthogonality(s.Field, mat); err != nil {
		r.OrthogonalityOK = false
		r.Reason = err.Error()
		return r
	}
	r.OrthogonalityOK = true
	r.charMat = mat

	switch s.Mode {
	case "parseval":
		verifyParseval(s, &r)
	case "convolution":
		verifyConvolution(s, &r)
	case "cap_bound":
		verifyCapBound(s, &r)
	default:
		r.Reason = fmt.Sprintf("unsupported mode %q", s.Mode)
	}
	return r
}

func checkOrthogonality(cf *CycloField, mat [][]Cyclo) error {
	n := len(mat)
	nElem := cf.FromInt64(int64(n))
	zero := cf.Zero()

	// Precompute conjugated matrix once (O(N^2)) instead of inside the O(N^3) loops.
	conjMat := make([][]Cyclo, n)
	for i := 0; i < n; i++ {
		row := make([]Cyclo, n)
		for j := 0; j < n; j++ {
			row[j] = cf.Conj(mat[i][j])
		}
		conjMat[i] = row
	}

	buf := make([]*big.Rat, 2*cf.Phi-1)
	for i := range buf {
		buf[i] = new(big.Rat)
	}
	prod := new(big.Rat)
	resetBuf := func() {
		for i := range buf {
			buf[i].SetInt64(0)
		}
	}

	// Row orthogonality: sum_g M[i][g] * conj(M[j][g]) = |G| * delta_{i,j}.
	// Since M * M^* is Hermitian, checking j >= i covers all (i, j) pairs.
	for i := 0; i < n; i++ {
		for j := i; j < n; j++ {
			resetBuf()
			for g := 0; g < n; g++ {
				cf.mulAccumRaw(buf, prod, mat[i][g], conjMat[j][g])
			}
			acc := cf.reduce(buf)
			expected := zero
			if i == j {
				expected = nElem
			}
			if !cf.Equal(acc, expected) {
				return fmt.Errorf("character matrix row orthogonality failed at (%d, %d): got %s, expected %s",
					i, j, cf.Format(acc), cf.Format(expected))
			}
		}
	}

	// Column orthogonality: sum_chi M[chi][g] * conj(M[chi][h]) = |G| * delta_{g,h}.
	// Since M^* * M is Hermitian, checking h >= g covers all (g, h) pairs.
	for g := 0; g < n; g++ {
		for h := g; h < n; h++ {
			resetBuf()
			for chi := 0; chi < n; chi++ {
				cf.mulAccumRaw(buf, prod, mat[chi][g], conjMat[chi][h])
			}
			acc := cf.reduce(buf)
			expected := zero
			if g == h {
				expected = nElem
			}
			if !cf.Equal(acc, expected) {
				return fmt.Errorf("character matrix column orthogonality failed at (%d, %d): got %s, expected %s",
					g, h, cf.Format(acc), cf.Format(expected))
			}
		}
	}
	return nil
}

func checkCanonicalMatrixMatch(cf *CycloField, g *AbelianGroup, mat [][]Cyclo) error {
	canon := g.CanonicalCharMatrix(cf)
	for i := 0; i < g.Order; i++ {
		for j := 0; j < g.Order; j++ {
			if !cf.Equal(mat[i][j], canon[i][j]) {
				return fmt.Errorf("character_matrix[%d][%d] = %s does not match canonical group character %s",
					i, j, cf.Format(mat[i][j]), cf.Format(canon[i][j]))
			}
		}
	}
	return nil
}

func computeDFT(cf *CycloField, mat [][]Cyclo, f []Cyclo) []Cyclo {
	n := len(f)
	out := make([]Cyclo, n)
	for chi := 0; chi < n; chi++ {
		acc := cf.Zero()
		for g := 0; g < n; g++ {
			acc = cf.Add(acc, cf.Mul(f[g], cf.Conj(mat[chi][g])))
		}
		out[chi] = acc
	}
	return out
}

func computeParsevalSides(cf *CycloField, f, fHat []Cyclo) (lhs, rhs Cyclo) {
	n := len(f)
	lhs = cf.Zero()
	for chi := 0; chi < n; chi++ {
		lhs = cf.Add(lhs, cf.NormSq(fHat[chi]))
	}
	sumF := cf.Zero()
	for g := 0; g < n; g++ {
		sumF = cf.Add(sumF, cf.NormSq(f[g]))
	}
	rhs = cf.ScaleInt64(int64(n), sumF)
	return lhs, rhs
}

func checkInversion(cf *CycloField, mat [][]Cyclo, f, fHat []Cyclo) error {
	n := len(f)
	for g := 0; g < n; g++ {
		acc := cf.Zero()
		for chi := 0; chi < n; chi++ {
			acc = cf.Add(acc, cf.Mul(fHat[chi], mat[chi][g]))
		}
		expected := cf.ScaleInt64(int64(n), f[g])
		if !cf.Equal(acc, expected) {
			return fmt.Errorf("Fourier inversion failed at element %d: got %s, expected %s",
				g, cf.Format(acc), cf.Format(expected))
		}
	}
	return nil
}

func verifyCosetRestriction(s *Spec, r *Report, f, fHat []Cyclo) error {
	if len(s.CosetCharacter) == 0 {
		return nil
	}
	if s.CharMatrix != nil {
		if err := checkCanonicalMatrixMatch(s.Field, s.Group, r.charMat); err != nil {
			return err
		}
	}
	cf := s.Field
	chiIdx, err := s.Group.Index(s.CosetCharacter)
	if err != nil {
		return err
	}
	m := s.Group.Exponent
	fibers := make([]Cyclo, m)
	for t := 0; t < m; t++ {
		fibers[t] = cf.Zero()
	}
	for g := 0; g < s.Group.Order; g++ {
		t := s.Group.Pairing(chiIdx, g)
		fibers[t] = cf.Add(fibers[t], f[g])
	}
	sumFibers := cf.Zero()
	weighted := cf.Zero()
	for t := 0; t < m; t++ {
		sumFibers = cf.Add(sumFibers, fibers[t])
		weighted = cf.Add(weighted, cf.Mul(fibers[t], cf.Conj(cf.Power(t))))
	}
	if !cf.Equal(sumFibers, fHat[0]) {
		return fmt.Errorf("coset fiber sum %s != f_hat(0) %s", cf.Format(sumFibers), cf.Format(fHat[0]))
	}
	if !cf.Equal(weighted, fHat[chiIdx]) {
		return fmt.Errorf("coset fiber transform %s != f_hat(%v) %s",
			cf.Format(weighted), s.CosetCharacter, cf.Format(fHat[chiIdx]))
	}
	r.CosetOK = boolPtr(true)
	r.cosetFibers = fibers
	r.cosetIdx = chiIdx
	r.CosetFibers = make([]string, m)
	for t := 0; t < m; t++ {
		r.CosetFibers[t] = cf.Format(fibers[t])
	}
	return nil
}

func verifyParseval(s *Spec, r *Report) {
	cf := s.Field
	fHat := computeDFT(cf, r.charMat, s.Function)
	r.fHat = fHat
	r.FourierTransform = make([]string, len(fHat))
	for i, v := range fHat {
		r.FourierTransform[i] = cf.Format(v)
	}

	if s.FourierTransform != nil {
		for i := range fHat {
			if !cf.Equal(fHat[i], s.FourierTransform[i]) {
				r.ParsevalOK = boolPtr(false)
				r.Reason = fmt.Errorf("fourier_transform[%d] mismatch: computed %s, spec has %s",
					i, cf.Format(fHat[i]), cf.Format(s.FourierTransform[i])).Error()
				return
			}
		}
	}

	lhs, rhs := computeParsevalSides(cf, s.Function, fHat)
	r.ParsevalLHS = cf.Format(lhs)
	r.ParsevalRHS = cf.Format(rhs)
	if !cf.Equal(lhs, rhs) {
		r.ParsevalOK = boolPtr(false)
		r.Reason = fmt.Sprintf("Parseval identity failed: LHS %s != RHS %s", r.ParsevalLHS, r.ParsevalRHS)
		return
	}
	if s.ExpectedParseval != nil && !cf.Equal(lhs, *s.ExpectedParseval) {
		r.ParsevalOK = boolPtr(false)
		r.Reason = fmt.Sprintf("expected_parseval mismatch: computed %s, spec has %s",
			r.ParsevalLHS, cf.Format(*s.ExpectedParseval))
		return
	}
	r.ParsevalOK = boolPtr(true)

	if err := checkInversion(cf, r.charMat, s.Function, fHat); err != nil {
		r.InversionOK = boolPtr(false)
		r.Reason = err.Error()
		return
	}
	r.InversionOK = boolPtr(true)

	if err := verifyCosetRestriction(s, r, s.Function, fHat); err != nil {
		r.CosetOK = boolPtr(false)
		r.Reason = err.Error()
		return
	}

	r.Status = statusVerified
}

func verifyConvolution(s *Spec, r *Report) {
	cf := s.Field
	if s.CharMatrix != nil {
		if err := checkCanonicalMatrixMatch(cf, s.Group, r.charMat); err != nil {
			r.ConvolutionOK = boolPtr(false)
			r.Reason = err.Error()
			return
		}
	}

	n := s.Group.Order
	conv := make([]Cyclo, n)
	for g := 0; g < n; g++ {
		acc := cf.Zero()
		for x := 0; x < n; x++ {
			diff := s.Group.SubIdx(g, x)
			acc = cf.Add(acc, cf.Mul(s.Function[x], s.FunctionG[diff]))
		}
		conv[g] = acc
	}
	r.conv = conv
	r.Convolution = make([]string, n)
	for i, v := range conv {
		r.Convolution[i] = cf.Format(v)
	}

	if s.ExpectedConvolution != nil {
		for i := 0; i < n; i++ {
			if !cf.Equal(conv[i], s.ExpectedConvolution[i]) {
				r.ConvolutionOK = boolPtr(false)
				r.Reason = fmt.Sprintf("expected_convolution[%d] mismatch: computed %s, spec has %s",
					i, cf.Format(conv[i]), cf.Format(s.ExpectedConvolution[i]))
				return
			}
		}
	}

	fHat := computeDFT(cf, r.charMat, s.Function)
	hHat := computeDFT(cf, r.charMat, s.FunctionG)
	convHat := computeDFT(cf, r.charMat, conv)
	r.fHat = fHat
	r.hHat = hHat
	r.convHat = convHat
	r.FourierTransform = make([]string, n)
	for i, v := range convHat {
		r.FourierTransform[i] = cf.Format(v)
	}

	for chi := 0; chi < n; chi++ {
		prod := cf.Mul(fHat[chi], hHat[chi])
		if !cf.Equal(convHat[chi], prod) {
			r.ConvolutionOK = boolPtr(false)
			r.Reason = fmt.Sprintf("convolution theorem failed at character %d: got %s, expected %s",
				chi, cf.Format(convHat[chi]), cf.Format(prod))
			return
		}
	}
	r.ConvolutionOK = boolPtr(true)

	lhs, rhs := computeParsevalSides(cf, conv, convHat)
	r.ParsevalLHS = cf.Format(lhs)
	r.ParsevalRHS = cf.Format(rhs)
	if !cf.Equal(lhs, rhs) {
		r.ParsevalOK = boolPtr(false)
		r.Reason = fmt.Sprintf("Parseval identity for convolution failed: LHS %s != RHS %s", r.ParsevalLHS, r.ParsevalRHS)
		return
	}
	r.ParsevalOK = boolPtr(true)

	if err := checkInversion(cf, r.charMat, conv, convHat); err != nil {
		r.InversionOK = boolPtr(false)
		r.Reason = err.Error()
		return
	}
	r.InversionOK = boolPtr(true)

	if err := verifyCosetRestriction(s, r, s.Function, fHat); err != nil {
		r.CosetOK = boolPtr(false)
		r.Reason = err.Error()
		return
	}

	r.Status = statusVerified
}

func isValidF3CapSet(g *AbelianGroup, pts [][]int) bool {
	k := len(pts)
	for i := 0; i < k; i++ {
		for j := i + 1; j < k; j++ {
			for l := j + 1; l < k; l++ {
				collinear := true
				for d := 0; d < len(g.Moduli); d++ {
					if (pts[i][d]+pts[j][d]+pts[l][d])%3 != 0 {
						collinear = false
						break
					}
				}
				if collinear {
					return false
				}
			}
		}
	}
	return true
}

func fiberNormSqZ3(n0, n1, n2 int) int {
	return n0*n0 + n1*n1 + n2*n2 - n0*n1 - n1*n2 - n2*n0
}

func verifyCapBound(s *Spec, r *Report) {
	r.ClaimedBound = intPtr(s.ClaimedBound)
	if s.CharMatrix != nil {
		if err := checkCanonicalMatrixMatch(s.Field, s.Group, r.charMat); err != nil {
			r.Reason = err.Error()
			return
		}
	}

	if len(s.Counterexample) > 0 {
		valid := isValidF3CapSet(s.Group, s.Counterexample)
		r.CounterexampleValid = boolPtr(valid)
		r.CounterexamplePoints = s.Counterexample
		if valid && len(s.Counterexample) > s.ClaimedBound {
			r.Reason = fmt.Sprintf("claimed bound <= %d refuted by explicit %d-point cap set counterexample",
				s.ClaimedBound, len(s.Counterexample))
			return
		}
	}

	allContradicted := true
	firstUnrefuted := -1
	for k := s.ClaimedBound + 1; k <= s.Group.Order; k++ {
		parsevalSum := s.Group.Order * k
		if s.Group.Dim == 1 {
			if k > 2 {
				r.CapChecks = append(r.CapChecks, CapSizeCheck{
					Size:         k,
					ParsevalSum:  parsevalSum,
					Contradicted: true,
					Detail:       fmt.Sprintf("size %d exceeds single-line cap limit 2 in F_3^1", k),
				})
			} else {
				allContradicted = false
				if firstUnrefuted < 0 {
					firstUnrefuted = k
				}
				r.CapChecks = append(r.CapChecks, CapSizeCheck{
					Size:         k,
					ParsevalSum:  parsevalSum,
					Contradicted: false,
					Detail:       fmt.Sprintf("size %d <= 2 is achievable in F_3^1", k),
				})
			}
			continue
		}

		// Dim == 2: F_3^2 has 9 elements, 8 non-zero characters (4 directions), each fiber is a line of 3 points (n_t <= 2).
		foundTriple := false
		minW, maxW := 0, 0
		for n0 := 0; n0 <= 2; n0++ {
			for n1 := 0; n1 <= 2; n1++ {
				n2 := k - n0 - n1
				if n2 < 0 || n2 > 2 {
					continue
				}
				w := fiberNormSqZ3(n0, n1, n2)
				if !foundTriple {
					minW, maxW = w, w
					foundTriple = true
				} else {
					if w < minW {
						minW = w
					}
					if w > maxW {
						maxW = w
					}
				}
			}
		}

		if !foundTriple {
			r.CapChecks = append(r.CapChecks, CapSizeCheck{
				Size:         k,
				ParsevalSum:  parsevalSum,
				Contradicted: true,
				Detail:       fmt.Sprintf("no line-fiber partition in {0,1,2}^3 sums to %d", k),
			})
			continue
		}

		minTotal := k*k + (s.Group.Order-1)*minW
		maxTotal := k*k + (s.Group.Order-1)*maxW
		contradicted := parsevalSum < minTotal || parsevalSum > maxTotal
		detail := fmt.Sprintf("Parseval sum %d vs forced fiber weight range [%d, %d]", parsevalSum, minTotal, maxTotal)
		if minTotal == maxTotal {
			detail = fmt.Sprintf("Parseval sum %d vs forced fiber weight %d", parsevalSum, minTotal)
		}
		r.CapChecks = append(r.CapChecks, CapSizeCheck{
			Size:          k,
			ParsevalSum:   parsevalSum,
			MinFiberTotal: intPtr(minTotal),
			MaxFiberTotal: intPtr(maxTotal),
			Contradicted:  contradicted,
			Detail:        detail,
		})
		if !contradicted {
			allContradicted = false
			if firstUnrefuted < 0 {
				firstUnrefuted = k
			}
		}
	}

	if !allContradicted {
		if len(r.CounterexamplePoints) == 0 {
			var witness [][]int
			if s.Group.Dim == 2 && s.ClaimedBound < 4 {
				witness = [][]int{{0, 0}, {0, 1}, {1, 0}, {1, 1}}
			} else if s.Group.Dim == 1 && s.ClaimedBound < 2 {
				witness = [][]int{{0}, {1}}
			}
			if len(witness) > s.ClaimedBound && isValidF3CapSet(s.Group, witness) {
				r.CounterexampleValid = boolPtr(true)
				r.CounterexamplePoints = witness
			}
		}
		r.Reason = fmt.Sprintf("claimed bound <= %d not refuted at size %d (Parseval sum lies in achievable fiber weight range)",
			s.ClaimedBound, firstUnrefuted)
		return
	}

	r.ParsevalOK = boolPtr(true)
	r.Status = statusVerified
}

// clearDenomInt scales a Cyclo element by positive integer d (assumed multiple of its denominators)
// and returns exact *big.Int coefficients.
func clearDenomInt(c Cyclo, d *big.Int) ([]*big.Int, error) {
	out := make([]*big.Int, len(c.Coeffs))
	dRat := new(big.Rat).SetInt(d)
	for i, coeff := range c.Coeffs {
		scaled := new(big.Rat).Mul(coeff, dRat)
		if !scaled.IsInt() {
			return nil, fmt.Errorf("internal error: denominator %s did not clear coeff[%d] = %s", d.String(), i, coeff.RatString())
		}
		out[i] = new(big.Int).Set(scaled.Num())
	}
	return out, nil
}
