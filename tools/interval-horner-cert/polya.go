package main

import (
	"encoding/json"
	"math"
	"math/big"
)

const (
	maxPolyaVars      = 6
	maxPolyaDegree    = 16
	maxPolyaElevation = 64
	maxPolyaMonomials = 4096
	maxPolyaRatBits   = 4096
)

type PolyaTerm struct {
	Exps  []int  `json:"exps"`
	Coeff string `json:"coeff"`
}
type PolyaResult struct {
	L                     string      `json:"l,omitempty"`
	Threshold             string      `json:"threshold,omitempty"`
	RecommendedN          json.Number `json:"recommended_n,omitempty"`
	ElevationN            *int        `json:"elevation_n,omitempty"`
	ElevatedTerms         []PolyaTerm `json:"elevated_terms,omitempty"`
	MinElevatedCoeff      string      `json:"min_elevated_coeff,omitempty"`
	BernsteinCoeffs       []string    `json:"bernstein_coeffs,omitempty"`
	BernsteinErrExact     string      `json:"bernstein_err_exact,omitempty"`
	BernsteinErrSimple    string      `json:"bernstein_err_simple,omitempty"`
	MaxBernsteinGridError string      `json:"max_bernstein_grid_error,omitempty"`
}
type exponent [maxPolyaVars]int
type form map[exponent]*big.Rat

func binom(n, j int) *big.Rat { return new(big.Rat).SetInt(new(big.Int).Binomial(int64(n), int64(j))) }

// Enumerate the complete homogeneous basis, including absent (zero) terms.
func basis(n, d int) []exponent {
	require(binom(d+n-1, n-1).Cmp(integer(maxPolyaMonomials)) <= 0, "monomial cap exceeded")
	var out []exponent
	var visit func(exponent, int, int)
	visit = func(a exponent, i, left int) {
		if i == n-1 {
			a[i] = left
			out = append(out, a)
			return
		}
		for j := 0; j <= left; j++ {
			a[i] = j
			visit(a, i+1, left-j)
		}
	}
	visit(exponent{}, 0, d)
	return out
}

func readForm(ts []PolyaTerm, n, d int) form {
	require(len(ts) > 0 && len(ts) <= maxPolyaMonomials, "invalid term count")
	f := form{}
	for _, t := range ts {
		require(len(t.Exps) == n, "wrong exponent arity")
		var a exponent
		total := 0
		for i, e := range t.Exps {
			require(e >= 0 && e <= d, "exponent outside degree")
			a[i] = e
			total += e
		}
		require(total == d && f[a] == nil, "nonhomogeneous or duplicate term")
		f[a] = rational(t.Coeff)
	}
	return f
}

func (f form) get(a exponent) *big.Rat {
	if v := f[a]; v != nil {
		return v
	}
	return integer(0)
}

func original(s Spec, n, d int) form {
	if s.Coeffs == nil {
		return readForm(s.PolyaTerms, n, d)
	}
	require(n == 2 && len(s.Coeffs) == d+1 && s.PolyaTerms == nil, "invalid univariate input")
	f := form{}
	for i, raw := range s.Coeffs {
		c := rational(raw)
		for j := i; j <= d; j++ {
			a := exponent{j, d - j}
			f[a] = plus(f.get(a), times(c, binom(d-i, j-i)))
		}
	}
	return f
}

func norm(f form, d int) *big.Rat {
	l := integer(0)
	for a, c := range f {
		v := absRat(c)
		left := d
		for _, i := range a {
			v = quotient(v, binom(left, i))
			left -= i
		}
		if v.Cmp(l) > 0 {
			l = v
		}
	}
	return l
}

func threshold(lambda string, l *big.Rat, d, limit int, res *CertResult) int {
	x := rational(lambda)
	require(x.Sign() > 0, "lambda must be positive")
	t := minus(quotient(times(integer(d*(d-1)), l), times(integer(2), x)), integer(d))
	r := floorDiv(t.Num(), t.Denom())
	r.Add(r, big.NewInt(1))
	if r.Sign() < 0 {
		r.SetInt64(0)
	}
	res.Threshold = t.RatString()
	res.RecommendedN = json.Number(r.String())
	if r.IsInt64() && r.Sign() >= 0 && r.Int64() <= math.MaxInt && r.Int64() <= int64(limit) {
		return int(r.Int64())
	}
	return 0
}

// Search scatters each coefficient to its n successors.
func elevate(f form, n, d int) form {
	g := form{}
	for _, a := range basis(n, d) {
		c := f.get(a)
		for i := 0; i < n; i++ {
			b := a
			b[i]++
			g[b] = plus(g.get(b), c)
		}
	}
	return g
}

// Replay gathers the predecessors of each required monomial independently.
func replayForm(f form, n, d, N int, claims []PolyaTerm) form {
	g := readForm(claims, n, d+N)
	for k := d + 1; k <= d+N; k++ {
		next := form{}
		for _, a := range basis(n, k) {
			c := integer(0)
			for i := 0; i < n; i++ {
				if a[i] > 0 {
					b := a
					b[i]--
					c = plus(c, f.get(b))
				}
			}
			next[a] = c
		}
		f = next
	}
	keys := basis(n, d+N)
	require(len(keys) == len(g), "missing elevated coefficient")
	for _, a := range keys {
		require(g[a] != nil && g[a].Cmp(f.get(a)) == 0, "elevated coefficient mismatch")
	}
	return g
}

func gridWitness(f, g form, d, k int, l *big.Rat, claims []string, res *CertResult) {
	require(claims == nil || len(claims) == k+1, "wrong Bernstein length")
	falling := integer(1)
	for i := 0; i < d; i++ {
		falling = times(falling, integer(k-i))
	}
	kd := power(integer(k), d)
	exact := quotient(times(times(integer(2), l), minus(kd, falling)), kd)
	simple := quotient(times(integer(d*(d-1)), l), integer(max(k, 1)))
	require(exact.Cmp(simple) <= 0, "invalid error bound")
	worst := integer(0)
	for j := 0; j <= k; j++ {
		b := rational(res.BernsteinCoeffs[j])
		require(times(b, binom(k, j)).Cmp(g[exponent{j, k - j}]) == 0, "invalid generated Bernstein coefficient")
		if claims != nil {
			require(rational(claims[j]).Cmp(b) == 0, "Bernstein coefficient mismatch")
		}
		v := integer(0)
		for i := 0; i <= d; i++ {
			mon := times(power(integer(j), i), power(integer(k-j), d-i))
			v = plus(v, times(f.get(exponent{i, d - i}), mon))
		}
		delta := absRat(minus(b, quotient(v, kd)))
		require(delta.Cmp(exact) <= 0, "grid error exceeds bound")
		if delta.Cmp(worst) > 0 {
			worst = delta
		}
	}
	res.BernsteinErrExact = exact.RatString()
	res.BernsteinErrSimple = simple.RatString()
	res.MaxBernsteinGridError = worst.RatString()
}

func verifyPolya(s Spec, res *CertResult) {
	n := s.PolyaNumVars
	require(n >= 1 && n <= maxPolyaVars && s.PolyaDegree != nil, "invalid dimension or missing degree")
	d := bounded(s.PolyaDegree, 0, 0, maxPolyaDegree)
	require(n == 2 || s.PolyaBernsteinCoeffs == nil, "Bernstein requires two variables")
	require(s.PolyaElevationN == nil || s.PolyaMaxElevation == nil, "ambiguous elevation")
	basis(n, d)
	f := original(s, n, d)
	l := norm(f, d)
	res.L = l.RatString()
	res.Degree = &d
	limit := bounded(s.PolyaMaxElevation, maxPolyaElevation, 0, maxPolyaElevation)
	start := 0
	if s.PolyaLambda != nil {
		start = threshold(*s.PolyaLambda, l, d, limit, res)
	}
	if s.PolyaElevationN != nil {
		limit = bounded(s.PolyaElevationN, 0, 0, maxPolyaElevation)
		start = limit
	}
	g := f
	for N := 0; ; N++ {
		keys := basis(n, d+N)
		if N > 0 {
			g = elevate(g, n, d+N-1)
		}
		if N < start {
			continue
		}
		minimum := g.get(keys[0])
		for _, a := range keys {
			if v := g.get(a); v.Cmp(minimum) < 0 {
				minimum = v
			}
		}
		if !accepts(minimum, s.Relation) && N < limit {
			continue
		}
		res.ElevationN = &N
		res.MinElevatedCoeff = minimum.RatString()
		for _, a := range keys {
			res.ElevatedTerms = append(res.ElevatedTerms, PolyaTerm{a[:n], g.get(a).RatString()})
		}
		if n == 2 {
			k := d + N
			for j := 0; j <= k; j++ {
				b := quotient(g.get(exponent{j, k - j}), binom(k, j))
				res.BernsteinCoeffs = append(res.BernsteinCoeffs, b.RatString())
			}
		}
		verified := replayForm(f, n, d, N, res.ElevatedTerms)
		if s.PolyaElevatedTerms != nil {
			claimed := readForm(s.PolyaElevatedTerms, n, d+N)
			require(len(claimed) == len(verified), "wrong elevated term count")
			for a, c := range verified {
				require(claimed[a] != nil && claimed[a].Cmp(c) == 0, "claimed coefficient mismatch")
			}
		}
		if n == 2 {
			gridWitness(f, verified, d, d+N, l, s.PolyaBernsteinCoeffs, res)
		}
		for _, c := range verified {
			if !accepts(c, s.Relation) {
				res.Reason = "elevated coefficient fails positivity"
				return
			}
		}
		res.OK = true
		return
	}
}
