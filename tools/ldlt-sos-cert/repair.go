package main

import (
	"bytes"
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"math/big"
	"os"
	"regexp"
	"slices"

	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
	"github.com/1-13rm0d/sublemma/tools/internal/strictjson"
)

func runRepair(args []string, stdin io.Reader, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("repair", flag.ContinueOnError)
	fs.SetOutput(stderr)
	path := fs.String("spec", "", "Repair specification file or - for stdin")
	format := fs.String("format", "json", "json or text")
	if fs.Parse(args) != nil {
		return 2
	}
	if fs.NArg() != 0 || *path == "" || (*format != "json" && *format != "text") {
		fmt.Fprintln(stderr, "usage: ldlt-sos-cert repair -spec FILE|- [-format json|text]")
		return 2
	}
	if *path != "-" {
		data, exists, err := safefile.ReadRegularBounded(*path, maxSpecBytes, "spec")
		if err == nil && !exists {
			err = os.ErrNotExist
		}
		if err != nil {
			fmt.Fprintln(stderr, "read spec:", err)
			return 2
		}
		stdin = bytes.NewReader(data)
	}
	input, err := decodeRepair(stdin)
	if err != nil {
		fmt.Fprintln(stderr, err)
		return 2
	}
	res, err := input.repair()
	if err != nil {
		fmt.Fprintln(stderr, err)
		return 2
	}
	if *format == "json" {
		err = json.NewEncoder(stdout).Encode(res)
	} else {
		_, err = fmt.Fprintf(stdout, "repair ok=%t status=%s precision_bits=%d residual_frob_sq=%s\n", res.OK, res.Status, res.Bits, res.Norm)
	}
	if err != nil {
		fmt.Fprintln(stderr, err)
		return 2
	}
	if !res.OK {
		return 1
	}
	return 0
}

const maxPrecision = 256

var repairNumber = regexp.MustCompile(`^-?(0|[1-9][0-9]*)(/[1-9][0-9]*|\.[0-9]+)?$`)

func parseRepairRat(s string) (*big.Rat, error) {
	if len(s) <= maxRatLen && s != "-0" && repairNumber.MatchString(s) {
		if x, ok := new(big.Rat).SetString(s); ok {
			return x, nil
		}
	}
	return nil, fmt.Errorf("invalid rational or decimal (maximum %d characters)", maxRatLen)
}

type matrix [][]*big.Rat
type pair struct{ i, j int }
type gramGroup struct {
	cells  []pair
	target *big.Rat
}
type repairInput struct {
	basis  [][]int
	groups map[string]*gramGroup
	q      matrix
	bits   int
	margin *big.Rat
}

func sumKey(a, b []int) string {
	sum := make([]int, len(a))
	for i := range a {
		sum[i] = a[i] + b[i]
	}
	return fmt.Sprint(sum)
}

func decodeRepair(r io.Reader) (*repairInput, error) {
	var s struct {
		Basis [][]int `json:"monomials"`
		Poly  []struct {
			Exp   []int  `json:"exp"`
			Coeff string `json:"coeff"`
		} `json:"poly"`
		Gram   [][]string `json:"approx_gram"`
		Bits   int        `json:"precision_bits"`
		Margin string     `json:"margin_delta"`
	}
	opts := strictjson.Options{MaxBytes: maxSpecBytes, DisallowUnknownFields: true, RejectNulls: true, RejectNullArrayElements: true}
	var raw json.RawMessage
	if err := strictjson.DecodeReader(r, &raw, opts); err != nil {
		return nil, err
	}
	if err := strictjson.DecodeBytes(raw, &s, opts); err != nil {
		return nil, err
	}
	var fields map[string]json.RawMessage
	if err := json.Unmarshal(raw, &fields); err != nil {
		return nil, err
	}
	for key := range fields {
		switch key {
		case "monomials", "poly", "approx_gram", "precision_bits", "margin_delta":
		default:
			return nil, fmt.Errorf("unexpected field %q", key)
		}
	}
	m := len(s.Basis)
	if fields["monomials"] == nil || fields["poly"] == nil || fields["approx_gram"] == nil || m < 1 || m > maxDim || len(s.Gram) != m || len(s.Poly) < 1 || len(s.Poly) > maxTerms || s.Bits < 0 || s.Bits > maxPrecision {
		return nil, fmt.Errorf("invalid repair dimensions, term count or precision")
	}
	in := &repairInput{s.Basis, make(map[string]*gramGroup), make(matrix, m), s.Bits, nil}
	if fields["margin_delta"] != nil {
		margin, err := parseRepairRat(s.Margin)
		if err != nil || margin.Sign() <= 0 {
			return nil, fmt.Errorf("expected positive margin_delta")
		}
		in.margin = margin
	}
	n := len(s.Basis[0])
	seen := make(map[string]bool)
	for i, b := range s.Basis {
		key := fmt.Sprint(b)
		if n < 1 || n > maxDim || len(b) != n || slices.Min(b) < 0 || slices.Max(b) > maxDeg || seen[key] || len(s.Gram[i]) != m {
			return nil, fmt.Errorf("invalid or duplicate monomial or wrong Gram width at row %d", i)
		}
		seen[key] = true
		in.q[i] = make([]*big.Rat, m)
		for j, str := range s.Gram[i] {
			x, err := parseRepairRat(str)
			if err != nil {
				return nil, err
			}
			if j < i && x.Cmp(in.q[j][i]) != 0 {
				return nil, fmt.Errorf("asymmetric approx_gram")
			}
			in.q[i][j] = x
		}
	}
	for i, a := range s.Basis {
		for j, b := range s.Basis {
			key := sumKey(a, b)
			if in.groups[key] == nil {
				in.groups[key] = new(gramGroup)
			}
			g := in.groups[key]
			g.cells = append(g.cells, pair{i, j})
		}
	}
	var terms []map[string]json.RawMessage
	if err := json.Unmarshal(fields["poly"], &terms); err != nil {
		return nil, err
	}
	for i, t := range s.Poly {
		keys := terms[i]
		g := in.groups[fmt.Sprint(t.Exp)]
		if len(keys) != 2 || keys["exp"] == nil || keys["coeff"] == nil || g == nil || g.target != nil {
			return nil, fmt.Errorf("invalid, unsupported or duplicate poly term %d", i)
		}
		x, err := parseRepairRat(t.Coeff)
		if err != nil {
			return nil, err
		}
		g.target = x
	}
	for _, g := range in.groups {
		if g.target == nil {
			g.target = rat(0)
		}
	}
	return in, nil
}

type squareTerm struct {
	Exp   []int    `json:"exp"`
	Coeff *big.Rat `json:"coeff"`
}
type weightedSquare struct {
	Weight *big.Rat     `json:"weight"`
	Terms  []squareTerm `json:"terms"`
}
type repairResult struct {
	OK     bool             `json:"ok"`
	Status string           `json:"status"`
	Bits   int              `json:"precision_bits"`
	Norm   string           `json:"residual_frob_sq,omitempty"`
	Gram   matrix           `json:"repaired_gram,omitempty"`
	Perm   []int            `json:"perm,omitempty"`
	L      matrix           `json:"l_matrix,omitempty"`
	D      []*big.Rat       `json:"diag,omitempty"`
	SOS    []weightedSquare `json:"sos_terms,omitzero"`
}

func (g *gramGroup) residual(q matrix) *big.Rat {
	r := new(big.Rat).Set(g.target)
	for _, c := range g.cells {
		r.Sub(r, q[c.i][c.j])
	}
	return r
}

func (in *repairInput) precision() (int, bool) {
	if in.margin == nil {
		return in.bits, true
	}
	norm := rat(0)
	for _, g := range in.groups {
		r := g.residual(in.q)
		norm.Add(norm, mul(r, r))
	}
	if norm.Cmp(mul(in.margin, in.margin)) >= 0 {
		return in.bits, false
	}
	if in.bits > 0 {
		return in.bits, true
	}
	// Compare squared quantities only on the nonnegative side of the root.
	gap := rat(2 * int64(len(in.q)))
	for b := 0; b <= maxPrecision; b++ {
		left := new(big.Rat).Sub(in.margin, gap)
		if left.Sign() >= 0 && norm.Cmp(mul(left, left)) <= 0 {
			return b, true
		}
		gap.Quo(gap, rat(2))
	}
	return 0, false
}

// Half-up is floor(scale*x + 1/2), including for negative ties.
func roundDyadic(x *big.Rat, scale *big.Int) *big.Rat {
	y := mul(x, new(big.Rat).SetInt(scale))
	y.Add(y, big.NewRat(1, 2))
	return new(big.Rat).SetFrac(new(big.Int).Div(y.Num(), y.Denom()), scale)
}

func (in *repairInput) repair() (repairResult, error) {
	bits, ok := in.precision()
	res := repairResult{Bits: bits, Status: "MARGIN_VIOLATION"}
	if !ok {
		return res, nil
	}
	rounded := bits > 0 || in.margin != nil
	m := len(in.q)
	scale := new(big.Int).Lsh(big.NewInt(1), uint(bits))
	halfStep := new(big.Rat).SetFrac(big.NewInt(1), new(big.Int).Lsh(scale, 1))
	q := make(matrix, m)
	for i, row := range in.q {
		q[i] = slices.Clone(row)
		if rounded {
			for j, x := range row[:i+1] {
				y := roundDyadic(x, scale)
				delta := new(big.Rat).Sub(y, x)
				if delta.Abs(delta).Cmp(halfStep) > 0 {
					return res, fmt.Errorf("rounding error exceeds half step")
				}
				q[i][j], q[j][i] = y, y
			}
		}
	}
	bound := new(big.Int).SetInt64(1)
	if rounded {
		for _, g := range in.groups {
			d := g.target.Denom()
			gcd := new(big.Int).GCD(nil, nil, bound, d)
			bound.Quo(bound, gcd).Mul(bound, d)
		}
		bound.Mul(bound, big.NewInt(int64(m))).Mul(bound, scale)
	}
	norm, entries := rat(0), rat(0)
	// Ordered pairs partition the matrix. Each group can be repaired in place.
	for _, g := range in.groups {
		r := g.residual(q)
		e := new(big.Rat).Quo(r, rat(int64(len(g.cells))))
		norm.Add(norm, mul(r, e))
		for _, c := range g.cells {
			old := q[c.i][c.j]
			x := new(big.Rat).Add(old, e)
			if rounded && x.Denom().Cmp(bound) > 0 {
				return res, fmt.Errorf("denominator bound exceeded")
			}
			q[c.i][c.j] = x
			diff := new(big.Rat).Sub(x, old)
			entries.Add(entries, mul(diff, diff))
		}
		if g.residual(q).Sign() != 0 {
			return res, fmt.Errorf("Gram identity failed")
		}
	}
	if entries.Cmp(norm) != 0 {
		return res, fmt.Errorf("repair norm mismatch")
	}
	res.Norm = norm.RatString()
	if in.margin != nil {
		delta := new(big.Rat).Sub(in.margin, mul(rat(int64(m)), halfStep))
		if delta.Sign() <= 0 || norm.Cmp(mul(delta, delta)) > 0 {
			return res, nil
		}
	}
	perm, l, d, status := repairLDLT(q)
	if status != "" {
		res.Status = status
		return res, nil
	}
	if !reconstructs(q, perm, l, d) {
		return res, fmt.Errorf("LDLT identity failed")
	}
	sos := make([]weightedSquare, 0, m)
	for k, w := range d {
		if w.Sign() == 0 {
			continue
		}
		sq := weightedSquare{Weight: w}
		for i := k; i < m; i++ {
			if l[i][k].Sign() != 0 {
				sq.Terms = append(sq.Terms, squareTerm{in.basis[perm[i]], l[i][k]})
			}
		}
		sos = append(sos, sq)
	}
	if !in.checkSquares(sos) {
		return res, fmt.Errorf("SOS expansion failed")
	}
	res.OK, res.Status = true, "PSD_CERTIFIED"
	res.Gram, res.Perm, res.L, res.D, res.SOS = q, perm, l, d, sos
	return res, nil
}

// Unlike the legacy witness routine, retain pivot order and a unit triangular L.
func repairLDLT(q matrix) ([]int, matrix, []*big.Rat, string) {
	m := len(q)
	perm, a, l, d := make([]int, m), make(matrix, m), make(matrix, m), zeros(m)
	for i, row := range q {
		perm[i] = i
		a[i] = slices.Clone(row) // Schur updates replace entries, never mutate shared values.
		l[i] = zeros(m)
		l[i][i] = rat(1)
	}
	for k := range m {
		p := k
		for i := k; i < m; i++ {
			if a[i][i].Sign() < 0 {
				return nil, nil, nil, "NEGATIVE_DIAGONAL_PIVOT"
			}
			if a[i][i].Cmp(a[p][p]) > 0 {
				p = i
			}
		}
		if a[p][p].Sign() == 0 {
			for _, row := range a[k:] {
				for _, x := range row[k:] {
					if x.Sign() != 0 {
						return nil, nil, nil, "NONZERO_OFFDIAG_WITH_ZERO_DIAG"
					}
				}
			}
			break
		}
		if p != k {
			perm[k], perm[p] = perm[p], perm[k]
			a[k], a[p] = a[p], a[k]
			for _, row := range a {
				row[k], row[p] = row[p], row[k]
			}
			for j := 0; j < k; j++ {
				l[k][j], l[p][j] = l[p][j], l[k][j]
			}
		}
		d[k] = a[k][k]
		for i := k + 1; i < m; i++ {
			l[i][k].Quo(a[i][k], d[k])
			// a[i][k] = L[i][k] * d[k]. Mirror the lower triangle.
			if a[i][k].Sign() == 0 {
				continue
			}
			for j := k + 1; j <= i; j++ {
				if l[j][k].Sign() == 0 {
					continue
				}
				x := new(big.Rat).Sub(a[i][j], mul(a[i][k], l[j][k]))
				a[i][j], a[j][i] = x, x
			}
		}
		for i := k; i < m; i++ {
			a[i][k], a[k][i] = rat(0), rat(0)
		}
	}
	return perm, l, d, ""
}

func reconstructs(q matrix, perm []int, l matrix, d []*big.Rat) bool {
	for i, u := range perm {
		row := zeros(len(d))
		for k, w := range d {
			if w.Sign() < 0 {
				return false
			}
			if w.Sign() == 0 || l[i][k].Sign() == 0 {
				continue
			}
			wx := mul(w, l[i][k])
			for j := range l {
				if l[j][k].Sign() != 0 {
					row[j].Add(row[j], mul(wx, l[j][k]))
				}
			}
		}
		for j, v := range perm {
			if row[j].Cmp(q[u][v]) != 0 {
				return false
			}
		}
	}
	return true
}

func (in *repairInput) checkSquares(sos []weightedSquare) bool {
	remaining := make(map[string]*big.Rat, len(in.groups))
	for key, g := range in.groups {
		remaining[key] = new(big.Rat).Set(g.target)
	}
	for _, sq := range sos {
		if sq.Weight.Sign() <= 0 {
			return false
		}
		for _, x := range sq.Terms {
			wx := mul(sq.Weight, x.Coeff)
			for _, y := range sq.Terms {
				r := remaining[sumKey(x.Exp, y.Exp)]
				if r == nil {
					return false
				}
				r.Sub(r, mul(wx, y.Coeff))
			}
		}
	}
	for _, r := range remaining {
		if r.Sign() != 0 {
			return false
		}
	}
	return true
}
