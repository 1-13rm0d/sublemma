package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"math/big"
	"os"
	"path/filepath"
	"reflect"
	"runtime"
	"slices"
	"strings"
	"testing"
)

func invoke(input string, flags ...string) (int, string, string) {
	var stdout, stderr bytes.Buffer
	args := append([]string{"-spec", "-"}, flags...)
	code := run(args, strings.NewReader(input), &stdout, &stderr)
	return code, stdout.String(), stderr.String()
}

func check(t *testing.T, input string) result {
	t.Helper()
	code, stdout, stderr := invoke(input)
	if code != 0 || stderr != "" {
		t.Fatalf("exit %d, stderr %q", code, stderr)
	}
	var r result
	if err := json.Unmarshal([]byte(stdout), &r); err != nil {
		t.Fatal(err)
	}
	return r
}

// Laplace expansion serves as an independent small-matrix determinant oracle.
func cofactor(a matrix) *big.Rat {
	if len(a) == 1 {
		return new(big.Rat).Set(a[0][0])
	}
	sum := new(big.Rat)
	for j, x := range a[0] {
		minor := make(matrix, len(a)-1)
		for i, row := range a[1:] {
			minor[i] = append(slices.Clone(row[:j]), row[j+1:]...)
		}
		product := new(big.Rat).Mul(x, cofactor(minor))
		if j%2 != 0 {
			product.Neg(product)
		}
		sum.Add(sum, product)
	}
	return sum
}

func TestBareissAgainstCofactors(t *testing.T) {
	for n := 1; n <= 6; n++ {
		t.Run(fmt.Sprint(n), func(t *testing.T) {
			for seed := 0; seed <= 9; seed++ {
				cells := make([][]int, n)
				for i := range n {
					cells[i] = make([]int, n)
					for j := range n {
						cells[i][j] = (3*i*j+2*i*i+j*j+seed*i+seed*j*j)%13 - 6
					}
				}
				raw, err := json.Marshal(cells)
				if err != nil {
					t.Fatal(err)
				}
				input := fmt.Sprintf(`{"mode":"det","matrix":%s}`, raw)
				r := check(t, input)
				a := parseSpec([]byte(input)).a
				if want := cofactor(a).RatString(); r.Determinant != want ||
					r.Certificate == nil || r.Certificate.Method != "bareiss" {
					t.Fatalf("seed %d: got %+v, want det %s", seed, r, want)
				}
				if r.Status == "singular" && !validKernel(a, r.NullVector) {
					t.Fatalf("seed %d: invalid kernel %v", seed, r.NullVector)
				}
			}
		})
	}
}

func validKernel(a matrix, values []string) bool {
	if len(values) != a.cols() {
		return false
	}
	vector := make([]*big.Rat, len(values))
	nonzero := false
	for i, text := range values {
		var ok bool
		vector[i], ok = new(big.Rat).SetString(text)
		if !ok {
			return false
		}
		nonzero = nonzero || vector[i].Sign() != 0
	}
	for _, row := range a {
		sum := new(big.Rat)
		for j, q := range row {
			sum.Add(sum, new(big.Rat).Mul(q, vector[j]))
		}
		if sum.Sign() != 0 {
			return false
		}
	}
	return nonzero
}

func TestRationalPivotCertificate(t *testing.T) {
	const input = `{"mode":"det","matrix":[[0,"1/2"],["2/3",1]]}`
	r := check(t, input)
	if r.Determinant != "-1/3" || r.Status != "nonsingular" || r.Certificate.Method != "gaussian" {
		t.Fatalf("got %+v", r)
	}
	// In this zero-diagonal example there is exactly one swap and no
	// subtraction. Both pivots can be read directly from the permuted input.
	accept := func(c detCertificate) bool {
		if c.SwapSign != -1 || !reflect.DeepEqual(c.Pivots, []pivot{{0, 1, "2/3"}, {1, 1, "1/2"}}) {
			return false
		}
		product := new(big.Rat).SetInt64(int64(c.SwapSign))
		for _, p := range c.Pivots {
			q, ok := new(big.Rat).SetString(p.Value)
			if !ok {
				return false
			}
			product.Mul(product, q)
		}
		return product.RatString() == r.Determinant
	}
	if !accept(*r.Certificate) {
		t.Fatal("valid certificate rejected")
	}
	mutated := *r.Certificate
	mutated.SwapSign = 1
	if accept(mutated) {
		t.Fatal("mutated swap sign accepted")
	}
	mutated.SwapSign = -1
	mutated.Pivots = slices.Clone(mutated.Pivots)
	mutated.Pivots[0].Value = "-2/3"
	if accept(mutated) {
		t.Fatal("mutated pivot value accepted")
	}
}

func TestKernelAndFullColumnRank(t *testing.T) {
	input := `{"mode":"det","matrix":[[1,"1/2"],[2,1]]}`
	r := check(t, input)
	a := parseSpec([]byte(input)).a
	if r.Status != "singular" || r.Determinant != "0" || !validKernel(a, r.NullVector) ||
		!slices.Equal(r.NullVector, []string{"-1/2", "1"}) {
		t.Fatalf("invalid or noncanonical kernel: %+v", r)
	}
	r.NullVector[0] = "1/2"
	if validKernel(a, r.NullVector) || validKernel(a, []string{"0", "0"}) {
		t.Fatal("invalid witness accepted")
	}
	input = `{"mode":"nullvec","matrix":[[0,1,2],[0,0,0]]}`
	r = check(t, input)
	if r.Rank == nil || *r.Rank != 1 || !slices.Equal(r.NullVector, []string{"1", "0", "0"}) ||
		!validKernel(parseSpec([]byte(input)).a, r.NullVector) {
		t.Fatalf("unexpected wide-matrix result %+v", r)
	}
	input = `{"mode":"nullvec","matrix":[[0,1],[0,2],[3,4]]}`
	r = check(t, input)
	if r.Status != "nonsingular" || r.Rank == nil || *r.Rank != 2 || r.Minor == nil ||
		r.Minor.Determinant != "6" || !slices.Equal(r.Minor.Rows, []int{2, 1}) {
		t.Fatalf("unexpected full-rank result %+v", r)
	}
	a = parseSpec([]byte(input)).a
	minor := make(matrix, len(r.Minor.Rows))
	for i, row := range r.Minor.Rows {
		minor[i] = a[row]
		if !slices.Equal(rationalStrings(a[row]), r.Minor.Matrix[i]) {
			t.Fatalf("minor row %d differs from source", i)
		}
	}
	if got := cofactor(minor).RatString(); got != r.Minor.Determinant {
		t.Fatalf("minor det %s instead of %s", r.Minor.Determinant, got)
	}
}

const mixedDiscSpec = `{
 "mode":"matrix_identity","relation":"=",
 "matrices":{"A":[[1,0],[0,0]],"B":[[0,0],[0,1]]},
 "lhs":{"op":"*","args":[{"op":"scalar","value":"1/2"},{"op":"det","args":[{"op":"+","args":[{"op":"matrix","name":"A"},{"op":"matrix","name":"B"}]}]}]},
 "rhs":{"op":"-","args":[{"op":"pow","exponent":2,"args":[{"op":"det","args":[{"op":"+","args":[{"op":"matrix","name":"A"},{"op":"matrix","name":"B"}]}]}]},{"op":"*","args":[{"op":"scalar","value":4},{"op":"*","args":[{"op":"det","args":[{"op":"matrix","name":"A"}]},{"op":"det","args":[{"op":"matrix","name":"B"}]}]}]}]}
}`

func TestMatrixIdentity(t *testing.T) {
	r := check(t, mixedDiscSpec)
	if r.Status != "refuted" || r.LHS != "1/2" || r.RHS != "1" {
		t.Fatalf("mixed discriminant result %+v", r)
	}
	input := `{"mode":"matrix_identity","matrices":{"A":[[1,2],[3,4]],"I":[[1,0],[0,1]]},
		"lhs":{"op":"*","args":[{"op":"matrix","name":"A"},{"op":"inv","args":[{"op":"matrix","name":"A"}]}]},
		"rhs":{"op":"matrix","name":"I"},"relation":"="}`
	r = check(t, input)
	if r.Status != "proved" || !reflect.DeepEqual(r.LHS, r.RHS) {
		t.Fatalf("matrix inverse identity result %+v", r)
	}
	input = strings.Replace(input, "[3,4]", "[2,4]", 1)
	if code, out, err := invoke(input); code != 1 || out != "" || !strings.Contains(err, "inverse of a singular matrix") {
		t.Fatalf("singular inverse: exit %d, stdout %q, stderr %q", code, out, err)
	}
	input = `{"mode":"matrix_identity","matrices":{"R":[[1,2,3]],"C":[[2],[4],[6]]},
		"lhs":{"op":"trace","args":[{"op":"*","args":[{"op":"transpose","args":[{"op":"matrix","name":"R"}]},{"op":"matrix","name":"R"}]}]},
		"rhs":{"op":"trace","args":[{"op":"*","args":[{"op":"scale","args":[{"op":"scalar","value":"1/2"},{"op":"matrix","name":"C"}]},{"op":"matrix","name":"R"}]}]},
		"relation":"<="}`
	r = check(t, input)
	if r.Status != "proved" || r.LHS != "14" || r.RHS != "14" {
		t.Fatalf("rectangular expression result %+v", r)
	}
}

func TestPolynomialIdentity(t *testing.T) {
	const input = `{"mode":"poly_identity","variables":["x","y"],
	  "lhs":[{"powers":[3,0],"coeff":1},{"powers":[2,1],"coeff":3},{"powers":[1,2],"coeff":3},{"powers":[0,3],"coeff":1},{"powers":[3,0],"coeff":-1},{"powers":[0,3],"coeff":-1}],
	  "rhs":[{"powers":[1,2],"coeff":"-3/-1"},{"powers":[2,1],"coeff":"6/2"}]}`
	r := check(t, input)
	if r.Status != "equal" || !reflect.DeepEqual(r.LHS, r.RHS) {
		t.Fatalf("polynomial identity result %+v", r)
	}
	r = check(t, strings.Replace(input, "6/2", "4/2", 1))
	if r.Status != "unequal" || r.Point == nil || len(*r.Point) != 2 {
		t.Fatalf("no polynomial counterexample: %+v", r)
	}
	x, y := (*r.Point)[0], (*r.Point)[1]
	if x*x*y == 0 || r.LHSAtPoint != fmt.Sprint(3*x*x*y+3*x*y*y) || r.RHSAtPoint != fmt.Sprint(2*x*x*y+3*x*y*y) {
		t.Fatalf("bad witness %+v", r)
	}
	r = check(t, `{"mode":"poly_identity","variables":["x"],"lhs":[{"powers":[3],"coeff":1},{"powers":[1],"coeff":-1}],"rhs":[]}`)
	if r.Point == nil || !slices.Equal(*r.Point, []int{2}) || r.LHSAtPoint != "6" || r.RHSAtPoint != "0" {
		t.Fatalf("bounded witness search result %+v", r)
	}
	r = check(t, `{"mode":"poly_identity","variables":[],"lhs":[{"powers":[],"coeff":"1/2"}],"rhs":[]}`)
	if r.Point == nil || len(*r.Point) != 0 || r.LHSAtPoint != "1/2" {
		t.Fatalf("constant polynomial result %+v", r)
	}
}

func TestRejectedSpecs(t *testing.T) {
	for _, test := range []struct {
		input, message string
		code           int
	}{
		{`{"mode":"det","matrix":[["1/0"]]}`, "zero denominator", 2},
		{`{"mode":"det","matrix":[["0/-00"]]}`, "zero denominator", 2},
		{`{"mode":"det","matrix":[[1,2]]}`, "square", 2},
		{`{"mode":"det","matrix":[[1],[2,3]]}`, "rectangular", 2},
		{`{"mode":"det","matrix":[[1.0]]}`, "integers", 2},
		{`{"mode":"det","matrix":[[1e3]]}`, "integers", 2},
		{`{"mode":"det","matrix":[[null]]}`, "expected an integer", 2},
		{`{"mode":"det","matrix":[[1]],"max_bits":null}`, "null field", 2},
		{`{"mode":"det","matrix":[[1]],"Mode":"det"}`, "unknown field", 2},
		{`{"mode":"det","matrix":[[1]],"\u006datrix":[[2]]}`, "duplicate JSON key", 2},
		{`{"mode":"poly_identity","variables":["x"],"lhs":[{"powers":[0],"coeff":1,"coeff":2}],"rhs":[]}`, "duplicate JSON key", 2},
		{`{"mode":"det","matrix":[[1]]} []`, "single JSON value", 2},
		{`{"mode":"det","matrix":[[8]],"max_bits":3}`, "budget_exceeded: max_bits", 1},
		{`{"mode":"det","matrix":[["2/4"]],"max_bits":2}`, "budget_exceeded: max_bits", 1},
		{`{"mode":"det","matrix":[[3,0],[0,3]],"max_bits":2}`, "budget_exceeded: max_bits", 1},
		{`{"mode":"det","matrix":[[1,0],[0,1]],"max_dim":1}`, "budget_exceeded: max_dim", 1},
		{`{"mode":"poly_identity","max_terms":1,"variables":["x"],"lhs":[{"powers":[0],"coeff":1},{"powers":[1],"coeff":1}],"rhs":[]}`, "budget_exceeded: max_terms", 1},
		{`{"mode":"matrix_identity","matrices":{"R":[[1,2]]},"lhs":{"op":"inv","args":[{"op":"matrix","name":"R"}]},"rhs":{"op":"matrix","name":"R"},"relation":"="}`, "square", 2},
	} {
		t.Run(test.message+test.input, func(t *testing.T) {
			code, out, err := invoke(test.input)
			if code != test.code || out != "" || !strings.Contains(err, test.message) {
				t.Fatalf("exit %d, stdout %q, stderr %q", code, out, err)
			}
		})
	}
}

func TestOutputAndSafePublication(t *testing.T) {
	dir := t.TempDir()
	// On systems where the temporary base is reached through a system symlink,
	// use its real name for the positive controls.
	dir, err := filepath.EvalSymlinks(dir)
	if err != nil {
		t.Fatal(err)
	}
	input := filepath.Join(dir, "in.json")
	const content = `{"mode":"det","matrix":[[2]]}`
	if err := os.WriteFile(input, []byte(content), 0600); err != nil {
		t.Fatal(err)
	}
	target := filepath.Join(dir, "out.lean")
	link := filepath.Join(dir, "symlink.lean")
	parentAlias := filepath.Join(dir, "alias")
	hard := filepath.Join(dir, "hard.lean")
	other := filepath.Join(dir, "other")
	if err := os.WriteFile(other, []byte("unchanged"), 0600); err != nil {
		t.Fatal(err)
	}
	for _, err := range []error{os.Symlink(other, link), os.Symlink(dir, parentAlias), os.Link(other, hard)} {
		if err != nil {
			t.Fatal(err)
		}
	}
	call := func(path string, extra ...string) (int, string, string) {
		var out, stderr bytes.Buffer
		args := append([]string{"-spec", input, "-format", "markdown", "-emit", path}, extra...)
		code := run(args, nil, &out, &stderr)
		return code, out.String(), stderr.String()
	}
	for _, path := range []string{input, link, hard, filepath.Join(parentAlias, "out.lean"), filepath.Join(dir, "missing", "out.lean")} {
		if code, out, err := call(path, "-force"); code != 1 || out != "" || err == "" {
			t.Fatalf("unsafe output %s: exit %d, %q, %q", path, code, out, err)
		}
	}
	if runtime.GOOS != "linux" && strings.HasPrefix(runtime.Version(), "go1.24") {
		if code, _, err := call(target); code != 1 || !strings.Contains(err, "requires Go 1.25") {
			t.Fatalf("platform refusal: exit %d, %q", code, err)
		}
		return
	}
	code, stdout, stderr := call(target)
	if code != 0 || !strings.HasPrefix(stdout, "# Exact algebra") || strings.Contains(stdout, "import Mathlib") || stderr != "" {
		t.Fatalf("markdown output separation: exit %d, %q, %q", code, stdout, stderr)
	}
	lean, err := os.ReadFile(target)
	if err != nil || !bytes.Contains(lean, []byte("theorem exact_algebra")) {
		t.Fatalf("missing certificate: %v, %q", err, lean)
	}
	if code, _, _ := call(target); code != 1 {
		t.Fatalf("existing output without -force: exit %d", code)
	}
	if code, _, err := call(target, "-force"); code != 0 {
		t.Fatalf("valid force replacement: exit %d, %q", code, err)
	}
	lean, err = os.ReadFile(target)
	if err != nil || !bytes.Contains(lean, []byte("theorem exact_algebra")) {
		t.Fatalf("missing certificate after force: %v, %q", err, lean)
	}
	for path, want := range map[string]string{other: "unchanged", input: content} {
		got, err := os.ReadFile(path)
		if err != nil || string(got) != want {
			t.Fatalf("changed %s: %q %v", path, got, err)
		}
	}
	f, err := os.Open(input)
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	var out, errors bytes.Buffer
	if code := run([]string{"-spec", "-", "-emit", input, "-force"}, f, &out, &errors); code != 1 ||
		!strings.Contains(errors.String(), "aliases input") {
		t.Fatalf("redirected stdin alias: exit %d, %q", code, errors.String())
	}
}

func TestLeanSourceDeterministic(t *testing.T) {
	code, a, err := invoke(mixedDiscSpec, "-format", "lean")
	code2, b, err2 := invoke(mixedDiscSpec, "-format", "lean")
	if code != 0 || code2 != 0 || a != b || err != "" || err2 != "" || !strings.Contains(a, "theorem exact_algebra") ||
		!strings.Contains(a, "Matrix.det_fin_two") || strings.Contains(a, "sorry") || strings.Contains(a, "admit") ||
		strings.Contains(a, "native_decide") || strings.Contains(a, "axiom") {
		t.Fatalf("invalid Lean source: %d, %d, %q, %q\n%s", code, code2, err, err2, a)
	}
}

func TestFlagAndInputLimits(t *testing.T) {
	const spec = `{"mode":"det","matrix":[[1]]}`
	for _, flags := range [][]string{
		{"-format", "xml"}, {"-wrapper", "desk"}, {"-force"}, {"-emit", ""},
		{"-max-bytes", "0"}, {"-max-bytes", "-1"}, {"unused"},
	} {
		if code, out, err := invoke(spec, flags...); code != 2 || out != "" || err == "" {
			t.Fatalf("flags %v: exit %d, %q, %q", flags, code, out, err)
		}
	}
	if code, _, err := invoke(spec, "-max-bytes", fmt.Sprint(len(spec))); code != 0 || err != "" {
		t.Fatalf("input exactly at byte limit: exit %d, %q", code, err)
	}
	if code, out, err := invoke(spec, "-max-bytes", fmt.Sprint(len(spec)-1)); code != 1 ||
		out != "" || !strings.Contains(err, "budget_exceeded: max-bytes") {
		t.Fatalf("input over byte limit: exit %d, %q, %q", code, out, err)
	}
}
