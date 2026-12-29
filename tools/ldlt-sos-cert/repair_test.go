package main

import (
	"bytes"
	"encoding/json"
	"math/big"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

const quartic = `{"monomials":[[2,0],[1,1],[0,2]],
"poly":[{"exp":[4,0],"coeff":"2"},{"exp":[2,2],"coeff":"13/4"},{"exp":[0,4],"coeff":"4"}],
"approx_gram":[["2","0","0"],["0","3","0"],["0","0","4"]],"margin_delta":"1/2"}`
const singular = `{"monomials":[[0],[1]],"poly":[{"exp":[2],"coeff":"1"}],"approx_gram":[["0","0"],["0","1"]]}`

func repairCLI(t *testing.T, code int, src string, args ...string) string {
	t.Helper()
	var out, stderr bytes.Buffer
	got := run(append([]string{"repair"}, args...), strings.NewReader(src), &out, &stderr)
	if got != code || (code == 2 && (out.Len() != 0 || stderr.Len() == 0)) || (code != 2 && stderr.Len() != 0) {
		t.Fatalf("exit %d, want %d for %s: %s %s", got, code, src, out.String(), stderr.String())
	}
	return out.String()
}

func TestRepairQuartic(t *testing.T) {
	// The residual has norm 1/4. 6/(1/2-1/4)=24, so 5 bits suffice.
	noisy := strings.Replace(quartic, `[["2"`, `[["2.01"`, 1)
	for _, tc := range []struct {
		src  string
		bits int
	}{
		{quartic, 5}, {strings.Replace(quartic, `"margin_delta"`, `"precision_bits":0,"margin_delta"`, 1), 5},
		{strings.Replace(noisy, `"margin_delta":"1/2"`, `"precision_bits":4`, 1), 4},
	} {
		out := repairCLI(t, 0, tc.src, "-spec", "-", "-format", "json")
		var r repairResult
		if err := json.Unmarshal([]byte(out), &r); err != nil {
			t.Fatal(err)
		}
		if !r.OK || r.Status != "PSD_CERTIFIED" || r.Bits != tc.bits || r.Norm != "1/48" || !slices.Equal(r.Perm, []int{2, 1, 0}) || len(r.SOS) != 3 {
			t.Fatal(out)
		}
		// Three ordered pairs share the x²y² correction equally.
		want := [][]string{{"2", "0", "1/12"}, {"0", "37/12", "0"}, {"1/12", "0", "4"}}
		for i, row := range want {
			for j, str := range row {
				x := r.Gram[i][j]
				if x.RatString() != str || x.Denom().Cmp(big.NewInt(3*4<<tc.bits)) > 0 {
					t.Fatal(out)
				}
				sum := rat(0)
				for k, w := range r.D {
					sum.Add(sum, mul(w, mul(r.L[i][k], r.L[j][k])))
				}
				if sum.Cmp(r.Gram[r.Perm[i]][r.Perm[j]]) != 0 {
					t.Fatal(out)
				}
			}
		}
		coeff := zeros(5)
		for _, sq := range r.SOS {
			for _, a := range sq.Terms {
				for _, b := range sq.Terms {
					k := a.Exp[0] + b.Exp[0]
					if k+a.Exp[1]+b.Exp[1] != 4 {
						t.Fatal(out)
					}
					coeff[k].Add(coeff[k], mul(sq.Weight, mul(a.Coeff, b.Coeff)))
				}
			}
		}
		for k, want := range []string{"4", "0", "13/4", "0", "2"} {
			if coeff[k].RatString() != want {
				t.Fatal(out)
			}
		}
	}
}

func TestRepairPivot(t *testing.T) {
	path := filepath.Join(t.TempDir(), "input")
	if err := os.WriteFile(path, []byte(singular), 0600); err != nil {
		t.Fatal(err)
	}
	out := repairCLI(t, 0, "", "-spec", path)
	for _, field := range []string{`"perm":[1,0]`, `"diag":["1","0"]`, `"sos_terms":[{"weight":"1","terms":[{"exp":[1],"coeff":"1"}]}]`} {
		if !strings.Contains(out, field) {
			t.Fatal(out)
		}
	}
	if !strings.Contains(repairCLI(t, 0, singular, "-spec", "-", "-format", "text"), "ok=true status=PSD_CERTIFIED") {
		t.Fatal("text summary")
	}
	repairCLI(t, 2, "", "-spec", path+".missing")
	// The second pivot must move the already computed column of L.
	q := matrix{{rat(5), rat(1), rat(2)}, {rat(1), rat(1), rat(0)}, {rat(2), rat(0), rat(4)}}
	p, l, d, status := repairLDLT(q)
	if status != "" || !slices.Equal(p, []int{0, 2, 1}) || !reconstructs(q, p, l, d) {
		t.Fatal(p, l, d, status)
	}
	l[1][0] = rat(0)
	if reconstructs(q, p, l, d) {
		t.Fatal("accepted altered L")
	}
}

func TestRepairPrecision(t *testing.T) {
	const scalar = `{"monomials":[[0]],"poly":[{"exp":[0],"coeff":"1/3"}],"approx_gram":[["1/3"]]`
	for _, tc := range []struct{ extra, norm string }{
		{"", "0"}, {`,"margin_delta":"2"`, "1/9"}, {`,"precision_bits":1`, "1/36"},
	} {
		out := repairCLI(t, 0, scalar+tc.extra+"}", "-spec", "-")
		if !strings.Contains(out, `"residual_frob_sq":"`+tc.norm+`"`) {
			t.Fatal(out)
		}
	}
	for _, x := range []string{"-1/4", "1/4"} {
		v, _ := parseRepairRat(x)
		if roundDyadic(v, big.NewInt(2)).Cmp(new(big.Rat).Add(v, big.NewRat(1, 4))) != 0 {
			t.Fatal(x)
		}
	}
}

func TestRepairFailures(t *testing.T) {
	for _, tc := range []struct{ src, status string }{
		{strings.Replace(singular, `"coeff":"1"`, `"coeff":"-1"`, 1), "NEGATIVE_DIAGONAL_PIVOT"},
		{strings.Replace(singular, `"exp":[2]`, `"exp":[1]`, 1), "NONZERO_OFFDIAG_WITH_ZERO_DIAG"},
		{strings.Replace(quartic, "1/2", "1/4", 1), "MARGIN_VIOLATION"},
		{strings.Replace(quartic, `"1/2"`, `"1/2","precision_bits":2`, 1), "MARGIN_VIOLATION"},
		{strings.Replace(quartic, `"1/2"`, `"1/2","precision_bits":1`, 1), "MARGIN_VIOLATION"},
		{strings.Replace(singular, `"poly"`, `"margin_delta":"1/1`+strings.Repeat("0", 80)+`","poly"`, 1), "MARGIN_VIOLATION"},
	} {
		out := repairCLI(t, 1, tc.src, "-spec", "-")
		if !strings.Contains(out, `"ok":false,"status":"`+tc.status+`"`) || strings.Contains(out, "sos_terms") {
			t.Fatal(out)
		}
		if !strings.Contains(repairCLI(t, 1, tc.src, "-spec", "-", "-format", "text"), "ok=false status="+tc.status) {
			t.Fatal(tc)
		}
	}
}

func TestRepairInvalid(t *testing.T) {
	bad := []string{"{}", singular + "{}", affine}
	for _, edit := range [][2]string{
		{`"0","0"`, `"0","1"`}, {"[2]", "[3]"}, {"[2]", "[-1]"}, {"[1]", "[0]"}, {"[1]", "[257]"}, {"[1]", "[1,2]"},
		{`"exp"`, `"Exp"`}, {`"exp"`, `"exp":[2],"exp"`}, {`"poly"`, `"Poly"`}, {`"coeff"`, `"extra":"1","coeff"`},
		{`"coeff":"1"`, `"coeff":null`}, {"[2]", "[null]"}, {`"poly":[`, `"poly":[{"exp":[2],"coeff":"1"},`},
	} {
		bad = append(bad, strings.Replace(singular, edit[0], edit[1], 1))
	}
	for _, extra := range []string{`"precision_bits":257`, `"precision_bits":-1`, `"precision_bits":null`, `"margin_delta":"0"`, `"margin_delta":"-1"`, `"Margin_delta":"1"`, `"unknown":1`} {
		bad = append(bad, "{"+extra+","+singular[1:])
	}
	for _, x := range []string{"1/0", "01", "1.", ".5", "1e-3", "", " 1", "1/02", "-0", strings.Repeat("9", 257)} {
		bad = append(bad, strings.Replace(singular, `"1"`, `"`+x+`"`, 1))
	}
	for _, src := range bad {
		repairCLI(t, 2, src, "-spec", "-")
	}
	for _, args := range [][]string{nil, {"-spec", "-", "arg"}, {"-spec", "-", "-emit", "x"}, {"-spec", "-", "-format", "bad"}} {
		repairCLI(t, 2, singular, args...)
	}
}

func TestRepairZeroAndLateNegative(t *testing.T) {
	zero := strings.Replace(singular, `"coeff":"1"`, `"coeff":"0"`, 1)
	if out := repairCLI(t, 0, zero, "-spec", "-"); !strings.Contains(out, `"sos_terms":[]`) {
		t.Fatal(out)
	}
	// Both initial diagonals are positive, but elimination leaves -3.
	indefinite := strings.Replace(singular, `"poly":[`, `"poly":[{"exp":[0],"coeff":"1"},{"exp":[1],"coeff":"4"},`, 1)
	if out := repairCLI(t, 1, indefinite, "-spec", "-"); !strings.Contains(out, "NEGATIVE_DIAGONAL_PIVOT") {
		t.Fatal(out)
	}
}

func TestRepairIrrationalResidual(t *testing.T) {
	// rho²=1/8. At B=5 the remaining gap is 5/16, at B=6 it is 13/32.
	src := strings.Replace(quartic, `[["2"`, `[["2.25"`, 1)
	if out := repairCLI(t, 0, src, "-spec", "-"); !strings.Contains(out, `"precision_bits":6`) {
		t.Fatal(out)
	}
}
