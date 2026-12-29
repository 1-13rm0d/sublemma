package certkern

import (
	"fmt"
	"math/big"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func makeGraph(edges [][2]int) Graph {
	var g Graph
	for _, e := range edges {
		g[e[0]] |= 1 << e[1]
		g[e[1]] |= 1 << e[0]
	}
	return g
}

func sampleGraph342() Graph {
	return makeGraph([][2]int{
		{0, 1}, {0, 6}, {1, 8}, {2, 7}, {2, 9},
		{3, 6}, {3, 9}, {4, 7}, {4, 8}, {5, 8},
		{5, 9}, {6, 7}, {8, 9},
	})
}

func defaultFree64(g Graph) []int {
	out := make([]int, 0, 64)
	for x := 0; x < 1024 && len(out) < 64; x++ {
		if g.F(x) {
			out = append(out, x)
		}
	}
	return out
}

func TestBuildRowsAndStructural(t *testing.T) {
	t.Parallel()
	g := sampleGraph342()
	rd := BuildRows(g, defaultFree64(g))
	if rd.NN != 1767 {
		t.Fatalf("NN=%d, want 1767", rd.NN)
	}
	if len(rd.SegsX) != 314 || len(rd.SegsY) != 103 {
		t.Fatalf("segs=(%d,%d), want (314,103)", len(rd.SegsX), len(rd.SegsY))
	}
	c := &Cert{
		K:     NewK(rd.NN, rd.AA, rd.HX, rd.HY, rd.TG, rd.RawP),
		SegsX: rd.SegsX,
		SegsY: rd.SegsY,
	}
	for name, ok := range c.Structural() {
		if !ok {
			t.Errorf("structural check %s failed", name)
		}
	}
}

func TestOkUPositiveAndNegativeControl(t *testing.T) {
	t.Parallel()
	g := sampleGraph342()
	rd := BuildRows(g, defaultFree64(g))
	k := NewK(rd.NN, rd.AA, rd.HX, rd.HY, rd.TG, rd.RawP)

	// Fix 7 variables to 1 so the residual function is tiny and fast to check.
	// Mask 0b1111111000 = 0x3f8 fixes x3..x9=1, leaving a small residual.
	// Trivial lower bound L=0 must pass OkU; inflated L=20 must fail (or find a tiny circuit).
	z := int64(0x3f8)
	if !k.OkU(nil, Row{E: Pair{Z: z, L: 1}}) {
		// Find a mask with residual >= 1 gate (at least one edge still unfixed).
		t.Fatalf("expected OkU to accept L=1 for z=%#x", z)
	}
	if k.OkU(nil, Row{E: Pair{Z: z, L: 10}}) {
		t.Fatalf("negative control failed: OkU accepted inflated L=10 for z=%#x", z)
	}
}

func TestBoundedAbortsOnTinyLimit(t *testing.T) {
	t.Parallel()
	g := sampleGraph342()
	rd := BuildRows(g, defaultFree64(g))
	k := NewK(rd.NN, rd.AA, rd.HX, rd.HY, rd.TG, rd.RawP)

	_, nodes, aborted := k.Bounded(1, func(kc *K) bool {
		return kc.OkU(nil, Row{E: Pair{Z: 0x001, L: 14}})
	})
	if !aborted {
		t.Fatalf("expected budget abort with lim=1, got nodes=%d aborted=false", nodes)
	}
	if nodes < 1 {
		t.Fatalf("expected nodes >= 1, got %d", nodes)
	}
}

func TestFailClosedParsingAndEval(t *testing.T) {
	t.Parallel()
	for _, bad := range []string{"", "[", "[1, 2", "(1, 2", "((1", "not_a_lit"} {
		if _, err := ParseVal(bad); err == nil {
			t.Errorf("ParseVal(%q) unexpectedly succeeded", bad)
		}
	}

	c := &Cert{K: NewK(64, big.NewInt(0), big.NewInt(0), big.NewInt(0), big.NewInt(0), make([]N, 10))}
	for _, badExpr := range []string{
		"",
		"unknownFunc 1 2",
		"Nat.ble not_a_num 2",
		"chkT topC []",
		"missingRows.all (okU topC [])",
		"pOk 18446744073709551616 []",
		"chkT topC [] [] (1, 0) 18446744073709551616 1 [0] 1 0",
		"cvT bad [] []",
		"chkG topC [] [] (1, 0) 0 bad 0 1 0",
	} {
		if _, err := c.EvalZk(badExpr); err == nil {
			t.Errorf("EvalZk(%q) unexpectedly succeeded", badExpr)
		}
	}
	if got := c.K.raw(-1); got.Sign() != 0 {
		t.Errorf("raw(-1) = %v, want 0", got)
	}
	if forb(big.NewInt(0), big.NewInt(1), new(big.Int).Lsh(big.NewInt(1), 40)) {
		t.Errorf("forb(0, 1, 1<<40) = true, want false")
	}
	if !forb(big.NewInt(0), big.NewInt(1), big.NewInt(0)) {
		t.Errorf("forb(0, 1, 0) = false, want true")
	}
	// Lean 4 numeral literals: leading zeros are decimal (not octal), explicit 0x/0b/0o prefixes supported.
	for _, tc := range []struct {
		lit  string
		want int64
	}{
		{"010", 10},
		{"09", 9},
		{"0x10", 16},
		{"0b101", 5},
		{"0o10", 8},
	} {
		v, err := ParseVal(tc.lit)
		if err != nil {
			t.Fatalf("ParseVal(%q): %v", tc.lit, err)
		}
		if v.Num.Int64() != tc.want {
			t.Fatalf("ParseVal(%q) = %s, want %d", tc.lit, v.Num.String(), tc.want)
		}
	}

	c.Rows = map[string][]Row{"r0": {}}
	for _, badExpr := range []string{
		"r0.all (okU topC []",
		"chkG topC [] [] (1, 0) 0 100000000 0 1 0",
	} {
		if _, err := c.EvalZk(badExpr); err == nil {
			t.Errorf("EvalZk(%q) unexpectedly succeeded", badExpr)
		}
	}
	if c.K.OkR(nil, nil, Pair{0, -1}) {
		t.Errorf("OkR with negative L = true, want false")
	}

	deepList := strings.Repeat("[", 100) + strings.Repeat("]", 100)
	if _, err := ParseVal(deepList); err == nil {
		t.Errorf("ParseVal on deeply nested list unexpectedly succeeded")
	}
	c.Abbrev = map[string]string{"T_cyc": "T_cyc"}
	if _, err := c.Table("T_cyc"); err == nil {
		t.Errorf("Table on cyclic abbrev unexpectedly succeeded")
	}
	// Exponential DAG expansion ("billion laughs") must fail closed before OOM.
	c.Abbrev = map[string]string{"D0": "[(1, 1)]"}
	for i := 1; i <= 20; i++ {
		prev := fmt.Sprintf("D%d", i-1)
		c.Abbrev[fmt.Sprintf("D%d", i)] = prev + " ++ " + prev
	}
	if _, err := c.Table("D20"); err == nil {
		t.Errorf("Table on exponential DAG D20 unexpectedly succeeded")
	}

	var emptyG Graph
	emptyRD := BuildRows(emptyG, nil)
	for _, s := range emptyRD.SegsX {
		if s.A >= s.B {
			t.Errorf("BuildRows(empty, nil) emitted invalid segment %+v", s)
		}
	}

	if _, err := LoadCert(filepath.Join(t.TempDir(), "does-not-exist.lean")); err == nil {
		t.Errorf("LoadCert on missing file unexpectedly succeeded")
	}
}

func TestLoadCertRejectsMultilineDefAndAbbrevContinuations(t *testing.T) {
	t.Parallel()
	base := strings.Join([]string{
		"def NN : Nat := 10",
		"def AA : Nat := 1",
		"def HX : Nat := 2",
		"def HY : Nat := 3",
		"def TG : ℕ := 4",
		"def rawP : List ℕ := [1, 2]",
		"def segsX : List (ℕ × ℕ) := [(0, 1)]",
		"def segsY : List (ℕ × ℕ) := [(0, 1)]",
		"def q0 : List (ℕ × ℕ) := [(1, 0)]",
		"abbrev T1 : List (ℕ × ℕ) := q0",
		"def r0_0 : List ((ℕ × ℕ) × List ℕ) := [((1, 0), [0])]",
		"theorem PEqualNP.Outside.L_test : True :=",
		"  trivial",
		"",
	}, "\n")

	// Positive control: valid single-line defs/abbrevs with indented comment and multiline theorem body succeed.
	okSrc := strings.Replace(base, "def NN : Nat := 10\n", "def NN : Nat := 10\n  -- indented comment only\n", 1)
	okPath := filepath.Join(t.TempDir(), "ok.lean")
	if err := os.WriteFile(okPath, []byte(okSrc), 0o600); err != nil {
		t.Fatal(err)
	}
	if c, err := LoadCert(okPath); err != nil || c.K.NN != 10 {
		t.Fatalf("expected valid single-line cert to load, got c=%+v err=%v", c, err)
	}

	cases := []struct {
		name string
		old  string
		new  string
		want string
	}{
		{
			name: "multiline_def_continuation",
			old:  "def NN : Nat := 10\n",
			new:  "def NN : Nat := 10\n  + 5\n",
			want: "multi-line continuation for NN",
		},
		{
			name: "multiline_def_rhs_on_next_line",
			old:  "def NN : Nat := 10\n",
			new:  "def NN : Nat :=\n  10\n",
			want: "multi-line continuation for NN",
		},
		{
			name: "multiline_abbrev_continuation",
			old:  "abbrev T1 : List (ℕ × ℕ) := q0\n",
			new:  "abbrev T1 : List (ℕ × ℕ) := q0\n  ++ q0\n",
			want: "multi-line continuation for T1",
		},
		{
			name: "multiline_rows_def_continuation",
			old:  "def r0_0 : List ((ℕ × ℕ) × List ℕ) := [((1, 0), [0])]\n",
			new:  "def r0_0 : List ((ℕ × ℕ) × List ℕ) := [((1, 0), [0])]\n  ++ [((2, 0), [0])]\n",
			want: "multi-line continuation for r0_0",
		},
		{
			name: "empty_def_rhs",
			old:  "abbrev T1 : List (ℕ × ℕ) := q0\n",
			new:  "abbrev T1 : List (ℕ × ℕ) :=\n",
			want: "empty RHS for T1",
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			p := filepath.Join(t.TempDir(), tc.name+".lean")
			if err := os.WriteFile(p, []byte(strings.Replace(base, tc.old, tc.new, 1)), 0o600); err != nil {
				t.Fatal(err)
			}
			_, err := LoadCert(p)
			if err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("LoadCert(%s): got err=%v, want substring %q", tc.name, err, tc.want)
			}
		})
	}
}

func TestEnvCorpusReplay(t *testing.T) {
	t.Parallel()
	file := os.Getenv("PNP_GENB_REPLAY_FILE")
	if file == "" {
		t.Skip("set PNP_GENB_REPLAY_FILE to replay a full merged GenB-zk .lean certificate")
	}
	c, err := LoadCert(file)
	if err != nil {
		t.Fatal(err)
	}
	for name, ok := range c.Structural() {
		if !ok {
			t.Errorf("structural check %s failed", name)
		}
	}
	if len(c.Zks) == 0 {
		t.Fatalf("no zk theorems found in %s", file)
	}
	for i, z := range c.Zks {
		if i >= 10 && os.Getenv("PNP_GENB_REPLAY_ALL") == "" {
			break
		}
		got, err := c.EvalZk(z.Expr)
		if err != nil {
			t.Fatalf("%s: %v", z.Name, err)
		}
		if got != z.Want {
			t.Fatalf("%s: got %v want %v", z.Name, got, z.Want)
		}
	}
}
