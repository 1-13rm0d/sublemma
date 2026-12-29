package certkern

import (
	"encoding/json"
	"math/big"
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// synthTemplate is a minimal kernel-shaped template carrying every marker in
// the same line layout as the merged exemplars (the real kernel is extracted
// at run time from a merged certificate; see TestEnvExemplarTemplate).
const synthTemplate = `import PEqualNP.Defs

namespace PEqualNP.Outside.{{UNIT}}
def NN : Nat := {{NN}}
def AA : Nat := {{AA}}
def HX : Nat := {{HX}}
def HY : Nat := {{HY}}
def segsX : List (ℕ × ℕ) := {{segsX}}
def segsY : List (ℕ × ℕ) := {{segsY}}
def rawP : List ℕ := {{rawP}}
def TG : ℕ := {{TG}}
def ac0 : List (ℕ × ℕ) := []
{{TABLES}}
def slQ : List (ℕ × ℕ) := {{slQ}}
def fbl : ℕ × ℕ := (1, 0)
def f (x : Fin 10 → Bool) : Bool := {{FORMULA}}
def EF : ℕ := {{EF}}
{{ZKS}}
{{TPROOFS}}
{{IROOT}}
end PEqualNP.Outside.{{UNIT}}

theorem PEqualNP.Outside.{{UNIT}} : True :=
  trivial
`

// canonSpec renders a spec as canonical JSON (nil and empty slices equal).
func canonSpec(t *testing.T, sp *Spec) string {
	t.Helper()
	b, err := json.Marshal(sp)
	if err != nil {
		t.Fatal(err)
	}
	return regexp.MustCompile(`null`).ReplaceAllString(string(b), "[]")
}

// testSpec assembles a small real spec (graph 342, sub-table under Z = 0xf,
// special 0xf ≤ 8 with a verified plan, shape-valid root).
func testSpec(t *testing.T) (*K, *Spec) {
	t.Helper()
	k := kernel342(t)
	tb := buildSubTable(t, k, 0xf)
	pl, err := k.ProveTarget(tb, TargetOpts{Z: 0xf, L: 8, Cap: 16, Extra: 2, PieceNodes: 100, Workers: 4})
	if err != nil {
		t.Fatal(err)
	}
	// Give the special one H split so the chkG / cvT Ms paths are emitted.
	all := make([]int, 0, pl.K)
	for i := 0; i < pl.K; i++ {
		all = append(all, i)
	}
	h1 := new(big.Int).Lsh(big.NewInt(1), 200)
	h0 := new(big.Int).Xor(k.FF, h1)
	pl.TT = [][]int{all}
	pl.Ms = []MsSpec{{T: pl.K, M: []MaskSpec{{H: h0, Ph: 1}, {H: h1, Ph: 0}}}}
	root := rootPlanFor([]Pair{{Z: 0xf, L: 8}})
	root.TT = [][]int{{0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}}
	root.Ms = []MsSpec{{T: 16, M: []MaskSpec{{H: new(big.Int).Set(k.FF), Ph: 1}}}}
	sp, _, err := k.AssembleSpec(tb, SpecOpts{Unit: "L_meta_T", Edges: edges342, Free: defaultFree64(sampleGraph342()),
		Plans: []*Plan{pl}, Root: root, ChunkSecs: 1, MaxRows: 8, Minimize: true, Workers: 4, MinBase: 4000, MinPerSec: 3000})
	if err != nil {
		t.Fatal(err)
	}
	return k, sp
}

// TestEmitSynthRoundTrip: Emit → CheckEmitted → MakeTemplate recovers the
// template; LoadCert + SpecFromCert recovers the spec; structural lemmas and
// every table / subT / special zk replay to their claimed value in Go.
func TestEmitSynthRoundTrip(t *testing.T) {
	t.Parallel()
	_, sp := testSpec(t)
	for _, hexD := range []int{0, 20} {
		s, err := Emit(synthTemplate, sp, EmitOpts{HexDigits: hexD})
		if err != nil {
			t.Fatal(err)
		}
		if err := CheckEmitted(s); err != nil {
			t.Fatal(err)
		}
		tm, err := MakeTemplate(s)
		if err != nil {
			t.Fatal(err)
		}
		if tm != synthTemplate {
			t.Fatalf("MakeTemplate(Emit(tmpl)) != tmpl (hex=%d)", hexD)
		}
		p := filepath.Join(t.TempDir(), "rt.lean")
		if err := os.WriteFile(p, []byte(s), 0o644); err != nil {
			t.Fatal(err)
		}
		c, err := LoadCert(p)
		if err != nil {
			t.Fatal(err)
		}
		sp1, err := SpecFromCert(c, s)
		if err != nil {
			t.Fatal(err)
		}
		if canonSpec(t, sp1) != canonSpec(t, sp) {
			t.Fatalf("SpecFromCert(Emit(spec)) != spec (hex=%d)", hexD)
		}
		for name, ok := range c.Structural() {
			if !ok {
				t.Errorf("structural %s failed", name)
			}
		}
		replayed := 0
		for _, z := range c.Zks {
			e := z.Expr
			// skip the root (`laC` needs the real kernel's gtypes, Z=0 chkT is heavy)
			if strings.HasPrefix(e, "laC ") || strings.Contains(e, " slQ fbl 0 ") {
				continue
			}
			got, err := c.EvalZk(e)
			if err != nil || got != z.Want {
				t.Fatalf("%s: got %v want %v err %v", z.Name, got, z.Want, err)
			}
			replayed++
		}
		if replayed < 5 {
			t.Fatalf("only %d zk replayed", replayed)
		}
		if hexD == 20 && !strings.Contains(s, "0x") {
			t.Errorf("hex mode emitted no hex literal")
		}
		t.Logf("hex=%d: %d bytes, %d zk (%d replayed in Go)", hexD, len(s), len(c.Zks), replayed)
	}
}

// TestEmitNegativeControl: inflating one emitted table bound makes its okU zk
// replay false.
func TestEmitNegativeControl(t *testing.T) {
	t.Parallel()
	_, sp := testSpec(t)
	for ci := range sp.Chunks {
		if len(sp.Chunks[ci].Rows) > 0 {
			rows := append([]Row{}, sp.Chunks[ci].Rows...)
			rows[0].E.L++ // deepest chunk first: a tiny sub-cube, so the refuting search is cheap
			sp.Chunks[ci].Rows = rows
			break
		}
	}
	s, err := Emit(synthTemplate, sp, DefaultEmit)
	if err != nil {
		t.Fatal(err)
	}
	p := filepath.Join(t.TempDir(), "neg.lean")
	if err := os.WriteFile(p, []byte(s), 0o644); err != nil {
		t.Fatal(err)
	}
	c, err := LoadCert(p)
	if err != nil {
		t.Fatal(err)
	}
	failed := 0
	for _, z := range c.Zks {
		if strings.Contains(z.Expr, ".all (okU topC ") {
			got, err := c.EvalZk(z.Expr)
			if err != nil {
				t.Fatal(err)
			}
			if got != z.Want {
				failed++
			}
		}
	}
	if failed == 0 {
		t.Fatalf("inflated bound replayed true")
	}
}

func TestEmitFailClosed(t *testing.T) {
	t.Parallel()
	_, sp := testSpec(t)
	if _, err := Emit(synthTemplate, sp, EmitOpts{HexDigits: -1}); err == nil {
		t.Errorf("negative hex digits accepted")
	}
	for name, tm := range map[string]string{
		"missing": strings.Replace(synthTemplate, "{{IROOT}}", "", 1),
		"unknown": synthTemplate + "{{BOGUS}}\n",
		"empty":   "",
	} {
		if _, err := Emit(tm, sp, DefaultEmit); err == nil {
			t.Errorf("Emit(template %s) accepted", name)
		}
	}
	cp := func() *Spec {
		var c Spec
		b, _ := json.Marshal(sp)
		if err := json.Unmarshal(b, &c); err != nil {
			t.Fatal(err)
		}
		return &c
	}
	muts := map[string]func(*Spec){
		"unitInject": func(s *Spec) { s.Unit = "X\naxiom bad : False" },
		"unitEmpty":  func(s *Spec) { s.Unit = "" },
		"unitDigit":  func(s *Spec) { s.Unit = "1abc" },
		"edges12":    func(s *Spec) { s.Edges = s.Edges[:12] },
		"edgeLoop":   func(s *Spec) { s.Edges[0] = [2]int{3, 3} },
		"freeDup":    func(s *Spec) { s.Free[1] = s.Free[0] },
		"rootK":      func(s *Spec) { s.RootK = 15 },
		"noChunks":   func(s *Spec) { s.Chunks = nil },
		"noL1":       func(s *Spec) { s.Chunks = s.Chunks[:1]; s.Chunks[0].Level = 9 },
		"dupChunk":   func(s *Spec) { s.Chunks = append(s.Chunks, s.Chunks[0]) },
		"chunkLevel": func(s *Spec) { s.Chunks[0].Level = 0 },
		"rowZ":       func(s *Spec) { s.Chunks[0].Rows = []Row{{E: Pair{Z: 1 | 1<<10, L: 1}}} },
		"rowL":       func(s *Spec) { s.Chunks[0].Rows = []Row{{E: Pair{Z: 1, L: 17}}} },
		"rowHint":    func(s *Spec) { s.Chunks[0].Rows = []Row{{E: Pair{Z: 1, L: 1}, Hints: []int64{-3}}} },
		"specialZ0":  func(s *Spec) { s.Specials[0].Z = 0 },
		"specialL":   func(s *Spec) { s.Specials[0].L = 17 },
		"specialDup": func(s *Spec) { s.Specials = append(s.Specials, s.Specials[0]) },
		"specialH":   func(s *Spec) { s.Specials[0].Ms[0].M[0].H = nil },
		"specialTT":  func(s *Spec) { s.Specials[0].TT = [][]int{{99}} },
		"slQ":        func(s *Spec) { s.SlQ = []Pair{{Z: 1 << 20, L: 1}} },
		"rootEmpty":  func(s *Spec) { s.RootTT, s.RootMs = nil, nil },
		"rootPh":     func(s *Spec) { s.RootMs[0].M[0].Ph = 3 },
	}
	for name, f := range muts {
		s := cp()
		f(s)
		if _, err := Emit(synthTemplate, s, DefaultEmit); err == nil {
			t.Errorf("Emit(spec %s) accepted", name)
		}
	}
	if _, err := Emit(synthTemplate, nil, DefaultEmit); err == nil {
		t.Errorf("Emit(nil spec) accepted")
	}
	if _, err := SpecFromCert(nil, ""); err == nil {
		t.Errorf("SpecFromCert(nil) accepted")
	}
}

func TestMakeTemplateFailClosed(t *testing.T) {
	t.Parallel()
	for name, src := range map[string]string{
		"empty":     "",
		"noNs":      "def f (x : Fin 10 → Bool) : Bool := (x 0 && x 1)\n",
		"noF":       "namespace PEqualNP.Outside.L_X\n",
		"hasMarker": "namespace PEqualNP.Outside.L_X\ndef f (x : Fin 10 → Bool) : Bool := {{A}}\n",
		"noBlocks":  "namespace PEqualNP.Outside.L_X\ndef f (x : Fin 10 → Bool) : Bool := (x 0 && x 1)\ndef NN : Nat := 3\n",
	} {
		if _, err := MakeTemplate(src); err == nil {
			t.Errorf("MakeTemplate(%s) accepted", name)
		}
	}
}

func TestCheckEmittedFailClosed(t *testing.T) {
	t.Parallel()
	ok := "import PEqualNP.Defs\nnamespace PEqualNP.Outside.L_X\ndef a : Nat := 1\nend PEqualNP.Outside.L_X\n\ntheorem PEqualNP.Outside.L_X : True :=\n  trivial\n"
	if err := CheckEmitted(ok); err != nil {
		t.Fatal(err)
	}
	withDef := func(code string) string { return strings.Replace(ok, "def a : Nat := 1", code, 1) }
	if err := CheckEmitted(withDef(`def a := "sorry #print" -- admit`)); err != nil {
		t.Fatal(err)
	}
	for name, s := range map[string]string{
		"abbrev":          withDef("abbrev Evil := Nat"),
		"tableBody":       withDef("abbrev T1 : List (ℕ × ℕ) := Lean.ofReduceBool"),
		"option":          withDef("set_option maxHeartbeats 0 in\ndef a := 1"),
		"wrongTarget":     withDef(setOpts + "theorem evil : True := by decide +kernel"),
		"changedOpts":     withDef(strings.Replace(setOpts, "100000", "100001", 1) + "theorem zk0 : True := by decide +kernel"),
		"commentSpoof":    withDef(setOpts + "theorem zk0 : True := by simp -- := by decide +kernel"),
		"beforeNamespace": "abbrev T1 : List (ℕ × ℕ) := []\n" + ok,
		"proof":           withDef(setOpts + "theorem zk0 : Lean.ofReduceBool = true := by decide +kernel"),
		"hole":            withDef(`def a := s!"{Lean.trustCompiler}"`),
		"size":            ok + strings.Repeat("-- pad\n", MaxEmitBytes/7+1),
		"import":          strings.Replace(ok, "import PEqualNP.Defs", "import Mathlib", 1),
		"indentedImport":  " import Mathlib\n" + ok,
		"tabImport":       "import\tMathlib\n" + ok,
		"newlineImport":   "import\nMathlib\n" + ok,
		"sorry":           withDef("def a : Nat := sorry"),
		"axiom":           withDef("axiom a : False"),
		"native":          withDef("theorem a : 1 = 1 := by native_decide"),
		"noNs":            "import PEqualNP.Defs\ndef a : Nat := 1\n",
		"twoNs":           withDef("namespace PEqualNP.Outside.L_Y"),
		"foreign":         strings.Replace(ok, "namespace PEqualNP.Outside.L_X", "namespace Foo", 1),
		"outside":         ok + "def leak : Nat := 2\n",
	} {
		if err := CheckEmitted(s); err == nil {
			t.Errorf("CheckEmitted(%s) accepted", name)
		}
	}
}

// TestEnvExemplarTemplate (opt-in): with PNP_GENB_EXEMPLAR_DIR pointing at
// pequalnp-proofs' lean/PEqualNP/Outside, the kernel template extracted from
// L_meta_136408 / 136410 / 136400 is byte-identical, each exemplar re-emits
// byte for byte from its extracted spec (decimal mode), and the hex-mode
// emission under a new unit name replays zk0..zk9 true in Go.
func TestEnvExemplarTemplate(t *testing.T) {
	t.Parallel()
	dir := os.Getenv("PNP_GENB_EXEMPLAR_DIR")
	if dir == "" {
		t.Skip("set PNP_GENB_EXEMPLAR_DIR to pequalnp-proofs/lean/PEqualNP/Outside to check the merged exemplars")
	}
	var tmpl0 string
	for _, u := range []string{"L_meta_136408", "L_meta_136410", "L_meta_136400"} {
		p := filepath.Join(dir, u+".lean")
		b, err := os.ReadFile(p)
		if err != nil {
			t.Fatal(err)
		}
		tm, err := MakeTemplate(string(b))
		if err != nil {
			t.Fatal(u, err)
		}
		if tmpl0 == "" {
			tmpl0 = tm
		} else if tm != tmpl0 {
			t.Errorf("%s: kernel template differs from L_meta_136408's", u)
		}
		c, err := LoadCert(p)
		if err != nil {
			t.Fatal(err)
		}
		sp, err := SpecFromCert(c, string(b))
		if err != nil {
			t.Fatal(u, err)
		}
		s, err := Emit(tm, sp, EmitOpts{HexDigits: 0})
		if err != nil {
			t.Fatal(u, err)
		}
		if s != string(b) {
			t.Errorf("%s: emitted file differs from exemplar", u)
		}
		if err := CheckEmitted(s); err != nil {
			t.Errorf("%s: %v", u, err)
		}
		t.Logf("%s: template %d bytes, re-emitted %d bytes", u, len(tm), len(s))
		if u != "L_meta_136408" {
			continue
		}
		sp.Unit = "L_meta_RT"
		hx, err := Emit(tm, sp, DefaultEmit)
		if err != nil {
			t.Fatal(err)
		}
		if err := CheckEmitted(hx); err != nil {
			t.Fatal(err)
		}
		if strings.Contains(hx, u) {
			t.Errorf("old unit name leaked into the hex emission")
		}
		hp := filepath.Join(t.TempDir(), "rt.lean")
		if err := os.WriteFile(hp, []byte(hx), 0o644); err != nil {
			t.Fatal(err)
		}
		c1, err := LoadCert(hp)
		if err != nil {
			t.Fatal(err)
		}
		sp1, err := SpecFromCert(c1, hx)
		if err != nil {
			t.Fatal(err)
		}
		if canonSpec(t, sp1) != canonSpec(t, sp) {
			t.Errorf("hex emission does not parse back to the same spec")
		}
		for i, z := range c1.Zks {
			if i > 9 {
				break
			}
			got, err := c1.EvalZk(z.Expr)
			if err != nil || got != z.Want {
				t.Errorf("%s: got %v want %v err %v", z.Name, got, z.Want, err)
			}
		}
	}
}
