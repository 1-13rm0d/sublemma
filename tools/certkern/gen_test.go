package certkern

import (
	"bytes"
	"errors"
	"math/big"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

var edges342 = [][2]int{
	{0, 1}, {0, 6}, {1, 8}, {2, 7}, {2, 9},
	{3, 6}, {3, 9}, {4, 7}, {4, 8}, {5, 8},
	{5, 9}, {6, 7}, {8, 9},
}

func kernel342(t *testing.T) *K {
	t.Helper()
	k, _, err := KernelFor(edges342, defaultFree64(sampleGraph342()))
	if err != nil {
		t.Fatal(err)
	}
	return k
}

// TestMixedSpace: 3^10 restriction space, one-step refinements, refinement order.
func TestMixedSpace(t *testing.T) {
	t.Parallel()
	tot := 0
	binom := []int{1, 10, 45, 120, 210, 252, 210, 120, 45, 10, 1}
	for p := 0; p <= 10; p++ {
		n := len(AllMixed(p))
		if n != binom[p]<<p {
			t.Errorf("level %d: %d restrictions, want C(10,%d)*2^%d = %d", p, n, p, p, binom[p]<<p)
		}
		tot += n
	}
	if tot != 59049 {
		t.Errorf("total %d != 3^10", tot)
	}
	if AllMixed(-1) != nil || AllMixed(11) != nil {
		t.Errorf("AllMixed out of range must be nil")
	}
	z := int64(4 | 1<<17) // x2=1, x7=0
	os := OneStep(z)
	if len(os) != 16 {
		t.Errorf("OneStep of a 2-literal restriction: %d, want 16", len(os))
	}
	for _, r := range os {
		if !Refines(r, z) || Lits(r) != 3 {
			t.Errorf("bad one-step refinement %d of %d", r, z)
		}
	}
	if Refines(z|1<<7, z) {
		t.Errorf("x7=1 and x7=0 together must be inconsistent")
	}
	for _, bad := range []int64{-1, MixedSpace, 1 | 1<<10} {
		if ValidZ(bad) || OneStep(bad) != nil || Refines(bad, 0) {
			t.Errorf("invalid Z %d accepted", bad)
		}
	}
}

// TestKzMixed: Mz of a mixed restriction contains Mz of every refinement
// (so pOk's Mz e ⊆ Mz Z holds for every one-step hint).
func TestKzMixed(t *testing.T) {
	t.Parallel()
	k := kernel342(t)
	for _, z := range []int64{4, 4 | 1<<17, 1 | 2 | 1<<15, 1<<10 | 1<<11} {
		for _, r := range OneStep(z) {
			m, mr := k.Mz(z), k.Mz(r)
			if !eq(and(mr, m), mr) {
				t.Errorf("Mz(%d) not within Mz(%d)", r, z)
			}
		}
	}
}

func TestParseEdgesAndFreeFailClosed(t *testing.T) {
	t.Parallel()
	es, err := ParseEdgeList("0-1 0-6 1-8 2-7 2-9 3-6 3-9 4-7 4-8 5-8 5-9 6-7 8-9")
	if err != nil || len(es) != 13 {
		t.Fatalf("ParseEdgeList: %v %v", es, err)
	}
	for _, bad := range []string{"", "0-1 0-1", "1-0 0-1", "0-0", "0-10", "-1-2", "a-b", "0-1-2", "0_1"} {
		if _, err := ParseEdgeList(bad); err == nil {
			t.Errorf("ParseEdgeList(%q) accepted", bad)
		}
	}
	g := sampleGraph342()
	free := defaultFree64(g)
	if err := ValidateFree(g, free); err != nil {
		t.Fatal(err)
	}
	dup := append([]int{}, free...)
	dup[1] = dup[0]
	neg := append([]int{}, free...)
	neg[3] = -1
	big := append([]int{}, free...)
	big[3] = 1024
	falsePt := append([]int{}, free...)
	falsePt[5] = 0
	for name, f := range map[string][]int{"short": free[:63], "nil": nil, "dup": dup, "neg": neg, "big": big, "false": falsePt} {
		if err := ValidateFree(g, f); err == nil {
			t.Errorf("ValidateFree(%s) accepted", name)
		}
		if _, _, err := KernelFor(edges342, f); err == nil {
			t.Errorf("KernelFor(%s) accepted", name)
		}
	}
	if _, _, err := KernelFor(nil, free); err == nil {
		t.Errorf("KernelFor(no edges) accepted")
	}
}

func TestTableReadFailClosed(t *testing.T) {
	t.Parallel()
	good := "# comment\n\n7 3 0.010 -\n3 2 0.001 7\n"
	tb, err := ReadTable(strings.NewReader(good))
	if err != nil {
		t.Fatal(err)
	}
	if e, ok := tb.Get(3); !ok || e.L != 2 || len(e.H) != 1 || e.H[0] != 7 {
		t.Fatalf("bad entry %+v", e)
	}
	for name, bad := range map[string]string{
		"fields":      "7 3\n",
		"extra":       "7 3 0.1 - x\n",
		"badZ":        "x 3 0.1 -\n",
		"negZ":        "-1 3 0.1 -\n",
		"bigZ":        "1048576 3 0.1 -\n",
		"inconsZ":     "1025 3 0.1 -\n",
		"negL":        "7 -1 0.1 -\n",
		"bigL":        "7 17 0.1 -\n",
		"nanSecs":     "7 3 NaN -\n",
		"negSecs":     "7 3 -1 -\n",
		"badHint":     "7 3 0.1 x\n",
		"notRefine":   "3 2 0.1 1\n1 1 0.1 -\n",
		"selfHint":    "3 2 0.1 3\n",
		"missingHint": "3 2 0.1 7\n",
		"conflict":    "7 3 0.1 -\n7 4 0.1 -\n",
	} {
		if _, err := ReadTable(strings.NewReader(bad)); err == nil {
			t.Errorf("ReadTable(%s) accepted %q", name, bad)
		}
	}
	// a missing file is an empty table; a present file round-trips via AppendTo.
	p := filepath.Join(t.TempDir(), "tab.tsv")
	tb2, err := LoadTable(p)
	if err != nil || len(tb2.E) != 0 {
		t.Fatalf("LoadTable(missing) = %v, %v", tb2, err)
	}
	var buf bytes.Buffer
	tb2.AppendTo(&buf)
	if err := tb2.Put(&Entry{Z: 7, L: 3}); err != nil {
		t.Fatal(err)
	}
	if err := tb2.Put(&Entry{Z: 3, L: 2, H: []int64{7}, Secs: 0.5}); err != nil {
		t.Fatal(err)
	}
	if err := tb2.Put(&Entry{Z: 3, L: 99}); err == nil {
		t.Errorf("Put accepted L=99")
	}
	if err := os.WriteFile(p, buf.Bytes(), 0o644); err != nil {
		t.Fatal(err)
	}
	tb3, err := LoadTable(p)
	if err != nil || len(tb3.E) != 2 || tb3.E[3].H[0] != 7 {
		t.Fatalf("round trip: %v %v", tb3, err)
	}
}

type failWriter struct{}

func (failWriter) Write([]byte) (int, error) { return 0, errors.New("disk full") }

func TestTablePutReportsWriteError(t *testing.T) {
	t.Parallel()
	tb := NewTable()
	tb.AppendTo(failWriter{})
	if err := tb.Put(&Entry{Z: 7, L: 1}); err == nil || tb.Err() == nil {
		t.Fatalf("write error not reported")
	}
}

func TestRankHints(t *testing.T) {
	t.Parallel()
	Q := []Pair{{Z: 1 | 2, L: 5}, {Z: 1 << 10, L: 5}, {Z: 1, L: 5}, {Z: 4, L: 7}, {Z: 2, L: 5}}
	got := RankHints(Q)
	want := []int64{4, 1, 2, 1 << 10, 3}
	for i, w := range want {
		if got[i].Z != w {
			t.Fatalf("RankHints order %v, want Z order %v", got, want)
		}
	}
	if Q[0].Z != 3 {
		t.Errorf("RankHints mutated its input")
	}
}

func TestBuildLevelsOptsFailClosed(t *testing.T) {
	t.Parallel()
	k := kernel342(t)
	tb := NewTable()
	for name, o := range map[string]LevelOpts{
		"lo>hi":   {Hi: 3, Lo: 4, Cap: 1, MaxL: 16, Workers: 1},
		"hi>10":   {Hi: 11, Lo: 4, Cap: 1, MaxL: 16, Workers: 1},
		"lo<0":    {Hi: 3, Lo: -1, Cap: 1, MaxL: 16, Workers: 1},
		"cap<0":   {Hi: 10, Lo: 10, Cap: -1, MaxL: 16, Workers: 1},
		"maxL>16": {Hi: 10, Lo: 10, Cap: 1, MaxL: 17, Workers: 1},
		"j=0":     {Hi: 10, Lo: 10, Cap: 1, MaxL: 16, Workers: 0},
		"j big":   {Hi: 10, Lo: 10, Cap: 1, MaxL: 16, Workers: MaxWorkers + 1},
	} {
		if err := k.BuildLevels(tb, o); err == nil {
			t.Errorf("BuildLevels(%s) accepted", name)
		}
	}
}

// buildSubTable builds the table of strict refinements of zb (levels 10..lits+1).
func buildSubTable(t *testing.T, k *K, zb int64) *Table {
	t.Helper()
	tb := NewTable()
	keep := func(z int64) bool { return z&zb == zb && z != zb }
	if err := k.BuildLevels(tb, LevelOpts{Hi: 10, Lo: Lits(zb) + 1, Cap: 16, MaxL: 16, Workers: 4, Keep: keep}); err != nil {
		t.Fatal(err)
	}
	if len(tb.E) == 0 {
		t.Fatal("empty sub-table")
	}
	for z, e := range tb.E {
		if !keep(z) || validEntry(e) != nil {
			t.Fatalf("bad table entry %+v", e)
		}
		for _, h := range e.H {
			if _, ok := tb.E[h]; !ok {
				t.Fatalf("Z=%d: hint %d not in table", z, h)
			}
		}
	}
	return tb
}

// TestBuildLevelsAndTarget: the sub-table under x0..x3 = 1 proves bound 8 for
// Z = 0xf from its one-step hints; bound 9 is refuted (negative control).
func TestBuildLevelsAndTarget(t *testing.T) {
	t.Parallel()
	k := kernel342(t)
	tb := buildSubTable(t, k, 0xf)
	pl, err := k.ProveTarget(tb, TargetOpts{Z: 0xf, L: 8, Cap: 16, Extra: 1, PieceNodes: 100, Workers: 4})
	if err != nil {
		t.Fatal(err)
	}
	if !pl.Stats.AllFalse || !pl.Stats.CvT || len(pl.Q) == 0 || pl.K != 7 {
		t.Fatalf("plan not verified: %+v", pl.Stats)
	}
	if err := ValidatePlan(k, pl); err != nil {
		t.Fatal(err)
	}
	if _, err := k.ProveTarget(tb, TargetOpts{Z: 0xf, L: 9, Q: []Pair{}, Extra: 1, PieceNodes: 100, Workers: 4}); !errors.Is(err, ErrNotProvable) {
		t.Fatalf("negative control: bound 9 accepted (err=%v)", err)
	}
	if L := k.Prove(0xf, pl.Q, 16, 0); L != 8 {
		t.Errorf("Prove(0xf) = %d, want 8", L)
	}
}

// TestTargetSplitsHeavyT: hint-free (Z = x3 x4, L = 12) has heavy t's that
// are split into mFull H-mask partitions; every piece is false and cvT holds,
// and the plan is deterministic in node counts.
func TestTargetSplitsHeavyT(t *testing.T) {
	t.Parallel()
	k := kernel342(t)
	o := TargetOpts{Z: 0x18, L: 12, Q: []Pair{}, Extra: 1, PieceNodes: 200, Workers: 4}
	pl, err := k.ProveTarget(NewTable(), o)
	if err != nil {
		t.Fatal(err)
	}
	if len(pl.Ms) == 0 || !pl.Stats.AllFalse || !pl.Stats.CvT {
		t.Fatalf("expected a verified H split, got Ms=%d stats=%+v", len(pl.Ms), pl.Stats)
	}
	if pl.Stats.PieceNodes < pl.Stats.UnsplitN {
		t.Errorf("split pieces visit fewer nodes (%d) than the unsplit probes (%d)", pl.Stats.PieceNodes, pl.Stats.UnsplitN)
	}
	for _, m := range pl.Ms {
		union := new(big.Int)
		ph1 := 0
		for _, x := range m.M {
			if new(big.Int).And(union, x.H).Sign() != 0 {
				t.Errorf("t=%d: overlapping masks", m.T)
			}
			union.Or(union, x.H)
			ph1 += x.Ph
		}
		if union.Cmp(k.FF) != 0 || ph1 != 1 {
			t.Errorf("t=%d: masks are not an mFull partition with one ph=1", m.T)
		}
	}
	pl2, err := k.ProveTarget(NewTable(), o)
	if err != nil {
		t.Fatal(err)
	}
	if ttLit(pl.TT) != ttLit(pl2.TT) || DefaultEmit.msLit(pl.Ms) != DefaultEmit.msLit(pl2.Ms) {
		t.Errorf("plan is not deterministic")
	}
	// A tiny node budget must fail closed, not return a plan.
	o.NodeLimit = 5
	if _, err := k.ProveTarget(NewTable(), o); !errors.Is(err, ErrBudgetExhausted) {
		t.Errorf("node budget exhaustion not reported: %v", err)
	}
}

func TestTargetOptsAndPlanFailClosed(t *testing.T) {
	t.Parallel()
	k := kernel342(t)
	tb := NewTable()
	base := TargetOpts{Z: 0xf, L: 8, Cap: 1, Extra: 1, PieceNodes: 1, Workers: 1}
	mut := map[string]func(*TargetOpts){
		"Z<0":       func(o *TargetOpts) { o.Z = -1 },
		"Zincons":   func(o *TargetOpts) { o.Z = 1 | 1<<10 },
		"L=0":       func(o *TargetOpts) { o.L = 0 },
		"L=17":      func(o *TargetOpts) { o.L = 17 },
		"root L":    func(o *TargetOpts) { o.Z, o.L = 0, 16 },
		"extra":     func(o *TargetOpts) { o.Extra = 0 },
		"cap":       func(o *TargetOpts) { o.Cap = 0 },
		"piece":     func(o *TargetOpts) { o.PieceNodes = 0 },
		"workers":   func(o *TargetOpts) { o.Workers = 0 },
		"badQ":      func(o *TargetOpts) { o.Q = []Pair{{Z: -5, L: 1}} },
		"bigQbound": func(o *TargetOpts) { o.Q = []Pair{{Z: 0x1f, L: 17}} },
	}
	for name, f := range mut {
		o := base
		f(&o)
		if _, err := k.ProveTarget(tb, o); err == nil {
			t.Errorf("ProveTarget(%s) accepted", name)
		}
	}
	good := &Plan{Z: 0xf, L: 3, K: 2, Q: nil, TT: [][]int{{0, 1, 2}}}
	if err := ValidatePlan(k, good); err != nil {
		t.Fatal(err)
	}
	ff := new(big.Int).Set(k.FF)
	plans := map[string]*Plan{
		"nil":      nil,
		"badZ":     {Z: 1 | 1<<10, L: 3, K: 2, TT: [][]int{{0, 1, 2}}},
		"K":        {Z: 0xf, L: 3, K: 3, TT: [][]int{{0, 1, 2}}},
		"L":        {Z: 0xf, L: 17, K: 16, TT: [][]int{{0}}},
		"rootL":    {Z: 0, L: 16, K: 15, TT: [][]int{{0}}},
		"ttRange":  {Z: 0xf, L: 3, K: 2, TT: [][]int{{0, 1, 3}}},
		"ttEmpty":  {Z: 0xf, L: 3, K: 2, TT: [][]int{{}}},
		"cover":    {Z: 0xf, L: 3, K: 2, TT: [][]int{{0, 1}}},
		"nilH":     {Z: 0xf, L: 3, K: 2, TT: [][]int{{0, 1}}, Ms: []MsSpec{{T: 2, M: []MaskSpec{{H: nil, Ph: 1}}}}},
		"negH":     {Z: 0xf, L: 3, K: 2, TT: [][]int{{0, 1}}, Ms: []MsSpec{{T: 2, M: []MaskSpec{{H: big.NewInt(-1), Ph: 1}}}}},
		"bigH":     {Z: 0xf, L: 3, K: 2, TT: [][]int{{0, 1}}, Ms: []MsSpec{{T: 2, M: []MaskSpec{{H: new(big.Int).Lsh(ff, 1), Ph: 1}}}}},
		"ph":       {Z: 0xf, L: 3, K: 2, TT: [][]int{{0, 1}}, Ms: []MsSpec{{T: 2, M: []MaskSpec{{H: ff, Ph: 2}}}}},
		"noMasks":  {Z: 0xf, L: 3, K: 2, TT: [][]int{{0, 1}}, Ms: []MsSpec{{T: 2}}},
		"msT":      {Z: 0xf, L: 3, K: 2, TT: [][]int{{0, 1, 2}}, Ms: []MsSpec{{T: 3, M: []MaskSpec{{H: ff, Ph: 1}}}}},
		"notFull":  {Z: 0xf, L: 3, K: 2, TT: [][]int{{0, 1}}, Ms: []MsSpec{{T: 2, M: []MaskSpec{{H: big.NewInt(1), Ph: 1}}}}},
		"badHint":  {Z: 0xf, L: 3, K: 2, Q: []Pair{{Z: 1 << 20, L: 1}}, TT: [][]int{{0, 1, 2}}},
		"hintPOk":  {Z: 0xf, L: 3, K: 2, Q: []Pair{{Z: 0x10, L: 1}}, TT: [][]int{{0, 1, 2}}},
		"hintHigh": {Z: 0xf, L: 3, K: 2, Q: []Pair{{Z: 0x1f, L: 17}}, TT: [][]int{{0, 1, 2}}},
	}
	for name, p := range plans {
		if err := ValidatePlan(k, p); err == nil {
			t.Errorf("ValidatePlan(%s) accepted", name)
		}
	}
	ok := &Plan{Z: 0xf, L: 3, K: 2, TT: [][]int{{0, 1}}, Ms: []MsSpec{{T: 2, M: []MaskSpec{{H: ff, Ph: 1}}}}}
	if err := ValidatePlan(k, ok); err != nil {
		t.Errorf("full single-mask split rejected: %v", err)
	}
}

// rootPlanFor builds a shape-valid root plan (cvT covered by one tt group)
// whose slQ is the given hints; its pieces are not run in unit tests.
func rootPlanFor(Q []Pair) *Plan {
	ts := make([]int, RootBound)
	for i := range ts {
		ts[i] = i
	}
	return &Plan{Z: 0, L: RootBound, K: RootBound - 1, Q: Q, TT: [][]int{ts}}
}

func TestAssembleSpecMinimisesClosure(t *testing.T) {
	t.Parallel()
	k := kernel342(t)
	tb := buildSubTable(t, k, 0xf)
	pl, err := k.ProveTarget(tb, TargetOpts{Z: 0xf, L: 8, Cap: 16, Extra: 2, PieceNodes: 100, Workers: 4})
	if err != nil {
		t.Fatal(err)
	}
	free := defaultFree64(sampleGraph342())
	o := SpecOpts{Unit: "L_meta_T", Edges: edges342, Free: free, Plans: []*Plan{pl}, Root: rootPlanFor([]Pair{{Z: 0xf, L: 8}}),
		ChunkSecs: 1, MaxRows: 64, Workers: 4, MinBase: 4000, MinPerSec: 3000}
	full, stFull, err := k.AssembleSpec(tb, o)
	if err != nil {
		t.Fatal(err)
	}
	o.Minimize = true
	sp, st, err := k.AssembleSpec(tb, o)
	if err != nil {
		t.Fatal(err)
	}
	if stFull.ClosureRows != stFull.FullClosure || st.FullClosure != stFull.FullClosure {
		t.Errorf("closure counts inconsistent: %+v vs %+v", stFull, st)
	}
	if st.ClosureRows > stFull.ClosureRows || st.DroppedHints == 0 {
		t.Errorf("minimisation did not shrink the closure: %+v -> %+v", stFull, st)
	}
	t.Logf("closure %d -> %d rows (%d hint refs dropped), %d chunks", stFull.ClosureRows, st.ClosureRows, st.DroppedHints, st.Chunks)
	for _, s := range []*Spec{full, sp} {
		if err := ValidateSpec(s); err != nil {
			t.Fatal(err)
		}
		// every kept row re-proves from its (possibly shortened) hints
		in := map[int64]int{}
		for _, c := range s.Chunks {
			for _, r := range c.Rows {
				in[r.E.Z] = r.E.L
				if len(c.Rows) > o.MaxRows || c.Level != Lits(r.E.Z) {
					t.Fatalf("chunk %s violates MaxRows/level", c.Name())
				}
			}
		}
		for _, c := range s.Chunks {
			for _, r := range c.Rows {
				var Q []Pair
				for _, h := range r.Hints {
					L, ok := in[h]
					if !ok {
						t.Fatalf("row %d: hint %d not kept", r.E.Z, h)
					}
					Q = append(Q, Pair{Z: h, L: L})
				}
				if !k.OkR(nil, Q, r.E) {
					t.Fatalf("row (%d, %d) does not re-prove from its hints", r.E.Z, r.E.L)
				}
			}
		}
	}
	// fail-closed options
	bad := map[string]func(*SpecOpts){
		"unit":      func(o *SpecOpts) { o.Unit = "X\naxiom bad : False" },
		"noRoot":    func(o *SpecOpts) { o.Root = nil },
		"rootZ":     func(o *SpecOpts) { r := *o.Root; r.Z = 0xf; o.Root = &r },
		"chunk":     func(o *SpecOpts) { o.ChunkSecs = 0 },
		"rows":      func(o *SpecOpts) { o.MaxRows = 0 },
		"edges":     func(o *SpecOpts) { o.Edges = edges342[:12:12]; o.Edges = append(o.Edges, [2]int{0, 1}) },
		"free":      func(o *SpecOpts) { o.Free = free[:10] },
		"dupPlan":   func(o *SpecOpts) { o.Plans = []*Plan{pl, pl} },
		"missing":   func(o *SpecOpts) { o.Root = rootPlanFor([]Pair{{Z: 0xf0, L: 6}}) },
		"badBound":  func(o *SpecOpts) { o.Root = rootPlanFor([]Pair{{Z: 0xf, L: 7}}) },
		"budgetNeg": func(o *SpecOpts) { o.MinBase = -1 },
	}
	for name, f := range bad {
		oo := o
		f(&oo)
		if _, _, err := k.AssembleSpec(tb, oo); err == nil {
			t.Errorf("AssembleSpec(%s) accepted", name)
		}
	}
}

func TestSelectFree64AndAutoPlan(t *testing.T) {
	t.Parallel()
	g := ParseGraph(edges342)
	for _, strat := range []string{"", "low-weight", "edge-diverse", "uniform", "ascending"} {
		f1, err := SelectFree64(g, strat, 42)
		if err != nil {
			t.Fatalf("SelectFree64(%q): %v", strat, err)
		}
		if err := ValidateFree(g, f1); err != nil {
			t.Fatalf("SelectFree64(%q) failed ValidateFree: %v", strat, err)
		}
		f2, err := SelectFree64(g, strat, 42)
		if err != nil {
			t.Fatalf("SelectFree64(%q) second call: %v", strat, err)
		}
		for i := range f1 {
			if f1[i] != f2[i] {
				t.Fatalf("SelectFree64(%q) not deterministic at %d: %d vs %d", strat, i, f1[i], f2[i])
			}
		}
	}
	if _, err := SelectFree64(g, "bogus", 0); err == nil {
		t.Fatalf("SelectFree64(bogus) accepted")
	}
	// Empty graph has 0 true inputs (< 64) -> must fail closed.
	if _, err := SelectFree64(Graph{}, "low-weight", 0); err == nil {
		t.Fatalf("SelectFree64(empty graph) accepted")
	}

	// SelectSpecialZs deterministically ranks 1-literal candidates using table hints.
	k := kernel342(t)
	tb := NewTable()
	for _, z := range AllMixed(2) {
		if err := tb.Put(&Entry{Z: z, L: 13}); err != nil {
			t.Fatal(err)
		}
	}
	spZs := SelectSpecialZs(k, tb, 15, 1, 3)
	if len(spZs) != 3 {
		t.Fatalf("SelectSpecialZs len = %d, want 3 (got %v)", len(spZs), spZs)
	}
	for _, z := range spZs {
		if Lits(z) != 1 || z >= 1024 {
			t.Errorf("expected positive 1-literal restriction, got Z=%d", z)
		}
	}
	// Fail-closed guards on AutoPlan options.
	baseAuto := AutoOpts{
		Unit:       "L_meta_T",
		Edges:      edges342,
		Hi:         9,
		Lo:         10, // skip table build
		SpecialL:   15,
		MaxSpecial: 1,
		SpecialCap: 16,
		RootCap:    16,
		Extra:      1,
		PieceNodes: 1000,
		ChunkSecs:  3.0,
		MaxRows:    64,
		Workers:    1,
	}
	badAuto := map[string]func(*AutoOpts){
		"emptyUnit":       func(o *AutoOpts) { o.Unit = "" },
		"injectUnit":      func(o *AutoOpts) { o.Unit = "L_meta\naxiom bad : False" },
		"badEdges":        func(o *AutoOpts) { o.Edges = nil },
		"badStrategy":     func(o *AutoOpts) { o.FreeStrategy = "bogus" },
		"badExtra":        func(o *AutoOpts) { o.Extra = 0 },
		"badRootCap":      func(o *AutoOpts) { o.RootCap = 0 },
		"badPiece":        func(o *AutoOpts) { o.PieceNodes = 0 },
		"badChunkSecs":    func(o *AutoOpts) { o.ChunkSecs = 0 },
		"badMaxRows":      func(o *AutoOpts) { o.MaxRows = 0 },
		"badMinBase":      func(o *AutoOpts) { o.MinBase = -1 },
		"badTableNodeLim": func(o *AutoOpts) { o.TableNodeLimit = -1 },
		"badTargetLim":    func(o *AutoOpts) { o.TargetLimit = -1 },
		"badTableLoZero":  func(o *AutoOpts) { o.Hi, o.Lo = 9, 0 },
		"badTableHi":      func(o *AutoOpts) { o.Hi, o.Lo = 11, 2 },
		"badTableNegCap":  func(o *AutoOpts) { o.Hi, o.Lo, o.TableCap = 9, 2, -1 },
		"badMaxSpec":      func(o *AutoOpts) { o.MaxSpecial = -1 },
		"badSpecL":        func(o *AutoOpts) { o.SpecialL = 0 },
		"badSpecCap":      func(o *AutoOpts) { o.SpecialCap = 0 },
		"dupSpecZ":        func(o *AutoOpts) { o.SpecialZs = []int64{4, 4} },
		"rootInSpecZ":     func(o *AutoOpts) { o.SpecialZs = []int64{0} },
		"tooManySpecZs":   func(o *AutoOpts) { o.SpecialZs = make([]int64, 65) },
		"badWorkers":      func(o *AutoOpts) { o.Workers = 0 },
	}
	for name, fn := range badAuto {
		oo := baseAuto
		fn(&oo)
		if _, _, err := AutoPlan(NewTable(), oo); err == nil {
			t.Errorf("AutoPlan(%s) accepted", name)
		}
	}

	// Stale/mismatched cached chunk row must fail closed under verifySpecChunks.
	staleSpec := &Spec{
		Chunks: []Chunk{{
			Level: 4,
			Idx:   0,
			Rows:  []Row{{E: Pair{Z: 0xf, L: MaxBound}}}, // impossible bound without hints
		}},
	}
	if err := verifySpecChunks(k, staleSpec, 500, 1); !errors.Is(err, ErrNotProvable) && !errors.Is(err, ErrBudgetExhausted) {
		t.Fatalf("verifySpecChunks(stale row) = %v, want ErrNotProvable or ErrBudgetExhausted", err)
	}
}
