package main

import (
	"bytes"
	"encoding/json"
	"io"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"testing"
)

func fixture(name, slug string) CatalogEntry {
	return CatalogEntry{SchemaVersion: 1, DeclName: name, DeclKind: "lemma", Visibility: "public", Origin: "sublemma_proof", SourcePath: "proofs/" + slug + "/Solution.lean", LineCount: 12, StartLine: 1, EndLine: 12, TypeSignature: "(x : ℕ) : Nat.Prime x → x ≤ x", ConstantsUsed: []string{"Nat.Prime", "G.Adj", "x", "G.Adj"}, Axioms: []string{}, Imports: []string{}, LeanToolchain: "v4.33.1"}
}
func catalog(t *testing.T, es ...CatalogEntry) string {
	t.Helper()
	var b bytes.Buffer
	for _, e := range es {
		if err := json.NewEncoder(&b).Encode(e); err != nil {
			t.Fatal(err)
		}
	}
	return b.String()
}
func invoke(t *testing.T, data string, args ...string) string {
	t.Helper()
	var b bytes.Buffer
	if err := run(args, strings.NewReader(data), &b, io.Discard); err != nil {
		t.Fatal(err)
	}
	return b.String()
}
func reject(t *testing.T, data string, args ...string) {
	t.Helper()
	var b bytes.Buffer
	if err := run(args, strings.NewReader(data), &b, io.Discard); err == nil || b.Len() != 0 {
		t.Fatalf("accepted %q %v", data, args)
	}
}
func TestSimilarity(t *testing.T) {
	t.Parallel()
	a, b := fixture("A.first", "one"), fixture("B.second", "two")
	b.TypeSignature = "(n : ℕ) /- skip -/ : Nat.Prime n → n ≤ n"
	b.ConstantsUsed = []string{"Finset.univ", "G.Adj"}
	x, y := prepare(a), prepare(b)
	if x.sig != "( v0 : ℕ ) : Nat.Prime v0 → v0 ≤ v0" || similarity(x, y) != 1 || jaccard(x.constants, y.constants) != 1.0/3 {
		t.Fatal(x, y)
	}
	a.DeclName, b.DeclName = "A.aux", "B.aux"
	b.TypeSignature = ": Bool"
	b.ConstantsUsed = nil
	if similarity(prepare(a), prepare(b)) >= .45 {
		t.Fatal("generic name match")
	}
	a.TypeSignature, b.TypeSignature = "(x : ℕ) : ℕ", "(y : ℕ) : ℕ"
	if similarity(prepare(a), prepare(b)) >= .45 {
		t.Fatal("trivial signature match")
	}
}
func TestEligibility(t *testing.T) {
	t.Parallel()
	e := fixture("helper", "foo")
	for _, edit := range []func(*CatalogEntry){
		func(e *CatalogEntry) { e.HasSorry = true },
		func(e *CatalogEntry) { e.SourcePath = "Challenge.lean" },
		func(e *CatalogEntry) { e.SourcePath = "proofs/foo/Challenge.lean" },
		func(e *CatalogEntry) { e.DeclName = "main" },
		func(e *CatalogEntry) { e.DeclName = "X.main" },
		func(e *CatalogEntry) { e.Origin = "mathstore_own"; e.ArtifactKind = "genuine_disproof" },
		func(e *CatalogEntry) { e.DeclKind = "instance" },
	} {
		x := e
		edit(&x)
		if eligible(x, nil) {
			t.Fatal(x)
		}
	}
	other := e
	other.DeclName = "other"
	other.Visibility = "private"
	challenge := e
	challenge.SourcePath = "proofs/foo/Challenge.lean"
	r, err := rank([]candidate{prepare(e), prepare(other)}, 3, 10, .45)
	if err != nil || len(r.New) != 0 {
		t.Fatal(r, err)
	}
	s := invoke(t, catalog(t, e, other, challenge), "--format", "json")
	if !strings.Contains(s, `"eligible_entries": 2`) || strings.Contains(s, "cluster_id") {
		t.Fatal(s)
	}
	e.Origin = "mathstore_own"
	e.ArtifactKind = "genuine_disproof"
	e.AxiomsVerified = true
	e.SourcePath = "store#123"
	if !eligible(e, nil) || root(e) != "store" {
		t.Fatal(e)
	}
	e.Module = "M"
	if root(e) != "M" {
		t.Fatal(e)
	}
	e.ProblemID = "p"
	if root(e) != "p" {
		t.Fatal(e)
	}
}

func TestRankAndSchema(t *testing.T) {
	t.Parallel()
	var es []CatalogEntry
	for i, name := range []string{"alpha", "beta", "gamma", "delta", "library"} {
		a, b := fixture(name, "one"), fixture(name, "two")
		b.Visibility = "protected"
		b.LeanToolchain = "v4.35.0-rc2"
		switch i {
		case 2:
			a.LineCount = 68
		case 3:
			a.DeclKind, b.DeclKind = "def", "abbrev"
			b.LineCount = 35
		case 4:
			a.Origin = "sublemma_lemma"
			a.Module = "Sublemma.Library"
			a.SourcePath = "lemmas/Library.lean"
		}
		es = append(es, a, b)
	}
	data := catalog(t, es...)
	slices.Reverse(es)
	for _, format := range []string{"json", "markdown"} {
		args := []string{"--format", format}
		if invoke(t, data, args...) != invoke(t, catalog(t, es...), args...) {
			t.Fatal("unstable", format)
		}
	}
	md := invoke(t, data)
	if !strings.Contains(md, "lemmas/Library.lean:1-12") || !strings.Contains(md, "Already in") || !strings.Contains(md, "Port check required") {
		t.Fatal(md)
	}
	s := invoke(t, data, "--format", "json")
	var r Report
	if err := json.Unmarshal([]byte(s), &r); err != nil {
		t.Fatal(err)
	}
	if len(r.New) != 4 || len(r.Existing) != 1 || !r.Existing[0].Existing || r.New[0].Score != 62 || r.New[0].Saved != 68 || r.New[0].Reuse != 2 {
		t.Fatal(s)
	}
	for i, d := range []string{"templates/", "tools/", "lemmas/", "lemmas/"} {
		c := r.New[i]
		if c.Rank != i+1 || c.Dest != d || !c.Mismatch || c.Existing || c.Members[0].DeclName != []string{"gamma", "delta", "alpha", "beta"}[i] {
			t.Fatal(c)
		}
	}
	var raw map[string]any
	if err := json.Unmarshal([]byte(s), &raw); err != nil {
		t.Fatal(err)
	}
	check := func(m map[string]any, keys string) {
		for _, k := range strings.Fields(keys) {
			if m[k] == nil {
				t.Fatal(k)
			}
		}
	}
	check(raw, "schema_version total_entries_read eligible_entries excluded_entries min_similarity c_hdr c_call min_mdl_gain rejected_bloat_clusters rejected_tie_clusters rejected_below_threshold_clusters prevented_bloat_lines top_limit new_candidates already_in_lemmas_matches")
	c := raw["new_candidates"].([]any)[0].(map[string]any)
	check(c, "rank cluster_id pattern_summary already_in_lemmas reuse_count est_lines_saved mdl_score proposed_dest dest_rationale lean_toolchains toolchain_mismatch shared_constants normalized_signature avg_similarity members")
	check(c["members"].([]any)[0].(map[string]any), "decl_name decl_kind visibility origin problem_root source_path start_line end_line line_count lean_toolchain axioms_verified")
	if strings.Contains(invoke(t, "", "--format", "json"), "null") {
		t.Fatal("null array")
	}
	if err := json.Unmarshal([]byte(invoke(t, data, "--top", "1", "--format", "json")), &r); err != nil || len(r.New) != 1 || len(r.Existing) != 1 {
		t.Fatal(r, err)
	}
}
func TestInvalid(t *testing.T) {
	t.Parallel()
	const base = `{"schema_version":1,"decl_name":"x","origin":"sublemma_proof"`
	for _, tail := range []string{"", "}{}", `,"line_count":-1}`, `,"schema_version":1}`, `,"bad":1}`, `,"has_sorry":null}`, `,"constants_used":[null]}`, `,"line_count":true}`} {
		reject(t, base+tail)
	}
	for _, bad := range []string{"\n", "{", `{"schema_version":1,"decl_name":"x"}`, `{"origin":"mathstore_own","schema_version":1}`, strings.Replace(base, "1", "2", 1) + "}", strings.Replace(base, "sublemma_proof", "unknown", 1) + "}"} {
		reject(t, bad)
	}
	for _, args := range []string{"--format xml", "--top 0", "--min-sim NaN", "--min-sim Inf", "--min-sim 0", "--min-sim 1.5", "--top -2", "unexpected"} {
		reject(t, "", strings.Fields(args)...)
	}
	line := base + "}"
	for _, bounds := range [][3]int{{len(line) - 1, 100, 1}, {100, len(line) - 1, 1}, {100, 100, 0}} {
		if _, _, _, err := readCatalog(strings.NewReader(line), int64(bounds[0]), bounds[1], bounds[2], ScanOptions{}); err == nil {
			t.Fatal(bounds)
		}
	}
}
func TestFiles(t *testing.T) {
	t.Parallel()
	dir := t.TempDir()
	src := filepath.Join(dir, "catalog")
	md, js := src+".md", src+".json"
	must := func(err error) {
		t.Helper()
		if err != nil {
			t.Fatal(err)
		}
	}
	e := fixture("x", "p")
	e.Origin = "mathstore_own"
	e.HasSorry = true
	data := catalog(t, e)
	must(os.WriteFile(src, []byte(data), 0600))
	must(os.Symlink(src, src+".link"))
	must(os.Symlink(dir, src+".dir"))
	must(os.Link(src, src+".hard"))
	for _, p := range []string{src + ".link", src + ".dir/catalog", dir} {
		reject(t, "", "--in", p)
	}
	for _, flag := range []string{"--out-json", "--out-md"} {
		for _, p := range []string{src, src + ".hard"} {
			reject(t, "", "--in", src, flag, p, "--force")
		}
	}
	reject(t, data, "--out-md", md, "--out-json", dir+"/./catalog.md")
	reject(t, data, "--out-md", src, "--out-json", src+".hard", "--force")
	args := []string{"--in", src, "--out-md", md, "--out-json", js, "--summary"}
	var diag bytes.Buffer
	must(run(args, nil, io.Discard, &diag))
	if !json.Valid(diag.Bytes()) {
		t.Fatal(diag.String())
	}
	mode := func(p string, want os.FileMode) {
		fi, err := os.Stat(p)
		must(err)
		if fi.Mode().Perm() != want {
			t.Fatal(fi.Mode())
		}
	}
	mode(md, 0600)
	mode(js, 0600)
	reject(t, "", args...)
	must(os.Chmod(md, 0400))
	invoke(t, "", append(args, "--force")...)
	mode(md, 0400)
	invoke(t, "", "--out-json", js+".public")
	mode(js+".public", 0644)
	b, err := os.ReadFile(src)
	must(err)
	if string(b) != data {
		t.Fatal("input changed")
	}
}

func TestFixedSeedAndToolchains(t *testing.T) {
	t.Parallel()
	var rows []candidate
	// A-B and B-C clear the threshold, A-C has no overlap.
	for i, cs := range [][]string{{"A", "B"}, {"A", "B", "C", "D"}, {"C", "D"}} {
		e := fixture("aux", []string{"a", "b", "c"}[i])
		e.TypeSignature = ""
		e.ConstantsUsed = cs
		e.LeanToolchain = ""
		rows = append(rows, prepare(e))
	}
	r, err := rank(rows, 3, 10, .25)
	if err != nil || len(r.New) != 1 || r.New[0].Reuse != 2 || r.New[0].Mismatch || r.New[0].Chains == nil || !slices.Equal(r.New[0].Shared, []string{"A", "B"}) {
		t.Fatal(r, err)
	}
	for i := range rows {
		e := fixture("finite", string(rune(97+i)))
		e.ConstantsUsed = []string{"Finset.univ", "Decidable"}
		rows[i] = prepare(e)
	}
	c, err := cluster(rows, 1, .5, defaultMDL)
	if err != nil || c.Dest != "tools/" || c.Score != 17 || len(c.Shared) != 2 {
		t.Fatal(c, err)
	}
}

func TestMalformedAndBounds(t *testing.T) {
	t.Parallel()
	for _, arg := range []string{"--out-md=", "--out-json="} {
		reject(t, "", arg)
	}
	data := catalog(t, fixture("a", "a"))
	for _, bad := range []string{"\v", "\xff", "[]"} {
		reject(t, strings.TrimSpace(data)+bad)
	}
	if _, _, _, err := readCatalog(strings.NewReader(data), int64(len(data)), len(data)-1, 1, ScanOptions{}); err != nil {
		t.Fatal(err)
	}
}

func TestSparseCatalogAndOverflow(t *testing.T) {
	t.Parallel()
	a, b := fixture("one", "first"), fixture("two", "second")
	a.LeanToolchain, b.LeanToolchain = "", ""
	a.ConstantsUsed, b.ConstantsUsed = []string{}, []string{}
	s := invoke(t, catalog(t, a, b), "--format", "json", "--min-sim", "1")
	if strings.Contains(s, "null") || !strings.Contains(s, `"shared_constants": []`) || !strings.Contains(s, `"lean_toolchains": []`) {
		t.Fatal(s)
	}
	if strconv.IntSize == 64 {
		a.LineCount = int(^uint(0) >> 1)
		reject(t, catalog(t, a, b))
		b.LineCount = 0
		if !strings.Contains(invoke(t, catalog(t, a, b), "--format", "json"), `"mdl_score": 9223372036854775801`) {
			t.Fatal("valid maximum total rejected or miscounted")
		}
	}
}

func TestExcludeName(t *testing.T) {
	t.Parallel()
	for _, tc := range []struct {
		label    string
		args     []string
		excluded []string
	}{
		{"default", nil, []string{"main", "Foo.main", "solution", "Foo.solution"}},
		{"custom", []string{"--exclude-name", "main,helper"}, []string{"main", "Foo.main", "helper", "Ns.helper"}},
		{"trim and deduplicate", []string{"--exclude-name", " helper ,\thelper "}, []string{"helper", "Ns.helper"}},
		{"disabled", []string{"--exclude-name", ""}, nil},
	} {
		t.Run(tc.label, func(t *testing.T) {
			t.Parallel()
			for _, name := range []string{"main", "Foo.main", "solution", "Foo.solution", "helper", "Ns.helper", "domain", "main.other", "Solution"} {
				data := catalog(t, fixture(name, "one"))
				out := invoke(t, data, append([]string{"--format", "json"}, tc.args...)...)
				var report Report
				if err := json.Unmarshal([]byte(out), &report); err != nil {
					t.Fatal(err)
				}
				want := 1
				if slices.Contains(tc.excluded, name) {
					want = 0
				}
				if report.Eligible != want {
					t.Errorf("%s: eligible = %d, want %d", name, report.Eligible, want)
				}
			}
		})
	}
}

func TestInvalidExcludeName(t *testing.T) {
	t.Parallel()
	for _, value := range []string{"main,", ",solution", "main,,solution", "   ", "Foo.bar", "a b", "a\u2003b", "main, ,helper"} {
		var out bytes.Buffer
		err := run([]string{"--exclude-name", value}, strings.NewReader(""), &out, io.Discard)
		if err == nil || !strings.Contains(err.Error(), "--exclude-name") || out.Len() != 0 {
			t.Errorf("value %q: error %v, output %q", value, err, out.String())
		}
	}
}

func TestSingleUse(t *testing.T) {
	t.Parallel()
	for _, cfg := range []MDLConfig{defaultMDL, {1, 0, 1}, {8, 2, 1}, {0, 0, 0}} {
		gain, err := mdlGain(12, 12, 1, cfg)
		if err != nil || gain != -(cfg.CHdr+cfg.CCall) {
			t.Fatal(cfg, gain, err)
		}
	}
	r := scanJSON(t, catalog(t, fixture("one", "a")), "-gamma", "0", "-c-hdr", "0", "-c-call", "0")
	if len(r.New) != 0 || r.RejectedBloatClusters+r.RejectedTieClusters+r.RejectedBelowThresholdClusters != 0 {
		t.Fatal(r)
	}
}

func scanJSON(t *testing.T, data string, args ...string) Report {
	t.Helper()
	var r Report
	if err := json.Unmarshal([]byte(invoke(t, data, append(args, "-format", "json")...)), &r); err != nil {
		t.Fatal(err)
	}
	return r
}

func TestPromotion(t *testing.T) {
	t.Parallel()
	a, b := fixture("copy", "a"), fixture("copy", "b")
	for _, tc := range []struct {
		lines                        int
		args                         []string
		want                         MDLConfig
		promoted, bloat, ties, below int
		prevented                    int64
	}{
		{3, nil, defaultMDL, 0, 1, 0, 0, 3},
		{3, []string{"-c-hdr", "8", "-c-call", "2"}, MDLConfig{8, 2, 1}, 0, 1, 0, 0, 9},
		{6, nil, defaultMDL, 0, 0, 1, 0, 0},
		{6, []string{"-gamma", "0"}, MDLConfig{4, 1, 0}, 1, 0, 0, 0, 0},
		{6, []string{"-min-mdl-gain", "0"}, MDLConfig{4, 1, 0}, 1, 0, 0, 0, 0},
		{8, []string{"-min-mdl-gain", "5"}, MDLConfig{4, 1, 5}, 0, 0, 0, 1, 0},
	} {
		a.LineCount, b.LineCount = tc.lines, tc.lines
		r := scanJSON(t, catalog(t, a, b), tc.args...)
		if r.MDLConfig != tc.want || len(r.New) != tc.promoted || len(r.Existing) != 0 || r.RejectedBloatClusters != tc.bloat || r.RejectedTieClusters != tc.ties || r.RejectedBelowThresholdClusters != tc.below || r.PreventedBloatLines != tc.prevented || (tc.promoted == 1 && r.New[0].Score != 0) {
			t.Fatalf("%+v: %+v", tc, r)
		}
	}
	// Two members share a non-seed root. All three pay call costs.
	a.Origin = "sublemma_lemma"
	r := scanJSON(t, catalog(t, a, b, b), "-gamma", "9", "-min-mdl-gain", "9")
	if len(r.Existing) != 1 || r.Existing[0].Score != 9 || r.Existing[0].Reuse != 2 {
		t.Fatal(r)
	}
	r = scanJSON(t, catalog(t, a, b, b), "-gamma", "10")
	if len(r.Existing) != 0 || r.RejectedBelowThresholdClusters != 1 {
		t.Fatal(r)
	}
}

func TestInvalidMDL(t *testing.T) {
	t.Parallel()
	for _, flag := range []string{"-c-hdr", "-c-call", "-min-mdl-gain", "-gamma"} {
		reject(t, "", flag, "-1")
	}
	reject(t, "", "-min-mdl-gain", "2", "-gamma", "3")
	reject(t, "", "-gamma", "3", "-min-mdl-gain", "1")
	a, b := fixture("first", "a"), fixture("first", "b")
	const maxValue = "9223372036854775807"
	reject(t, catalog(t, a, b), "-c-call", maxValue)
	reject(t, catalog(t, a, b), "-c-hdr", maxValue)
	c, d := fixture("second", "a"), fixture("second", "b")
	reject(t, catalog(t, a, b, c, d), "-c-hdr", maxValue, "-c-call", "0")
}

func TestTheorem3(t *testing.T) {
	t.Parallel()
	// Gross savings T-m by member count from mathematical#2782, seed 2771.
	// Use preformed groups since the model also includes same-root copies.
	var pairs []int
	for i, n := range []int{18, 18, 29, 24, 37, 28, 33, 8, 5} {
		for range n {
			pairs = append(pairs, i+2)
		}
	}
	savings := map[int][]int{
		2: pairs,
		3: {12, 12, 13, 14, 14, 14, 14, 14, 15, 16, 16, 16, 16, 17, 17, 17, 18, 18, 19, 19,
			20, 20, 20, 20, 20, 21, 22, 22, 22, 22, 23, 24, 24, 24, 25, 25, 25, 25, 26, 26,
			26, 27, 28, 28, 28, 28, 28, 28, 28, 28, 29, 30, 30, 30, 30, 30, 30, 31, 31, 31,
			32, 32, 33, 34, 34, 34, 34, 34, 34, 34, 34, 35, 36, 36, 36, 36, 36, 37, 37, 38},
		4: {36, 39, 45, 45, 45, 47, 53, 54, 54, 56, 69, 72, 72, 75, 75, 77, 78, 81, 81, 84,
			84, 84, 87, 87, 89, 90, 90, 92, 98, 98, 101, 104, 105, 105, 107, 111, 112, 118, 120, 120},
		10: {460, 477, 600, 737, 791, 792, 792, 799, 927, 1008},
	}
	for _, tc := range []struct {
		hdr, call                 int64
		promoted, losses, ties    int
		prevented, oldNet, newNet int64
	}{
		{1, 0, 330, 0, 0, 0, 13465, 13465},
		{2, 1, 265, 36, 29, 54, 12235, 12289},
		{4, 1, 204, 89, 37, 208, 11575, 11783},
		{4, 2, 143, 154, 33, 488, 10675, 11163},
		{8, 2, 122, 203, 5, 1275, 9355, 10630},
	} {
		r := Report{MDLConfig: MDLConfig{tc.hdr, tc.call, 1}}
		for k, values := range savings {
			for i, saved := range values {
				group := make([]candidate, k)
				group[1].LineCount = saved // zero minimum preserves T-m
				if err := r.addGroup(group, i+1, 1); err != nil {
					t.Fatal(err)
				}
			}
		}
		var net int64
		for _, c := range r.New {
			net += c.Score
		}
		if len(r.New) != tc.promoted || r.RejectedBloatClusters != tc.losses || r.RejectedTieClusters != tc.ties || r.PreventedBloatLines != tc.prevented || net != tc.newNet || net-r.PreventedBloatLines != tc.oldNet {
			t.Fatalf("%+v: promoted %d, losses %d, ties %d, prevented %d, net %d", tc, len(r.New), r.RejectedBloatClusters, r.RejectedTieClusters, r.PreventedBloatLines, net)
		}
	}
}
