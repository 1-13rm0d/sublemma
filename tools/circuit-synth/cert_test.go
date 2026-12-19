package main

import (
	"bufio"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"testing"
)

func sha256File(t *testing.T, path string) string {
	t.Helper()
	b, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	sum := sha256.Sum256(b)
	return hex.EncodeToString(sum[:])
}

func TestDecisiveRowsOrderInCEGAR(t *testing.T) {
	spec := specification{n: 2, labels: asTable(6, 2)}
	r, err := synthesize(context.Background(), spec, 3, searchOptions{}, smallSAT)
	if err != nil || r.sat || r.method != "cegar" {
		t.Fatalf("unexpected XOR k=3 result: %+v, %v", r, err)
	}
	if len(r.rowOrder) != 4 || r.rowOrder[0] != 0 || r.rowOrder[1] != 3 || r.rowOrder[2] != 1 {
		t.Fatalf("unexpected decisive row order: %v", r.rowOrder)
	}
	if r.vars <= 0 || r.clauses <= 0 {
		t.Fatalf("expected positive CNF dimensions, got vars=%d clauses=%d", r.vars, r.clauses)
	}
	if got := spec.rowBits(1); got != "10" {
		t.Fatalf("wire-0-first rowBits(1) = %q, want 10", got)
	}
}

func TestCertExportCEGARAndPreSolverAndControls(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("fixture uses POSIX shell scripts")
	}
	tmp := t.TempDir()

	// Fake solver that checks --no-binary --lrat and writes a dummy LRAT proof.
	lratSolver := filepath.Join(tmp, "lrat-solver")
	lratScript := `#!/bin/sh
if [ "$#" -ne 5 ] || [ "$1" != "-q" ] || [ "$2" != "--no-binary" ] || [ "$3" != "--lrat" ]; then
  echo "bad args: $*" >&2
  exit 2
fi
printf '1 0 0\n' > "$5"
echo 's UNSATISFIABLE'
exit 20
`
	if err := os.WriteFile(lratSolver, []byte(lratScript), 0o755); err != nil {
		t.Fatal(err)
	}

	// 1. CEGAR UNSAT with -cert-dir writes decisive.cnf, decisive.lrat, manifest.json.
	cegarDir := filepath.Join(tmp, "cegar-cert")
	var out, log strings.Builder
	code := run([]string{"-no-graph", "-k", "3", "-solver", lratSolver, "-cert-dir", cegarDir, "-"}, strings.NewReader("0110"), &out, &log)
	if code != 1 || out.Len() != 0 || !strings.Contains(log.String(), "UNSAT bound=3 method=cegar") {
		t.Fatalf("cegar UNSAT: code=%d out=%q log=%q", code, out.String(), log.String())
	}
	var m certManifest
	mBytes, err := os.ReadFile(filepath.Join(cegarDir, certManifestName))
	if err != nil {
		t.Fatal(err)
	}
	if err := json.Unmarshal(mBytes, &m); err != nil {
		t.Fatal(err)
	}
	if m.Outcome != "unsat_cegar" || m.Method != "cegar" || m.Bound != 3 || m.Inputs != 2 || m.TotalRows != 4 || m.Sparse {
		t.Fatalf("unexpected manifest: %+v", m)
	}
	if m.SolverCalls != 1 || len(m.DecisiveRows) != 3 {
		t.Fatalf("unexpected solver calls / decisive rows: %+v", m)
	}
	if m.DecisiveRows[0] != (certRow{Index: 0, Inputs: "00", Output: 0}) ||
		m.DecisiveRows[1] != (certRow{Index: 3, Inputs: "11", Output: 0}) ||
		m.DecisiveRows[2] != (certRow{Index: 1, Inputs: "10", Output: 1}) {
		t.Fatalf("unexpected decisive_rows order: %+v", m.DecisiveRows)
	}
	if m.ToolsetRevision == "" {
		t.Fatal("missing toolset_revision")
	}
	cnfPath := filepath.Join(cegarDir, certCNFName)
	tracePath := filepath.Join(cegarDir, certTraceName)
	if m.CNFFile != certCNFName || m.CNFSHA256 != sha256File(t, cnfPath) {
		t.Fatalf("CNF digest mismatch: %+v", m)
	}
	if m.TraceFormat != "lrat" || m.TraceFile != certTraceName || m.TraceSHA256 != sha256File(t, tracePath) {
		t.Fatalf("trace digest mismatch: %+v", m)
	}
	cnfRaw, err := os.ReadFile(cnfPath)
	if err != nil {
		t.Fatal(err)
	}
	wantHeader := fmt.Sprintf("p cnf %d %d\n", m.CNFVars, m.CNFClauses)
	if !strings.HasPrefix(string(cnfRaw), wantHeader) {
		t.Fatalf("CNF header mismatch: want prefix %q", wantHeader)
	}

	// 2. Reusing an existing cert-dir containing manifest.json, decisive.cnf,
	// decisive.lrat, or a regular file path is refused preflight without overwriting.
	for _, tc := range []struct {
		name       string
		wantSubstr string
		setup      func() (dir, sentinelFile, sentinelWant string, noManifest bool)
	}{
		{
			name:       "existing-bundle",
			wantSubstr: "already contains " + certManifestName,
			setup: func() (string, string, string, bool) {
				return cegarDir, filepath.Join(cegarDir, certManifestName), string(mBytes), false
			},
		},
		{
			name:       "regular-file",
			wantSubstr: "not a directory",
			setup: func() (string, string, string, bool) {
				p := filepath.Join(tmp, "not-a-dir")
				if err := os.WriteFile(p, []byte("keep"), 0o644); err != nil {
					t.Fatal(err)
				}
				return p, p, "keep", false
			},
		},
		{
			name:       "standalone-cnf",
			wantSubstr: "already contains " + certCNFName,
			setup: func() (string, string, string, bool) {
				d := filepath.Join(tmp, "has-cnf")
				if err := os.Mkdir(d, 0o755); err != nil {
					t.Fatal(err)
				}
				p := filepath.Join(d, certCNFName)
				if err := os.WriteFile(p, []byte("p cnf 0 0\n"), 0o644); err != nil {
					t.Fatal(err)
				}
				return d, p, "p cnf 0 0\n", true
			},
		},
		{
			name:       "standalone-lrat",
			wantSubstr: "already contains " + certTraceName,
			setup: func() (string, string, string, bool) {
				d := filepath.Join(tmp, "has-lrat")
				if err := os.Mkdir(d, 0o755); err != nil {
					t.Fatal(err)
				}
				p := filepath.Join(d, certTraceName)
				if err := os.WriteFile(p, []byte("1 0 0\n"), 0o644); err != nil {
					t.Fatal(err)
				}
				return d, p, "1 0 0\n", true
			},
		},
	} {
		target, sentinelFile, sentinelWant, noManifest := tc.setup()
		out.Reset()
		log.Reset()
		if code := run([]string{"-no-graph", "-k", "3", "-solver", "/missing-cadical-fixture", "-cert-dir", target, "-"}, strings.NewReader("0110"), &out, &log); code != 2 || strings.Contains(log.String(), "UNKNOWN") || !strings.Contains(log.String(), tc.wantSubstr) {
			t.Fatalf("%s: expected preflight refusal %q, got code=%d log=%q", tc.name, tc.wantSubstr, code, log.String())
		}
		got, err := os.ReadFile(sentinelFile)
		if err != nil || string(got) != sentinelWant {
			t.Fatalf("%s: sentinel modified: got=%q err=%v", tc.name, got, err)
		}
		if noManifest {
			if _, err := os.Stat(filepath.Join(target, certManifestName)); !os.IsNotExist(err) {
				t.Fatalf("%s: unexpected manifest.json created", tc.name)
			}
		}
	}

	// 3. Symlink cert-dir (including trailing slash) is refused.
	linkDir := filepath.Join(tmp, "cert-link")
	emptyTarget := filepath.Join(tmp, "empty-target")
	if err := os.Mkdir(emptyTarget, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(emptyTarget, linkDir); err != nil {
		t.Fatal(err)
	}
	for _, candidate := range []string{linkDir, linkDir + string(filepath.Separator)} {
		out.Reset()
		log.Reset()
		if code := run([]string{"-no-graph", "-k", "3", "-solver", lratSolver, "-cert-dir", candidate, "-"}, strings.NewReader("0110"), &out, &log); code != 2 {
			t.Fatalf("expected refusal on symlink cert-dir %q, got code=%d log=%q", candidate, code, log.String())
		}
	}

	// 4. Pre-solver UNSAT (zero-gate and support) writes manifest.json with unsat_pre_solver and no CNF/LRAT.
	for _, tc := range []struct {
		name, table, wantMethod string
		k                       int
	}{
		{"zero-gate", "1", "zero-gate", 0},
		{"support", "01101001", "support", 1},
	} {
		dir := filepath.Join(tmp, "pre-"+tc.name)
		out.Reset()
		log.Reset()
		code := run([]string{"-no-graph", "-k", fmt.Sprint(tc.k), "-solver", "/missing-cadical-fixture", "-cert-dir", dir, "-"}, strings.NewReader(tc.table), &out, &log)
		if code != 1 || !strings.Contains(log.String(), "method="+tc.wantMethod) {
			t.Fatalf("%s: code=%d log=%q", tc.name, code, log.String())
		}
		var pm certManifest
		b, err := os.ReadFile(filepath.Join(dir, certManifestName))
		if err != nil {
			t.Fatalf("%s: missing manifest: %v", tc.name, err)
		}
		if err := json.Unmarshal(b, &pm); err != nil {
			t.Fatal(err)
		}
		if pm.Outcome != "unsat_pre_solver" || pm.Method != tc.wantMethod || pm.SolverCalls != 0 || pm.CNFFile != "" || pm.TraceFile != "" {
			t.Fatalf("%s: unexpected pre-solver manifest: %+v", tc.name, pm)
		}
		if _, err := os.Stat(filepath.Join(dir, certCNFName)); !os.IsNotExist(err) {
			t.Fatalf("%s: unexpected decisive.cnf", tc.name)
		}
		if _, err := os.Stat(filepath.Join(dir, certTraceName)); !os.IsNotExist(err) {
			t.Fatalf("%s: unexpected decisive.lrat", tc.name)
		}
	}

	// 5. SAT run leaves no certificate artifacts.
	satDir := filepath.Join(tmp, "sat-cert")
	out.Reset()
	log.Reset()
	if code := run([]string{"-k", "1", "-solver", "/missing-cadical-fixture", "-cert-dir", satDir, "-"}, strings.NewReader("0001"), &out, &log); code != 0 {
		t.Fatalf("SAT run: code=%d log=%q", code, log.String())
	}
	if _, err := os.Stat(satDir); !os.IsNotExist(err) {
		t.Fatalf("SAT run should not create cert-dir, got err=%v", err)
	}

	// 6. Inconclusive run (solver exits 20 without writing a non-empty LRAT trace) leaves no artifacts.
	emptyTraceSolver := filepath.Join(tmp, "empty-trace-solver")
	if err := os.WriteFile(emptyTraceSolver, []byte("#!/bin/sh\necho 's UNSATISFIABLE'\nexit 20\n"), 0o755); err != nil {
		t.Fatal(err)
	}
	incDir := filepath.Join(tmp, "inconclusive-cert")
	out.Reset()
	log.Reset()
	code = run([]string{"-no-graph", "-k", "3", "-solver", emptyTraceSolver, "-cert-dir", incDir, "-"}, strings.NewReader("0110"), &out, &log)
	if code != 2 || !strings.Contains(log.String(), "UNKNOWN") {
		t.Fatalf("empty-trace run: code=%d log=%q", code, log.String())
	}
	if _, err := os.Stat(incDir); !os.IsNotExist(err) {
		t.Fatalf("inconclusive run created cert-dir: err=%v", err)
	}

	// 7. Omitting -cert-dir preserves exact legacy 2-arg solver invocation (-q <cnf>).
	legacySolver := filepath.Join(tmp, "legacy-solver")
	legacyScript := `#!/bin/sh
if [ "$#" -ne 2 ] || [ "$1" != "-q" ]; then
  echo "unexpected args: $*" >&2
  exit 2
fi
echo 's UNSATISFIABLE'
exit 20
`
	if err := os.WriteFile(legacySolver, []byte(legacyScript), 0o755); err != nil {
		t.Fatal(err)
	}
	out.Reset()
	log.Reset()
	if code := run([]string{"-no-graph", "-k", "3", "-solver", legacySolver, "-"}, strings.NewReader("0110"), &out, &log); code != 1 {
		t.Fatalf("legacy solver without -cert-dir: code=%d log=%q", code, log.String())
	}
}

func TestCertExportRealCadicalIfAvailable(t *testing.T) {
	path, err := exec.LookPath("cadical")
	if err != nil {
		t.Skip("CaDiCaL is optional for the portable test suite")
	}
	certDir := filepath.Join(t.TempDir(), "xor-k3")
	var out, log strings.Builder
	code := run([]string{"-no-graph", "-k", "3", "-solver", path, "-cert-dir", certDir, "-"}, strings.NewReader("0110"), &out, &log)
	if code != 1 || !strings.Contains(log.String(), "UNSAT bound=3 method=cegar") {
		t.Fatalf("real cadical XOR k=3: code=%d out=%q log=%q", code, out.String(), log.String())
	}
	var m certManifest
	b, err := os.ReadFile(filepath.Join(certDir, certManifestName))
	if err != nil {
		t.Fatal(err)
	}
	if err := json.Unmarshal(b, &m); err != nil {
		t.Fatal(err)
	}
	if m.Outcome != "unsat_cegar" || m.CNFSHA256 != sha256File(t, filepath.Join(certDir, certCNFName)) || m.TraceSHA256 != sha256File(t, filepath.Join(certDir, certTraceName)) {
		t.Fatalf("unexpected real cadical manifest: %+v", m)
	}
}

func TestHelperMockCadical(t *testing.T) {
	if os.Getenv("CIRCUIT_SYNTH_MOCK_CADICAL") != "1" {
		return
	}
	sep := -1
	for i, arg := range os.Args {
		if arg == "--" {
			sep = i
			break
		}
	}
	if sep < 0 {
		os.Exit(2)
	}
	args := os.Args[sep+1:]
	var cnfPath, tracePath string
	switch {
	case len(args) == 2 && args[0] == "-q":
		cnfPath = args[1]
	case len(args) == 5 && args[0] == "-q" && args[1] == "--no-binary" && args[2] == "--lrat":
		cnfPath, tracePath = args[3], args[4]
	default:
		fmt.Fprintf(os.Stderr, "unexpected mock args: %v\n", args)
		os.Exit(2)
	}
	raw, err := os.ReadFile(cnfPath)
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(2)
	}
	var f formula
	scan := bufio.NewScanner(strings.NewReader(string(raw)))
	for scan.Scan() {
		fields := strings.Fields(scan.Text())
		if len(fields) == 0 || fields[0] == "c" {
			continue
		}
		if fields[0] == "p" && len(fields) == 4 && fields[1] == "cnf" {
			f.vars, err = strconv.Atoi(fields[2])
			if err != nil {
				os.Exit(2)
			}
			continue
		}
		for _, tok := range fields {
			v, err := strconv.Atoi(tok)
			if err != nil {
				os.Exit(2)
			}
			f.data = append(f.data, v)
			if v == 0 {
				f.clauses++
			}
		}
	}
	model, sat, err := smallSAT(context.Background(), &f)
	if err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(2)
	}
	if sat {
		if tracePath != "" {
			_ = os.WriteFile(tracePath, []byte("c non-final sat trace\n"), 0o644)
		}
		fmt.Println("s SATISFIABLE")
		fmt.Print("v")
		for i := 1; i <= f.vars; i++ {
			if model[i] > 0 {
				fmt.Printf(" %d", i)
			} else {
				fmt.Printf(" -%d", i)
			}
		}
		fmt.Println(" 0")
		os.Exit(10)
	}
	if tracePath != "" {
		if err := os.WriteFile(tracePath, []byte("1 0 0\n"), 0o644); err != nil {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(2)
		}
	}
	fmt.Println("s UNSATISFIABLE")
	os.Exit(20)
}

func writeMockCadicalWrapper(t *testing.T, dir string) string {
	t.Helper()
	exe, err := os.Executable()
	if err != nil {
		t.Fatal(err)
	}
	quoted := "'" + strings.ReplaceAll(exe, "'", "'\\''") + "'"
	wrapper := filepath.Join(dir, "mock-cadical")
	script := "#!/bin/sh\nCIRCUIT_SYNTH_MOCK_CADICAL=1 exec " + quoted + " -test.run='^TestHelperMockCadical$' -- \"$@\"\n"
	if err := os.WriteFile(wrapper, []byte(script), 0o755); err != nil {
		t.Fatal(err)
	}
	return wrapper
}

func TestCertExportCEGARMultiCallSATAndSparseExamples(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("fixture uses a POSIX shell wrapper")
	}
	tmp := t.TempDir()
	mockSolver := writeMockCadicalWrapper(t, tmp)

	// 1. Multi-call CEGAR UNSAT on XOR k=3: exercises SAT -> refinement -> UNSAT.
	unsatDir := filepath.Join(tmp, "xor-k3-multi")
	var out, log strings.Builder
	code := run([]string{"-no-graph", "-k", "3", "-solver", mockSolver, "-cert-dir", unsatDir, "-"}, strings.NewReader("0110"), &out, &log)
	if code != 1 || out.Len() != 0 || !strings.Contains(log.String(), "UNSAT bound=3 method=cegar") {
		t.Fatalf("multi-call CEGAR UNSAT: code=%d out=%q log=%q", code, out.String(), log.String())
	}
	var m certManifest
	b, err := os.ReadFile(filepath.Join(unsatDir, certManifestName))
	if err != nil {
		t.Fatal(err)
	}
	if err := json.Unmarshal(b, &m); err != nil {
		t.Fatal(err)
	}
	if m.Outcome != "unsat_cegar" || m.SolverCalls < 2 || len(m.DecisiveRows) != 4 {
		t.Fatalf("expected multi-call refinement on all 4 XOR rows: %+v", m)
	}
	if m.CNFSHA256 != sha256File(t, filepath.Join(unsatDir, certCNFName)) || m.TraceSHA256 != sha256File(t, filepath.Join(unsatDir, certTraceName)) {
		t.Fatalf("digest mismatch on multi-call bundle: %+v", m)
	}
	traceBytes, err := os.ReadFile(filepath.Join(unsatDir, certTraceName))
	if err != nil || string(traceBytes) != "1 0 0\n" {
		t.Fatalf("decisive.lrat did not come from final UNSAT call: got=%q err=%v", traceBytes, err)
	}
	cnfBytes, err := os.ReadFile(filepath.Join(unsatDir, certCNFName))
	if err != nil || !strings.HasPrefix(string(cnfBytes), fmt.Sprintf("p cnf %d %d\n", m.CNFVars, m.CNFClauses)) {
		t.Fatalf("decisive.cnf header mismatch: err=%v", err)
	}

	// 2. Full CEGAR SAT on XOR k=4 with -no-graph and -cert-dir leaves no artifacts.
	satDir := filepath.Join(tmp, "xor-k4-sat")
	out.Reset()
	log.Reset()
	code = run([]string{"-no-graph", "-k", "4", "-solver", mockSolver, "-cert-dir", satDir, "-"}, strings.NewReader("0110"), &out, &log)
	if code != 0 || !strings.Contains(log.String(), "SAT gates=4 method=cegar") || strings.TrimSpace(out.String()) == "" {
		t.Fatalf("CEGAR SAT: code=%d out=%q log=%q", code, out.String(), log.String())
	}
	if _, err := os.Stat(satDir); !os.IsNotExist(err) {
		t.Fatalf("CEGAR SAT should not create cert-dir, got err=%v", err)
	}

	// 3. Incomplete 3-input sparse -examples + -prune-reapplications CEGAR UNSAT
	// in non-dense row order records sparse=true, prune_reapplications=true,
	// TotalRows < 2^Inputs, and wire-0-first sparse decisive_rows.
	sparseXOR := "010 1\n000 0\n100 1\n110 0\n"
	sparseDir := filepath.Join(tmp, "sparse-cegar")
	out.Reset()
	log.Reset()
	code = run([]string{"-examples", "-prune-reapplications", "-k", "3", "-solver", mockSolver, "-cert-dir", sparseDir, "-"}, strings.NewReader(sparseXOR), &out, &log)
	if code != 1 || !strings.Contains(log.String(), "UNSAT bound=3 method=cegar") {
		t.Fatalf("sparse CEGAR UNSAT: code=%d log=%q", code, log.String())
	}
	var sm certManifest
	sb, err := os.ReadFile(filepath.Join(sparseDir, certManifestName))
	if err != nil {
		t.Fatal(err)
	}
	if err := json.Unmarshal(sb, &sm); err != nil {
		t.Fatal(err)
	}
	if sm.Outcome != "unsat_cegar" || !sm.Sparse || !sm.PruneReapplications || sm.Inputs != 3 || sm.TotalRows != 4 || len(sm.DecisiveRows) != 4 {
		t.Fatalf("unexpected sparse CEGAR manifest: %+v", sm)
	}
	wantSparseRows := []certRow{
		{Index: 0, Inputs: "010", Output: 1},
		{Index: 3, Inputs: "110", Output: 0},
		{Index: 1, Inputs: "000", Output: 0},
		{Index: 2, Inputs: "100", Output: 1},
	}
	for i, wantRow := range wantSparseRows {
		if sm.DecisiveRows[i] != wantRow {
			t.Fatalf("sparse decisive_rows[%d] = %+v, want %+v", i, sm.DecisiveRows[i], wantRow)
		}
	}

	// 4. Sparse -examples pre-solver support UNSAT emits unsat_pre_solver with sparse=true.
	sparseSupport := "000 0\n100 1\n010 1\n001 1\n"
	supportDir := filepath.Join(tmp, "sparse-support")
	out.Reset()
	log.Reset()
	code = run([]string{"-examples", "-k", "1", "-solver", "/missing-cadical-fixture", "-cert-dir", supportDir, "-"}, strings.NewReader(sparseSupport), &out, &log)
	if code != 1 || !strings.Contains(log.String(), "UNSAT bound=1 method=support") {
		t.Fatalf("sparse support UNSAT: code=%d log=%q", code, log.String())
	}
	var supm certManifest
	supb, err := os.ReadFile(filepath.Join(supportDir, certManifestName))
	if err != nil {
		t.Fatal(err)
	}
	if err := json.Unmarshal(supb, &supm); err != nil {
		t.Fatal(err)
	}
	if supm.Outcome != "unsat_pre_solver" || supm.Method != "support" || !supm.Sparse || supm.SolverCalls != 0 {
		t.Fatalf("unexpected sparse support manifest: %+v", supm)
	}
}
