package main

import (
	"context"
	"encoding/json"
	"math/bits"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

func TestAtMostExhaustive(t *testing.T) {
	const n = 4
	for limit := 0; limit <= n; limit++ {
		for mask := 0; mask < 1<<n; mask++ {
			var f formula
			vars := make([]int, n)
			for i := range vars {
				vars[i] = f.variable()
			}
			f.atMost(vars, limit)
			for i, v := range vars {
				if mask>>i&1 != 0 {
					f.add(v)
				} else {
					f.add(-v)
				}
			}
			_, sat, err := smallSAT(context.Background(), &f)
			want := bits.OnesCount(uint(mask)) <= limit
			if err != nil || sat != want {
				t.Fatalf("atMost(n=%d, limit=%d) mask=%04b: sat=%v err=%v, want %v", n, limit, mask, sat, err, want)
			}
		}
	}
}

func rawMinimaWithNotCap(n, bound, maxNot int) map[int]int {
	rows := 1 << n
	all := 1<<rows - 1
	wires := make([]int, n)
	minimum := map[int]int{0: 0}
	for i := range wires {
		for x := 0; x < rows; x++ {
			wires[i] |= (x >> i & 1) << x
		}
		minimum[wires[i]] = 0
	}
	var visit func([]int, int, int)
	visit = func(ws []int, depth, nots int) {
		if depth > bound {
			return
		}
		type nextVal struct {
			v       int
			addNots int
		}
		seen := map[nextVal]bool{{0, 0}: true, {all, 0}: true}
		for _, a := range ws {
			seen[nextVal{a, 0}] = true
			if nots < maxNot {
				seen[nextVal{all ^ a, 1}] = true
			}
			for _, b := range ws {
				seen[nextVal{a & b, 0}] = true
				seen[nextVal{a | b, 0}] = true
			}
		}
		for nv := range seen {
			if old, ok := minimum[nv.v]; !ok || depth < old {
				minimum[nv.v] = depth
			}
			visit(append(ws, nv.v), depth+1, nots+nv.addNots)
		}
	}
	visit(wires, 1, 0)
	return minimum
}

func TestMaxNotAgainstRawOracle(t *testing.T) {
	for _, maxNot := range []int{0, 1, 2} {
		minimum := rawMinimaWithNotCap(2, 3, maxNot)
		for mask := 0; mask < 16; mask++ {
			spec := specification{n: 2, labels: asTable(mask, 2)}
			size, known := minimum[mask]
			for k := 0; k <= 3; k++ {
				opts := searchOptions{hasMaxNot: true, maxNot: maxNot}
				r, err := synthesize(context.Background(), spec, k, opts, smallSAT)
				if err != nil || r.sat != (known && size <= k) {
					t.Fatalf("maxNot=%d mask=%d k=%d: %+v, %v; oracle size=%d known=%t", maxNot, mask, k, r, err, size, known)
				}
				if r.sat {
					if r.c.notCount() > maxNot {
						t.Fatalf("maxNot=%d mask=%d k=%d: witness used %d NOTs: %v", maxNot, mask, k, r.c.notCount(), r.c)
					}
					if x, err := spec.counterexample(context.Background(), k, r.c); err != nil || x >= 0 {
						t.Fatalf("invalid witness: %v x=%d err=%v", r.c, x, err)
					}
				}
			}
		}
	}
}

func TestMaxNotCLIAndCertManifest(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("fixture uses a POSIX shell wrapper")
	}
	tmp := t.TempDir()
	mockSolver := writeMockCadicalWrapper(t, tmp)

	// 1. Two-row NOT truth table: max-not=1 accepts 1-gate NOT; max-not=0 rejects it.
	var out, log strings.Builder
	code := run([]string{"-k", "1", "-max-not", "1", "-solver", mockSolver, "-"}, strings.NewReader("10"), &out, &log)
	if code != 0 || strings.TrimSpace(out.String()) != "⟨[⟨.not, [0]⟩], 1⟩" || !strings.Contains(log.String(), "SAT gates=1 max_not=1") {
		t.Fatalf("NOT max-not=1: code=%d out=%q log=%q", code, out.String(), log.String())
	}

	certDir := filepath.Join(tmp, "not-cap0-cert")
	out.Reset()
	log.Reset()
	code = run([]string{"-k", "1", "-max-not", "0", "-solver", mockSolver, "-cert-dir", certDir, "-"}, strings.NewReader("10"), &out, &log)
	if code != 1 || out.Len() != 0 || !strings.Contains(log.String(), "UNSAT bound=1 max_not=0 method=cegar") {
		t.Fatalf("NOT max-not=0: code=%d out=%q log=%q", code, out.String(), log.String())
	}
	var m certManifest
	b, err := os.ReadFile(filepath.Join(certDir, certManifestName))
	if err != nil {
		t.Fatal(err)
	}
	if err := json.Unmarshal(b, &m); err != nil {
		t.Fatal(err)
	}
	if m.Outcome != "unsat_cegar" || m.MaxNot == nil || *m.MaxNot != 0 {
		t.Fatalf("expected max_not=0 in manifest, got: %+v", m)
	}
	if m.CNFSHA256 != sha256File(t, filepath.Join(certDir, certCNFName)) || m.TraceSHA256 != sha256File(t, filepath.Join(certDir, certTraceName)) {
		t.Fatalf("digest mismatch on max-not=0 bundle: %+v", m)
	}

	// 2. XOR at k=4: max-not=1 is SAT (4 gates, 1 NOT); max-not=0 is UNSAT.
	out.Reset()
	log.Reset()
	code = run([]string{"-no-graph", "-k", "4", "-max-not", "1", "-solver", mockSolver, "-"}, strings.NewReader("0110"), &out, &log)
	if code != 0 || !strings.Contains(log.String(), "SAT gates=4 max_not=1 method=cegar") {
		t.Fatalf("XOR k=4 max-not=1: code=%d out=%q log=%q", code, out.String(), log.String())
	}

	// 3. Invalid negative max-not (< -1) is rejected with exit 2.
	out.Reset()
	log.Reset()
	if code := run([]string{"-k", "1", "-max-not", "-2", "-"}, strings.NewReader("10"), &out, &log); code != 2 {
		t.Fatalf("expected exit 2 for -max-not -2, got %d", code)
	}
}

func TestMaxNotIssue411ControlWithCadical(t *testing.T) {
	path, err := exec.LookPath("cadical")
	if err != nil {
		t.Skip("CaDiCaL is optional for the portable test suite")
	}
	const control = "000 1\n100 0\n010 1\n110 1\n001 1\n101 0\n011 1\n111 0\n"
	var out, log strings.Builder
	code := run([]string{"-examples", "-no-graph", "-k", "4", "-solver", path, "-"}, strings.NewReader(control), &out, &log)
	if code != 0 || !strings.Contains(log.String(), "SAT gates=4 method=cegar") || strings.Contains(log.String(), "max_not=") {
		t.Fatalf("uncapped control: code=%d out=%q log=%q", code, out.String(), log.String())
	}

	certDir := filepath.Join(t.TempDir(), "one-not-cert")
	out.Reset()
	log.Reset()
	code = run([]string{"-examples", "-no-graph", "-k", "4", "-max-not", "1", "-solver", path, "-cert-dir", certDir, "-"}, strings.NewReader(control), &out, &log)
	if code != 1 || !strings.Contains(log.String(), "UNSAT bound=4 max_not=1 method=cegar") {
		t.Fatalf("capped control: code=%d out=%q log=%q", code, out.String(), log.String())
	}
	var m certManifest
	b, err := os.ReadFile(filepath.Join(certDir, certManifestName))
	if err != nil {
		t.Fatal(err)
	}
	if err := json.Unmarshal(b, &m); err != nil {
		t.Fatal(err)
	}
	if m.Outcome != "unsat_cegar" || m.MaxNot == nil || *m.MaxNot != 1 {
		t.Fatalf("expected max_not=1 in manifest: %+v", m)
	}
}
