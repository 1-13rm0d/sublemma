package main

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

const exampleCNF = "p cnf 2 3\n1 1 0\n-1 2 0\n-2 0\n"

func packCase(t *testing.T, cnf, trace string, opts ...string) (string, error) {
	t.Helper()
	dir := t.TempDir()
	c, p := filepath.Join(dir, "input.cnf"), filepath.Join(dir, "proof.lrat")
	if err := os.WriteFile(c, []byte(cnf), 0600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(p, []byte(trace), 0600); err != nil {
		t.Fatal(err)
	}
	var out bytes.Buffer
	err := run(append(opts, c, p), &out)
	return out.String(), err
}
func TestSparseIDsRepeatedLiteralsAndSegments(t *testing.T) {
	small := "4 2 0 1 2 0\n5 0 4 3 0\n"
	// Both the gap and the integer width can be large on merged LRAT traces.
	sparse := "90000000000000 2 0 1 2 0\n90000000000000 d 1 0\n90000000000001 0 90000000000000 3 0\n"
	for _, opt := range [][]string{nil, {"-seg", "1", "-rank", "-chunk", "1"}, {"-standalone"}} {
		a, err := packCase(t, exampleCNF, small, opt...)
		if err != nil {
			t.Fatal(err)
		}
		b, err := packCase(t, exampleCNF, sparse, opt...)
		if err != nil || a != b {
			t.Fatalf("renumbering changed output: %v", err)
		}
		if !strings.Contains(a, "theorem unsat") {
			t.Fatal("missing unsat theorem")
		}
	}
}
func TestRejectsDamagedTrace(t *testing.T) {
	cases := []string{
		"4 2 0 1 2 0\n",            // incomplete
		"4 0 2 3 0\n",              // nonunit first hint
		"4 0 1 0\n",                // no conflict
		"4 0 5 0\n",                // future or missing identifier
		"4 2 0 1 2 0\n4 0 4 3 0\n", // identifier reused
		"4 0 -1 0\n",               // unsupported RAT hint
		"4 0 1 2\n",                // missing final zero
		"4 0 1 2 3 0 7\n",          // trailing field
	}
	for _, trace := range cases {
		if got, err := packCase(t, exampleCNF, trace); err == nil || got != "" {
			t.Errorf("invalid trace accepted or partially emitted: %q", trace)
		}
	}
}

func TestRankedSegmentsMatchReference(t *testing.T) {
	trace := "4 2 0 1 2 0\n5 0 4 3 0\n"
	got, err := packCase(t, exampleCNF, trace, "-seg", "1", "-rank", "-chunk", "1")
	if err != nil {
		t.Fatal(err)
	}
	want, err := os.ReadFile("testdata/segmented.golden")
	if err != nil {
		t.Fatal(err)
	}
	// The reference emits a blank line after its final declaration.
	if got != string(want)+"\n" {
		t.Fatalf("packed certificate differs from the upstream fixture\n%s", got)
	}
}
func TestFormulaFraming(t *testing.T) {
	validProof := "3 0 1 2 0\n"
	for _, good := range []string{"  p cnf 1 2\r\n1 0\r\n-1 0", "c headerless\n1 0\n-1 0\n"} {
		if _, err := packCase(t, good, validProof); err != nil {
			t.Fatal(err)
		}
	}
	for _, bad := range []string{
		"p cnf 0 2\n1 0\n-1 0\n", "p cnf 1 -1\n1 0\n-1 0\n",
		"p cnf 1 2 extra\n1 0\n-1 0\n", "p cnf 1 3\n1 0\n-1 0\n",
		"p cnf 1 2\np cnf 1 2\n1 0\n-1 0\n", "1 0\np cnf 1 2\n-1 0\n",
		"p cnf 1 2\n1 0 -1 0\n", "p cnf 1 2\n1\n-1 0\n",
	} {
		if got, err := packCase(t, bad, validProof); err == nil || got != "" {
			t.Errorf("accepted malformed formula: %q", bad)
		}
	}
}

func TestSparseLiteralAndClauseIDBoundaries(t *testing.T) {
	cnf := "p cnf 2147483647 2\n2147483647 0\n-2147483647 0\n"
	got, err := packCase(t, cnf, "18446744073709551615 0 1 2 0\n", "-standalone")
	if err != nil || !strings.Contains(got, "checkW_sound F c_K 32 c_P") {
		t.Fatalf("large sparse literal or clause identifier failed: %v", err)
	}
}

func TestControlBytesAreNotTokenSeparators(t *testing.T) {
	const cnf = "p cnf 1 2\n1 0\n-1 0\n"
	const proof = "3 0 1 2 0\n"
	for _, c := range []byte{0, 1, 31} {
		badCNF := strings.Replace(cnf, "1 0\n", "1"+string(c)+"0\n", 1)
		badProof := strings.Replace(proof, "1 2", "1"+string(c)+"2", 1)
		for _, pair := range [][2]string{{badCNF, proof}, {cnf, badProof}} {
			if got, err := packCase(t, pair[0], pair[1]); err == nil || got != "" {
				t.Errorf("accepted control byte %#x in numeric fields", c)
			}
		}
	}
}
