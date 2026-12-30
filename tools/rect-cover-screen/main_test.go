package main

import (
	"bytes"
	"context"
	"encoding/json"
	"math/bits"
	"testing"
	"time"
)

// buildPG25 constructs the 31x31 point-line incidence matrix of PG(2, 5)
// (31 points, 31 lines, 6 ones per row, 775 zeros), the public L-meta-10008 control.
func buildPG25() []string {
	type pt struct{ a, b, c int }
	inv := [5]int{0, 1, 3, 2, 4}
	var pts []pt
	seen := map[pt]bool{}
	for a := 0; a < 5; a++ {
		for b := 0; b < 5; b++ {
			for c := 0; c < 5; c++ {
				if a == 0 && b == 0 && c == 0 {
					continue
				}
				var lead int
				switch {
				case a != 0:
					lead = a
				case b != 0:
					lead = b
				default:
					lead = c
				}
				f := inv[lead]
				p := pt{(a * f) % 5, (b * f) % 5, (c * f) % 5}
				if !seen[p] {
					seen[p] = true
					pts = append(pts, p)
				}
			}
		}
	}
	mat := make([]string, len(pts))
	for i, p := range pts {
		row := make([]byte, len(pts))
		for j, q := range pts {
			if (p.a*q.a+p.b*q.b+p.c*q.c)%5 == 0 {
				row[j] = '1'
			} else {
				row[j] = '0'
			}
		}
		mat[i] = string(row)
	}
	return mat
}

// bruteForceMaximalAndClique independently enumerates all row/col subsets and
// all target-cell subsets on small matrices to cross-check exact counts/bounds.
func bruteForceMaximalAndClique(m boolMatrix) (maxCount, maxArea, maxClique int) {
	// Enumerate all non-empty (R, C) target rectangles and count maximal ones.
	type rectKey struct{ rMask, cMask uint32 }
	valid := map[rectKey]bool{}
	for rm := uint32(1); rm < (1 << m.rows); rm++ {
		for cm := uint32(1); cm < (1 << m.cols); cm++ {
			ok := true
			for r := 0; r < m.rows && ok; r++ {
				if (rm>>r)&1 == 0 {
					continue
				}
				for c := 0; c < m.cols; c++ {
					if (cm>>c)&1 == 1 && !m.grid[r][c] {
						ok = false
						break
					}
				}
			}
			if ok {
				valid[rectKey{rm, cm}] = true
			}
		}
	}
	for k := range valid {
		isMax := true
		for r := 0; r < m.rows && isMax; r++ {
			if (k.rMask>>r)&1 == 0 && valid[rectKey{k.rMask | (1 << r), k.cMask}] {
				isMax = false
			}
		}
		for c := 0; c < m.cols && isMax; c++ {
			if (k.cMask>>c)&1 == 0 && valid[rectKey{k.rMask, k.cMask | (1 << c)}] {
				isMax = false
			}
		}
		if isMax {
			maxCount++
			area := bits.OnesCount32(k.rMask) * bits.OnesCount32(k.cMask)
			if area > maxArea {
				maxArea = area
			}
		}
	}

	// Exhaustive clique search over target cells.
	var cells [][2]int
	for r := 0; r < m.rows; r++ {
		for c := 0; c < m.cols; c++ {
			if m.grid[r][c] {
				cells = append(cells, [2]int{r, c})
			}
		}
	}
	for mask := uint32(1); mask < (1 << len(cells)); mask++ {
		sz := bits.OnesCount32(mask)
		if sz <= maxClique {
			continue
		}
		ok := true
		var chosen [][2]int
		for i := 0; i < len(cells); i++ {
			if (mask>>i)&1 == 1 {
				chosen = append(chosen, cells[i])
			}
		}
		for i := 0; i < len(chosen) && ok; i++ {
			for j := i + 1; j < len(chosen); j++ {
				a, b := chosen[i], chosen[j]
				if m.grid[a[0]][b[1]] && m.grid[b[0]][a[1]] {
					ok = false
					break
				}
			}
		}
		if ok {
			maxClique = sz
		}
	}
	return maxCount, maxArea, maxClique
}

func TestSmallMatricesCrossCheckedAgainstBruteForce(t *testing.T) {
	cases := []struct {
		name   string
		matrix []string
		target int
		cap    int
	}{
		{
			name:   "3x3_identity_zeros",
			matrix: []string{"011", "101", "110"},
			target: 0,
			cap:    2,
		},
		{
			name:   "4x4_crown_ones",
			matrix: []string{"0111", "1011", "1101", "1110"},
			target: 1,
			cap:    3,
		},
		{
			name:   "3x4_mixed",
			matrix: []string{"0010", "0100", "1001"},
			target: 0,
			cap:    3,
		},
		{
			name:   "3x3_all_zero",
			matrix: []string{"000", "000", "000"},
			target: 0,
			cap:    1,
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			spec := MatrixSpec{Matrix: tc.matrix, Target: tc.target, Cap: tc.cap}
			m, err := parseMatrixSpec(spec)
			if err != nil {
				t.Fatal(err)
			}
			wantCount, wantArea, wantClique := bruteForceMaximalAndClique(m)
			res, err := ScreenMatrix(context.Background(), spec, ScreenOptions{Timeout: 5 * time.Second})
			if err != nil {
				t.Fatalf("ScreenMatrix failed: %v", err)
			}
			if !res.MaximalRectCountExact || res.MaximalRectCount != wantCount {
				t.Fatalf("maximal count = %d (exact=%v), want %d", res.MaximalRectCount, res.MaximalRectCountExact, wantCount)
			}
			if !res.MaxRectAreaExact || res.MaxRectArea != wantArea {
				t.Fatalf("max area = %d (exact=%v), want %d", res.MaxRectArea, res.MaxRectAreaExact, wantArea)
			}
			if !res.FoolingBoundExact || res.FoolingLowerBound != wantClique {
				t.Fatalf("fooling bound = %d (exact=%v), want %d", res.FoolingLowerBound, res.FoolingBoundExact, wantClique)
			}
			if !res.UpperWitnessVerified {
				t.Fatalf("upper witness not verified")
			}
			if err := VerifyCover(m, res.UpperWitness); err != nil {
				t.Fatalf("VerifyCover failed: %v", err)
			}
			if err := VerifyFoolingSet(m, res.FoolingWitness); err != nil {
				t.Fatalf("VerifyFoolingSet failed: %v", err)
			}
			if !res.TriageEvidenceOnly || res.KernelChecked {
				t.Fatalf("expected triage_evidence_only=true kernel_checked=false, got %+v", res)
			}
		})
	}
}

func TestPG25Public31x31ControlLeavesCap17Undecided(t *testing.T) {
	pg := buildPG25()
	spec := MatrixSpec{
		Matrix: pg,
		Target: 0,
		Cap:    17,
	}
	// Allow generous wall-clock headroom under `go test -race ./...` parallel load;
	// the test finishes in ~6s uncontended and does not sleep for the timeout.
	res, err := ScreenMatrix(context.Background(), spec, ScreenOptions{Timeout: 2 * time.Minute})
	if err != nil {
		t.Fatalf("ScreenMatrix(PG(2,5)) failed: %v", err)
	}
	if res.TargetCells != 775 {
		t.Fatalf("target_cells = %d, want 775", res.TargetCells)
	}
	if !res.MaximalRectCountExact || res.MaximalRectCount != 1565748 {
		t.Fatalf("maximal_rect_count = %d (exact=%v), want 1565748 exact", res.MaximalRectCount, res.MaximalRectCountExact)
	}
	if !res.MaxRectAreaExact || res.MaxRectArea != 60 {
		t.Fatalf("max_rect_area = %d (exact=%v), want 60 exact", res.MaxRectArea, res.MaxRectAreaExact)
	}
	if !res.AreaLowerBoundExact || res.AreaLowerBound != 13 {
		t.Fatalf("area_lower_bound = %d (exact=%v), want 13 exact", res.AreaLowerBound, res.AreaLowerBoundExact)
	}
	if !res.FoolingBoundExact || res.FoolingLowerBound != 6 {
		t.Fatalf("fooling_lower_bound = %d (exact=%v), want 6 exact", res.FoolingLowerBound, res.FoolingBoundExact)
	}
	if res.Verdict != "UNDECIDED" {
		t.Fatalf("verdict = %q, want UNDECIDED for cap 17", res.Verdict)
	}
	if !res.UpperWitnessVerified || res.UpperWitnessSize < 13 || res.UpperWitnessSize > 31 {
		t.Fatalf("unexpected upper witness size=%d verified=%v", res.UpperWitnessSize, res.UpperWitnessVerified)
	}
	// Verify portable hex masks on upper witness.
	if len(res.UpperWitness) == 0 || res.UpperWitness[0].RowMask == "" || res.UpperWitness[0].ColMask == "" {
		t.Fatalf("missing portable masks on upper witness: %+v", res.UpperWitness)
	}
}

func TestBudgetedRunDistinguishesExactFromBestWitnessAndCLI(t *testing.T) {
	pg := buildPG25()
	spec := MatrixSpec{
		Matrix:           pg,
		Target:           0,
		Cap:              17,
		OrbitRestriction: "unrestricted",
	}
	// Cap maximal rectangles at 100 and clique nodes at 5: must mark exact=false and NOT claim area_lower_bound_exact.
	res, err := ScreenMatrix(context.Background(), spec, ScreenOptions{
		Timeout:        5 * time.Second,
		MaxRects:       100,
		MaxCliqueNodes: 5,
	})
	if err != nil {
		t.Fatalf("budgeted ScreenMatrix failed: %v", err)
	}
	if res.MaximalRectCountExact || res.MaxRectAreaExact || res.AreaLowerBoundExact {
		t.Fatalf("budgeted max-rects should not claim exact: %+v", res)
	}
	if res.FoolingBoundExact {
		t.Fatalf("budgeted max-clique-nodes=5 should not claim exact fooling bound")
	}
	if res.CliqueNodesVisited > 5 {
		t.Fatalf("clique_nodes_visited = %d, want <= 5", res.CliqueNodesVisited)
	}
	if res.Verdict != "UNDECIDED" {
		t.Fatalf("budgeted verdict = %q, want UNDECIDED", res.Verdict)
	}

	// CLI smoke test via stdin (-spec -).
	small := MatrixSpec{Matrix: []string{"011", "101", "110"}, Target: 0, Cap: 2}
	raw, err := json.Marshal(small)
	if err != nil {
		t.Fatalf("marshal small spec: %v", err)
	}
	var stdout, stderr bytes.Buffer
	code := run([]string{"-spec", "-", "-timeout", "5s"}, bytes.NewReader(raw), &stdout, &stderr)
	if code != 0 {
		t.Fatalf("CLI code=%d stderr=%s", code, stderr.String())
	}
	var cliRes ScreenResult
	if err := json.Unmarshal(stdout.Bytes(), &cliRes); err != nil {
		t.Fatalf("unmarshal CLI output: %v", err)
	}
	if cliRes.Verdict != "EXCEEDED_CAP" || cliRes.BestExactLowerBound != 3 {
		t.Fatalf("CLI unexpected result: %+v", cliRes)
	}

	// Fail-closed CLI tests: missing/null target or cap, unknown field, and non-unrestricted orbit_restriction.
	badInputs := []string{
		`{"matrix":["01","10"],"cap":1}`,
		`{"matrix":["01","10"],"target":null,"cap":1}`,
		`{"matrix":["01","10"],"target":0}`,
		`{"matrix":["01","10"],"target":0,"cap":null}`,
		`{"matrix":["01","10"],"target":0,"cap":1,"orbit_restriction":"cyclic"}`,
		`{"matrix":["01","10"],"target":0,"cap":1,"orbit_restriction":"   "}`,
		`{"matrix":["01","10"],"target":0,"target":1,"cap":1}`,
		`{"matrix":["01","10"],"target":0,"cap":1,"unknown":1}`,
	}
	for i, js := range badInputs {
		stdout.Reset()
		stderr.Reset()
		if code := run([]string{"-spec", "-"}, bytes.NewBufferString(js), &stdout, &stderr); code != 2 {
			t.Fatalf("badInput[%d] %s: got exit %d, want 2", i, js, code)
		}
	}

	// VerifyFoolingSet must return error (not panic) when a later cell is out of bounds.
	m, err := parseMatrixSpec(small)
	if err != nil {
		t.Fatal(err)
	}
	if err := VerifyFoolingSet(m, [][2]int{{0, 0}, {99, 99}}); err == nil {
		t.Fatal("expected VerifyFoolingSet to reject out-of-bounds second cell")
	}
}

func TestStdinBound(t *testing.T) {
	const input = `{"matrix":["01","10"],"target":0,"cap":1}`
	const limit = 16 << 20
	data := bytes.Repeat([]byte(" "), limit+2)
	copy(data, input)
	for _, size := range []int{limit, limit + 2} {
		in := bytes.NewReader(data[:size])
		var out, stderr bytes.Buffer
		code := run([]string{"-spec", "-"}, in, &out, &stderr)
		if size == limit {
			if code != 0 || out.Len() == 0 {
				t.Errorf("at limit: code %d, stderr %s", code, stderr.String())
			}
		} else if code != 2 || out.Len() != 0 || !bytes.Contains(stderr.Bytes(), []byte("exceeds max-bytes")) || in.Len() != 1 {
			t.Errorf("over limit: code %d, remaining %d, stderr %s", code, in.Len(), stderr.String())
		}
	}
}
