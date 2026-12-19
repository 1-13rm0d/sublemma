package main

import (
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// Enumerate literal rectangles on a 3 by 3 board. Optional cells may be
// covered by either rectangle. Only forbidden cells disqualify a rectangle.
func TestAllThreeByThreeMasks(t *testing.T) {
	const size = 3
	const patterns = 1 << (size * size)
	for forbidden := 0; forbidden < patterns; forbidden++ {
		rows := make([]string, size)
		for i := range rows {
			var row strings.Builder
			for j := 0; j < size; j++ {
				row.WriteByte(byte('0' + ((forbidden >> (size*i + j)) & 1)))
			}
			rows[i] = row.String()
		}
		var rectangles []int
		for r := 0; r < 1<<size; r++ {
			for c := 0; c < 1<<size; c++ {
				bits := 0
				for i := 0; i < size; i++ {
					if r>>i&1 != 0 {
						bits |= c << (size * i)
					}
				}
				if bits&forbidden == 0 {
					rectangles = append(rectangles, bits)
				}
			}
		}
		var attainable [patterns]bool
		for _, a := range rectangles {
			for _, b := range rectangles {
				attainable[a|b] = true
			}
		}
		for mask := patterns - 1; mask > 0; mask-- {
			if attainable[mask] {
				for bit := 1; bit < patterns; bit <<= 1 {
					attainable[mask&^bit] = true
				}
			}
		}
		allowed := patterns - 1 - forbidden
		for demand := allowed; ; demand = (demand - 1) & allowed {
			p := problem{Matrix: rows, Required: make([]string, size)}
			for i := range p.Required {
				var row strings.Builder
				for j := 0; j < size; j++ {
					row.WriteByte(byte('0' + ((demand >> (size*i + j)) & 1)))
				}
				p.Required[i] = row.String()
			}
			remaining, err := p.remaining()
			if err != nil {
				t.Fatal(err)
			}
			cert := p.solve(remaining)
			if (cert.Status == "cover") != attainable[demand] {
				t.Fatalf("matrix %v, required %v, got %+v", p.Matrix, p.Required, cert)
			}
			if err := p.verify(remaining, cert); err != nil {
				t.Fatalf("generated certificate failed: %v", err)
			}
			if demand == 0 {
				break
			}
		}
	}
}

func TestLongOddCycleAndRepair(t *testing.T) {
	// On the required diagonal a forbidden cross cell makes exactly the five
	// edges of a pentagon. The optional cells are available to the repair.
	p := problem{
		Matrix:   []string{"01000", "00100", "00010", "00001", "10000"},
		Required: []string{"10000", "01000", "00100", "00010", "00001"},
	}
	remaining, err := p.remaining()
	if err != nil {
		t.Fatal(err)
	}
	cert := p.solve(remaining)
	if cert.Status != "impossible" || len(cert.Cycle) != 5 {
		t.Fatalf("expected 5-cycle, got %+v", cert)
	}
	if err := p.verify(remaining, cert); err != nil {
		t.Fatal(err)
	}
	cert.Cycle[1] = cert.Cycle[0]
	if p.verify(remaining, cert) == nil {
		t.Fatal("repeated cycle cell accepted")
	}

	p.Fixed = []rectangle{{Rows: []int{0}, Columns: []int{0}}}
	remaining, err = p.remaining()
	if err != nil {
		t.Fatal(err)
	}
	cert = p.solve(remaining)
	if cert.Status != "cover" || len(cert.Rectangles) != 2 {
		t.Fatalf("expected two-rectangle repair, got %+v", cert)
	}
	if err := p.verify(remaining, cert); err != nil {
		t.Fatal(err)
	}
	cert.Rectangles = cert.Rectangles[:1]
	if p.verify(remaining, cert) == nil {
		t.Fatal("incomplete repair accepted")
	}
}

func TestInvalidAndEmptyBoards(t *testing.T) {
	for _, p := range []problem{
		{}, {Matrix: []string{"0", "00"}}, {Matrix: []string{"x"}},
		{Matrix: []string{"1"}, Required: []string{"1"}},
		{Matrix: []string{"0"}, Required: []string{}},
		{Matrix: []string{"0"}, Fixed: []rectangle{{Rows: []int{-1}}}},
		{Matrix: []string{"0"}, Fixed: []rectangle{{Columns: []int{1}}}},
		{Matrix: []string{"1"}, Fixed: []rectangle{{Rows: []int{0}, Columns: []int{0}}}},
	} {
		if _, err := p.remaining(); err == nil {
			t.Fatalf("invalid input accepted: %+v", p)
		}
	}
	for _, p := range []problem{{Matrix: []string{}}, {Matrix: []string{""}}, {Matrix: []string{"1"}}} {
		cells, err := p.remaining()
		if err != nil || len(cells) != 0 || p.solve(cells).Status != "cover" {
			t.Fatalf("empty residual failed: %+v, %v", p, err)
		}
	}
}

func TestCommandRoundTrip(t *testing.T) {
	dir := t.TempDir()
	board := filepath.Join(dir, "board.json")
	proof := filepath.Join(dir, "certificate.json")
	if err := os.WriteFile(board, []byte(`{"matrix":["011","101","110"]}`), 0600); err != nil {
		t.Fatal(err)
	}
	var out strings.Builder
	if err := run([]string{board}, &out); err != nil {
		t.Fatal(err)
	}
	var got certificate
	if err := json.Unmarshal([]byte(out.String()), &got); err != nil || got.Status != "impossible" {
		t.Fatalf("returned %s, %v", out.String(), err)
	}
	if err := os.WriteFile(proof, []byte(out.String()), 0600); err != nil {
		t.Fatal(err)
	}
	if err := run([]string{"-verify", proof, board}, &out); err != nil {
		t.Fatal(err)
	}
}

func TestRejectIncompleteCoordinates(t *testing.T) {
	for _, data := range []string{
		`{"matrix":[null]}`,
		`{"matrix":["0"],"required":null}`,
		`{"matrix":["0"],"fixed":[null]}`,
		`{"matrix":["0"],"fixed":[{"rows":[null],"columns":[null]}]}`,
		`{"matrix":["0"],"fixed":[{"rows":[]}]}`,
	} {
		var p problem
		if err := json.Unmarshal([]byte(data), &p); err == nil {
			if _, err := p.remaining(); err == nil {
				t.Errorf("malformed problem accepted: %s", data)
			}
		}
	}
	for _, data := range []string{
		`{"status":"cover","rectangles":[{"rows":[null],"columns":[null]}]}`,
		`{"status":"impossible","cycle":[{},{"row":1,"column":1},{"row":2,"column":2}]}`,
		`{"status":"impossible","cycle":[{"row":null,"column":0}]}`,
		`{"status":"impossible","cycle":[{"row":0,"column":0,"unknown":1}]}`,
	} {
		var cert certificate
		if err := json.Unmarshal([]byte(data), &cert); err == nil {
			t.Errorf("malformed certificate accepted: %s", data)
		}
	}
}

func TestRejectDuplicateKeysAndEmptyVerifyFlag(t *testing.T) {
	dir := t.TempDir()
	validBoard := filepath.Join(dir, "board.json")
	if err := os.WriteFile(validBoard, []byte(`{"matrix":["011","101","110"]}`), 0o600); err != nil {
		t.Fatal(err)
	}

	// Explicit empty -verify= or -verify "" must fail closed instead of falling through to solve mode.
	for _, args := range [][]string{
		{"-verify=", validBoard},
		{"-verify", "", validBoard},
	} {
		var out strings.Builder
		if err := run(args, &out); err == nil {
			t.Fatalf("expected error for %v, got nil (output=%q)", args, out.String())
		}
		if out.Len() != 0 {
			t.Fatalf("expected no solve output for %v, got %q", args, out.String())
		}
	}

	// Duplicate JSON keys in problem files must be rejected.
	dupProblem := filepath.Join(dir, "dup-problem.json")
	if err := os.WriteFile(dupProblem, []byte(`{"matrix":["0"],"matrix":["1"]}`), 0o600); err != nil {
		t.Fatal(err)
	}
	var out strings.Builder
	if err := run([]string{dupProblem}, &out); err == nil {
		t.Fatal("expected duplicate-key problem to be rejected")
	}

	// Duplicate JSON keys in certificate files (top-level and nested cell) must be rejected.
	for _, tc := range []struct {
		name string
		body string
	}{
		{
			name: "top-level duplicate key",
			body: `{"status":"impossible","status":"cover","rectangles":[]}`,
		},
		{
			name: "nested duplicate key in cycle cell",
			body: `{"status":"impossible","cycle":[{"row":0,"row":1,"column":0}]}`,
		},
	} {
		certPath := filepath.Join(dir, strings.ReplaceAll(tc.name, " ", "_")+".json")
		if err := os.WriteFile(certPath, []byte(tc.body), 0o600); err != nil {
			t.Fatal(err)
		}
		out.Reset()
		if err := run([]string{"-verify", certPath, validBoard}, &out); err == nil {
			t.Fatalf("case %q: expected duplicate-key certificate to be rejected", tc.name)
		}
	}

	// Direct decodeStrict via cell.UnmarshalJSON also rejects duplicate keys.
	var c cell
	if err := json.Unmarshal([]byte(`{"row":0,"row":1,"column":0}`), &c); err == nil {
		t.Fatal("expected cell.UnmarshalJSON to reject duplicate keys")
	}
}
