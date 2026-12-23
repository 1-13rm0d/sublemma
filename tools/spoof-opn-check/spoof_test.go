package main

import (
	"bytes"
	"encoding/json"
	"math"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestDefaultFixturesPass(t *testing.T) {
	var stdout, stderr bytes.Buffer
	if code := run(nil, &stdout, &stderr); code != 0 {
		t.Fatalf("run() = %d, stderr = %s", code, stderr.String())
	}
	var results []VerifyResult
	if err := json.Unmarshal(stdout.Bytes(), &results); err != nil {
		t.Fatalf("unmarshal stdout: %v", err)
	}
	if len(results) != 2 {
		t.Fatalf("got %d results, want 2", len(results))
	}
	if results[0].ID != "descartes-1638" || results[0].SpecialBase != 22021 || results[0].SpecialIndex != "819" {
		t.Fatalf("unexpected Descartes result: %+v", results[0])
	}
	if results[1].ID != "voight-2003" || results[1].SpecialBase != -127 || results[1].AllPositive || results[1].SpecialIndex != "-2751903" {
		t.Fatalf("unexpected Voight result: %+v", results[1])
	}
}

func TestVerifySpoofNegativeControls(t *testing.T) {
	base := Spoof{
		ID:          "descartes-copy",
		Source:      "test",
		AllPositive: true,
		Factors: []Factor{
			{Base: 3, Exp: 2, IsPrime: true},
			{Base: 7, Exp: 2, IsPrime: true},
			{Base: 11, Exp: 2, IsPrime: true},
			{Base: 13, Exp: 2, IsPrime: true},
			{Base: 22021, Exp: 1, IsPrime: false},
		},
	}
	if _, err := verifySpoof(base); err != nil {
		t.Fatalf("baseline failed: %v", err)
	}

	cases := []struct {
		name    string
		wantErr string
		mutate  func(*Spoof)
	}{
		{"empty_id", "empty spoof id", func(s *Spoof) { s.ID = "" }},
		{"empty_factors", "empty factor list", func(s *Spoof) { s.Factors = nil }},
		{"too_many_factors", "factor count", func(s *Spoof) {
			s.Factors = make([]Factor, maxFactors+1)
			for i := range s.Factors {
				s.Factors[i] = Factor{Base: 3, Exp: 2, IsPrime: true}
			}
		}},
		{"wrong_primality_flag", "primality mismatch", func(s *Spoof) { s.Factors[4].IsPrime = true }},
		{"all_positive_mismatch", "all_positive mismatch", func(s *Spoof) { s.AllPositive = false }},
		// 22025 = 5^2 * 881 is odd, composite, and coprime to 3, 7, 11, 13, so it reaches the sigma check.
		{"broken_sigma_identity", "spoof sigma mismatch", func(s *Spoof) { s.Factors[4].Base = 22025 }},
		{"even_base", "invalid odd spoof factor", func(s *Spoof) { s.Factors[0].Base = 2 }},
		{"min_int64_base", "invalid odd spoof factor", func(s *Spoof) { s.Factors[0].Base = math.MinInt64 }},
		{"unit_base", "invalid odd spoof factor", func(s *Spoof) { s.Factors[0].Base = 1 }},
		{"neg_unit_base", "invalid odd spoof factor", func(s *Spoof) { s.Factors[0].Base = -1 }},
		{"zero_exp", "invalid odd spoof factor", func(s *Spoof) { s.Factors[0].Exp = 0 }},
		{"negative_exp", "invalid odd spoof factor", func(s *Spoof) { s.Factors[0].Exp = -2 }},
		{"max_int64_exp", "exceeds limit", func(s *Spoof) { s.Factors[0].Exp = math.MaxInt64 }},
		{"exp_above_limit", "exceeds limit", func(s *Spoof) { s.Factors[0].Exp = maxExp + 1 }},
		{"bit_length_above_limit", "bit length", func(s *Spoof) {
			s.Factors = []Factor{{Base: 1<<62 - 1, Exp: 2000, IsPrime: false}}
		}},
		{"non_coprime_bases", "not coprime", func(s *Spoof) {
			s.Factors = append(s.Factors, Factor{Base: 9, Exp: 2, IsPrime: false})
		}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			s := base
			s.Factors = append([]Factor(nil), base.Factors...)
			tc.mutate(&s)
			_, err := verifySpoof(s)
			if err == nil {
				t.Fatalf("expected error containing %q for %s, got nil", tc.wantErr, tc.name)
			}
			if !strings.Contains(err.Error(), tc.wantErr) {
				t.Fatalf("got error %q, want substring %q", err.Error(), tc.wantErr)
			}
		})
	}
}

func TestDecodeStrictJSONNegativeControls(t *testing.T) {
	cases := []struct {
		name    string
		wantErr string
		raw     string
	}{
		{"unknown_field", "unknown field", `[{"id":"x","all_positive":true,"unknown":1,"factors":[]}]`},
		{"trailing_data", "trailing", `[{"id":"x","all_positive":true,"factors":[]}]{}`},
		{"empty_array", "empty spoof list", `[]`},
		{"duplicate_key", "duplicate", `[{"id":"x","id":"y","all_positive":true,"factors":[]}]`},
		{"case_colliding_key", "case-colliding", `[{"id":"x","ID":"y","all_positive":true,"factors":[]}]`},
		{"null_field", "null", `[{"id":"x","all_positive":true,"factors":[{"base":3,"exp":null,"is_prime":true}]}]`},
		{"null_element", "null", `[{"id":"x","all_positive":true,"factors":[null]}]`},
		{"missing_id", "missing required field id", `[{"all_positive":true,"factors":[]}]`},
		{"missing_all_positive", "missing required field all_positive", `[{"id":"x","factors":[]}]`},
		{"missing_base", "missing required field base", `[{"id":"x","all_positive":true,"factors":[{"exp":2,"is_prime":true}]}]`},
		{"missing_exp", "missing required field exp", `[{"id":"x","all_positive":true,"factors":[{"base":3,"is_prime":true}]}]`},
		{"missing_is_prime", "missing required field is_prime", `[{"id":"x","all_positive":true,"factors":[{"base":3,"exp":2}]}]`},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			_, err := decodeSpoofs([]byte(tc.raw))
			if err == nil {
				t.Fatalf("expected strict JSON error containing %q for %s, got nil", tc.wantErr, tc.name)
			}
			if !strings.Contains(strings.ToLower(err.Error()), tc.wantErr) {
				t.Fatalf("got error %q, want substring %q", err.Error(), tc.wantErr)
			}
		})
	}
}

func TestSearchFindsDescartesAndVoight(t *testing.T) {
	found := searchEulerSpoofs()
	var sawDescartes, sawVoight bool
	for _, s := range found {
		if _, err := verifySpoof(s); err != nil {
			t.Fatalf("discovered invalid spoof %s: %v", s.ID, err)
		}
		for _, f := range s.Factors {
			if f.Base == 22021 && f.Exp == 1 {
				sawDescartes = true
			}
			if f.Base == -127 && f.Exp == 1 {
				sawVoight = true
			}
		}
	}
	if !sawDescartes || !sawVoight {
		t.Fatalf("search missed known spoofs: descartes=%v voight=%v (found %d)", sawDescartes, sawVoight, len(found))
	}
}

func TestCLISpecAndSearchFlags(t *testing.T) {
	var stdout, stderr bytes.Buffer
	if code := run([]string{"-search", "-spec", "x.json"}, &stdout, &stderr); code != 2 {
		t.Fatalf("mutually exclusive flags returned %d, want 2", code)
	}
	if code := run([]string{"-out", "x.json"}, &stdout, &stderr); code != 2 {
		t.Fatalf("-out without -search returned %d, want 2", code)
	}

	dir := t.TempDir()
	// Valid -spec file
	validPath := filepath.Join(dir, "valid.json")
	fixtureBytes, err := defaultSpoofsFS.ReadFile("spoofs.json")
	if err != nil {
		t.Fatalf("read embedded fixture: %v", err)
	}
	if err := os.WriteFile(validPath, fixtureBytes, 0o600); err != nil {
		t.Fatalf("write valid fixture: %v", err)
	}
	stdout.Reset()
	stderr.Reset()
	if code := run([]string{"-spec", validPath}, &stdout, &stderr); code != 0 {
		t.Fatalf("-spec valid file failed (%d): %s", code, stderr.String())
	}
	if !strings.Contains(stdout.String(), `"special_index": "819"`) || !strings.Contains(stdout.String(), `"special_index": "-2751903"`) {
		t.Fatalf("unexpected -spec stdout: %s", stdout.String())
	}

	// Missing -spec file
	stdout.Reset()
	stderr.Reset()
	missingPath := filepath.Join(dir, "missing.json")
	if code := run([]string{"-spec", missingPath}, &stdout, &stderr); code != 1 {
		t.Fatalf("-spec missing returned %d, want 1", code)
	}
	if !strings.Contains(stderr.String(), "read spec:") {
		t.Fatalf("missing -spec stderr = %q, want read spec error", stderr.String())
	}

	// -search -out round-trip through -spec
	outPath := filepath.Join(dir, "spoofs-out.json")
	stdout.Reset()
	stderr.Reset()
	if code := run([]string{"-search", "-out", outPath}, &stdout, &stderr); code != 0 {
		t.Fatalf("-search -out failed (%d): %s", code, stderr.String())
	}
	stdout.Reset()
	stderr.Reset()
	if code := run([]string{"-spec", outPath}, &stdout, &stderr); code != 0 {
		t.Fatalf("-spec on -search output failed (%d): %s", code, stderr.String())
	}
	if !strings.Contains(stdout.String(), "22021") || !strings.Contains(stdout.String(), "-127") {
		t.Fatalf("-spec on -search output missing Descartes/Voight: %s", stdout.String())
	}
}
