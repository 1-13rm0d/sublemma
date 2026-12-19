package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"math/big"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/1-13rm0d/sublemma/tools/internal/leancore"
)

const serreModulus = "7799922041683461553249199106329813876687996789903550945093032474868511536164700810"

func buildSieveSpecJSON(t *testing.T, id string, base any, offsets []any, modulus string, start, stop, chunkSize, maxOut, maxSteps, maxBits, maxStates int) []byte {
	t.Helper()
	raw, err := json.Marshal(map[string]any{
		"id":               id,
		"mode":             modeModularSieve,
		"domain":           "nat",
		"base":             base,
		"offsets":          offsets,
		"modulus":          modulus,
		"start":            start,
		"stop":             stop,
		"chunk_size":       chunkSize,
		"max_output_bytes": maxOut,
		"max_steps":        maxSteps,
		"max_bits":         maxBits,
		"max_states":       maxStates,
	})
	if err != nil {
		t.Fatalf("marshal sieve spec: %v", err)
	}
	return raw
}

func TestModularSieveSerreTableRowsAndChunkInvariance(t *testing.T) {
	rows := []struct {
		id        string
		base      int
		offsets   []any
		wantCount int
		wantFirst int
		wantLast  int
	}{
		{
			id:        "serre_b10",
			base:      10,
			offsets:   []any{1, 3, 7, 9},
			wantCount: 64,
			wantFirst: 27,
			wantLast:  1029,
		},
		{
			id:        "serre_b12",
			base:      12,
			offsets:   []any{1, 5, 7, 11},
			wantCount: 107,
			wantFirst: 11,
			wantLast:  1023,
		},
	}

	for _, row := range rows {
		t.Run(row.id, func(t *testing.T) {
			var baselineSurvivors []int
			for _, chunkSize := range []int{1024, 256} {
				specBytes := buildSieveSpecJSON(t, row.id, row.base, row.offsets, serreModulus, 8, 1032, chunkSize, 524288, 2048, 1024, 2048)
				leanPath := filepath.Join(t.TempDir(), fmt.Sprintf("%s_c%d.lean", row.id, chunkSize))
				var stdout, stderr bytes.Buffer
				code := run([]string{"-spec", "-", "-format", "json", "-emit", leanPath}, bytes.NewReader(specBytes), &stdout, &stderr)
				if code != 0 {
					t.Fatalf("chunk=%d: expected exit 0, got %d; stdout=%s stderr=%s", chunkSize, code, stdout.String(), stderr.String())
				}
				var rep report
				if err := json.Unmarshal(stdout.Bytes(), &rep); err != nil {
					t.Fatalf("decode report: %v\nstdout=%s", err, stdout.String())
				}
				if rep.Status != sieveCertified || rep.Sieve == nil {
					t.Fatalf("expected sieve_certified report, got %+v", rep)
				}
				if rep.Sieve.SurvivorCount != row.wantCount || len(rep.Sieve.Survivors) != row.wantCount {
					t.Fatalf("chunk=%d: survivor count = %d, want %d", chunkSize, rep.Sieve.SurvivorCount, row.wantCount)
				}
				if rep.Sieve.Survivors[0] != row.wantFirst || rep.Sieve.Survivors[len(rep.Sieve.Survivors)-1] != row.wantLast {
					t.Fatalf("chunk=%d: first/last = (%d, %d), want (%d, %d)",
						chunkSize, rep.Sieve.Survivors[0], rep.Sieve.Survivors[len(rep.Sieve.Survivors)-1], row.wantFirst, row.wantLast)
				}
				if baselineSurvivors == nil {
					baselineSurvivors = rep.Sieve.Survivors
				} else if !slices.Equal(baselineSurvivors, rep.Sieve.Survivors) {
					t.Fatalf("chunk=%d survivors differ from baseline", chunkSize)
				}

				emitted, err := os.ReadFile(leanPath)
				if err != nil {
					t.Fatalf("read emitted lean: %v", err)
				}
				leanSrc := string(emitted)
				if !strings.HasPrefix(leanSrc, "import Init\n") {
					t.Fatalf("expected Bare Init import")
				}
				if strings.Contains(leanSrc, "Mathlib") || strings.Contains(leanSrc, "sorry") || strings.Contains(leanSrc, "native_decide") {
					t.Fatalf("emitted Lean contains forbidden token")
				}
				leancore.Verify(t, fmt.Sprintf("%s_c%d.lean", row.id, chunkSize), leanSrc)
			}
		})
	}
}

func TestModularSieveExactSmallIntervalAndTamperControls(t *testing.T) {
	// Independent exact big.Int comparison for b=2, K=[1,3], M=15, [2, 8) (2^(2^2) = 16 > 15).
	base := big.NewInt(2)
	mod := big.NewInt(15)
	offsets := []*big.Int{big.NewInt(1), big.NewInt(3)}
	one := big.NewInt(1)
	var expected []int
	for r := 2; r < 8; r++ {
		exp := new(big.Int).Lsh(one, uint(r)) // 2^r
		pow := new(big.Int).Exp(base, exp, nil)
		prod := big.NewInt(1)
		for _, k := range offsets {
			prod.Mul(prod, new(big.Int).Add(pow, k))
		}
		if new(big.Int).GCD(nil, nil, mod, prod).Cmp(one) == 0 {
			expected = append(expected, r)
		}
	}
	if len(expected) == 0 {
		t.Fatalf("expected at least one survivor in small interval")
	}

	// Verify across chunk_size = 1, 2, 3, 6 (identical survivors across all chunk sizes).
	var multiChunkLean string
	for _, cs := range []int{1, 2, 3, 6} {
		specBytes := buildSieveSpecJSON(t, "small_exact", 2, []any{1, 3}, "15", 2, 8, cs, 65536, 100, 256, 100)
		leanPath := filepath.Join(t.TempDir(), fmt.Sprintf("small_c%d.lean", cs))
		var stdout, stderr bytes.Buffer
		if code := run([]string{"-spec", "-", "-format", "json", "-emit", leanPath}, bytes.NewReader(specBytes), &stdout, &stderr); code != 0 {
			t.Fatalf("cs=%d: expected exit 0, got %d; err=%s", cs, code, stderr.String())
		}
		var rep report
		if err := json.Unmarshal(stdout.Bytes(), &rep); err != nil {
			t.Fatalf("decode: %v", err)
		}
		if !slices.Equal(rep.Sieve.Survivors, expected) {
			t.Fatalf("cs=%d: survivors=%v, independent exact=%v", cs, rep.Sieve.Survivors, expected)
		}
		if cs == 3 {
			data, err := os.ReadFile(leanPath)
			if err != nil {
				t.Fatalf("read lean: %v", err)
			}
			multiChunkLean = string(data)
		}
	}

	leancore.Verify(t, "small_exact_c3.lean", multiChunkLean)

	// Tamper controls in real Lean 4:
	// 1. Delete a survivor (first survivor) from `survivors`.
	firstSurv := fmt.Sprintf("%d", expected[0])
	leancore.AssertTamperRejected(t, multiChunkLean,
		"def survivors : List Nat := "+leanIntList(expected),
		"def survivors : List Nat := "+leanIntList(expected[1:]))

	// 2. Insert a non-survivor into `survivors` (or duplicate the first survivor).
	leancore.AssertTamperRejected(t, multiChunkLean,
		"def survivors : List Nat := "+leanIntList(expected),
		"def survivors : List Nat := ["+firstSurv+", "+strings.TrimPrefix(leanIntList(expected), "["))

	// 3. Change boundary residue in chunk_1_ok.
	leancore.AssertTamperRejected(t, multiChunkLean,
		"private theorem chunk_1_ok : runChunk modulus offsets 3 5 1 =",
		"private theorem chunk_1_ok : runChunk modulus offsets 3 5 2 =")

	// 4. Skip an index at chunk_1 boundary (5 -> 6).
	leancore.AssertTamperRejected(t, multiChunkLean,
		"private theorem chunk_1_ok : runChunk modulus offsets 3 5 1 =",
		"private theorem chunk_1_ok : runChunk modulus offsets 3 6 1 =")

	// 5. Repeat an index at chunk_1 boundary (5 -> 4).
	leancore.AssertTamperRejected(t, multiChunkLean,
		"private theorem chunk_1_ok : runChunk modulus offsets 3 5 1 =",
		"private theorem chunk_1_ok : runChunk modulus offsets 3 4 1 =")
}

func TestModularSieveValidationAndBudgetRejections(t *testing.T) {
	// Invalid specs -> exit 2, no proof emitted.
	invalidSpecs := []struct {
		name string
		spec []byte
	}{
		{
			name: "modulus_equals_first_power",
			spec: buildSieveSpecJSON(t, "eq_pow", 2, []any{1}, "16", 2, 5, 2, 65536, 100, 256, 100),
		},
		{
			name: "modulus_exceeds_first_power",
			spec: buildSieveSpecJSON(t, "gt_pow", 2, []any{1}, "17", 2, 5, 2, 65536, 100, 256, 100),
		},
		{
			name: "modulus_eq_one",
			spec: buildSieveSpecJSON(t, "m_one", 2, []any{1}, "1", 2, 5, 2, 65536, 100, 256, 100),
		},
		{
			name: "base_lt_two",
			spec: buildSieveSpecJSON(t, "b_one", 1, []any{1}, "2", 2, 5, 2, 65536, 100, 256, 100),
		},
		{
			name: "duplicate_offset",
			spec: buildSieveSpecJSON(t, "dup_k", 2, []any{1, 3, 1}, "15", 2, 5, 2, 65536, 100, 256, 100),
		},
		{
			name: "zero_offset",
			spec: buildSieveSpecJSON(t, "zero_k", 2, []any{0, 1}, "15", 2, 5, 2, 65536, 100, 256, 100),
		},
		{
			name: "empty_offsets",
			spec: buildSieveSpecJSON(t, "empty_k", 2, []any{}, "15", 2, 5, 2, 65536, 100, 256, 100),
		},
		{
			name: "start_ge_stop",
			spec: buildSieveSpecJSON(t, "bad_range", 2, []any{1}, "15", 5, 5, 2, 65536, 100, 256, 100),
		},
		{
			name: "chunk_size_above_cap",
			spec: buildSieveSpecJSON(t, "bad_chunk", 2, []any{1}, "15", 2, 5, 2049, 65536, 100, 256, 100),
		},
		{
			name: "max_output_bytes_above_cap",
			spec: buildSieveSpecJSON(t, "bad_out", 2, []any{1}, "15", 2, 5, 2, 524289, 100, 256, 100),
		},
		{
			name: "int_domain_rejected",
			spec: []byte(`{"id":"int_dom","mode":"modular_sieve","domain":"int","base":2,"offsets":[1],"modulus":15,"start":2,"stop":5,"chunk_size":2,"max_output_bytes":65536,"max_steps":100,"max_bits":256,"max_states":100}`),
		},
	}
	for _, tc := range invalidSpecs {
		t.Run("invalid_"+tc.name, func(t *testing.T) {
			emitPath := filepath.Join(t.TempDir(), "should_not_exist.lean")
			var stdout, stderr bytes.Buffer
			if code := run([]string{"-spec", "-", "-emit", emitPath}, bytes.NewReader(tc.spec), &stdout, &stderr); code != 2 {
				t.Fatalf("expected exit 2, got %d; out=%s err=%s", code, stdout.String(), stderr.String())
			}
			if _, err := os.Stat(emitPath); !os.IsNotExist(err) {
				t.Fatalf("expected no emitted file on invalid spec, stat err=%v", err)
			}
		})
	}

	// Budget exhaustion -> exit 1, status=unresolved_budget, no proof emitted.
	budgetCases := []struct {
		name       string
		spec       []byte
		wantBudget string
	}{
		{
			// Setup alone takes 8 steps (r=0..8), so max_steps=5 fails during setup.
			name:       "max_steps_setup",
			spec:       buildSieveSpecJSON(t, "b_steps_setup", 10, []any{1, 3, 7, 9}, serreModulus, 8, 12, 4, 524288, 5, 1024, 100),
			wantBudget: "max_steps",
		},
		{
			name:       "max_steps_sieve",
			spec:       buildSieveSpecJSON(t, "b_steps_sieve", 10, []any{1, 3, 7, 9}, serreModulus, 8, 20, 4, 524288, 12, 1024, 100),
			wantBudget: "max_steps",
		},
		{
			name:       "max_bits",
			spec:       buildSieveSpecJSON(t, "b_bits", 10, []any{1, 3, 7, 9}, serreModulus, 8, 12, 4, 524288, 100, 128, 100),
			wantBudget: "max_bits",
		},
		{
			name:       "max_states",
			spec:       buildSieveSpecJSON(t, "b_states", 10, []any{1, 3, 7, 9}, serreModulus, 8, 20, 4, 524288, 100, 1024, 3),
			wantBudget: "max_states",
		},
		{
			name:       "max_output_bytes",
			spec:       buildSieveSpecJSON(t, "b_out", 2, []any{1, 3}, "15", 2, 8, 3, 100, 100, 256, 100),
			wantBudget: "max_output_bytes",
		},
		{
			// 1,000,000 unit chunks must fail fast via pre-allocation output bound without OOM.
			name:       "million_unit_chunks_prealloc_bound",
			spec:       buildSieveSpecJSON(t, "b_million", 3, []any{1}, "2", 0, 1000000, 1, 524288, 1000000, 64, 1),
			wantBudget: "max_output_bytes",
		},
	}
	for _, tc := range budgetCases {
		t.Run("budget_"+tc.name, func(t *testing.T) {
			emitPath := filepath.Join(t.TempDir(), "should_not_exist.lean")
			var stdout, stderr bytes.Buffer
			if code := run([]string{"-spec", "-", "-format", "json", "-emit", emitPath}, bytes.NewReader(tc.spec), &stdout, &stderr); code != 1 {
				t.Fatalf("expected exit 1, got %d; out=%s err=%s", code, stdout.String(), stderr.String())
			}
			if _, err := os.Stat(emitPath); !os.IsNotExist(err) {
				t.Fatalf("expected no emitted file on budget exhaustion, stat err=%v", err)
			}
			var rep report
			if err := json.Unmarshal(stdout.Bytes(), &rep); err != nil {
				t.Fatalf("decode report: %v\nstdout=%s", err, stdout.String())
			}
			if rep.Status != unresolved || rep.Sieve == nil || rep.Sieve.Budget != tc.wantBudget {
				t.Fatalf("expected status=%s budget=%s, got %+v", unresolved, tc.wantBudget, rep)
			}
			if len(rep.Sieve.Survivors) != 0 || rep.Sieve.SurvivorCount != 0 || rep.Sieve.ChunkCount != 0 ||
				rep.Sieve.StartResidue != "" || rep.Sieve.EndResidue != "" {
				t.Fatalf("budget failure must clear uncertified sieve fields, got %+v", rep.Sieve)
			}
		})
	}

	// Unsupported -wrapper values are rejected fail-closed with exit 2.
	t.Run("unsupported_wrapper_rejected", func(t *testing.T) {
		specBytes := buildSieveSpecJSON(t, "wrap_rej", 2, []any{1}, "15", 2, 5, 2, 65536, 100, 256, 100)
		var stdout, stderr bytes.Buffer
		if code := run([]string{"-spec", "-", "-wrapper", "other"}, bytes.NewReader(specBytes), &stdout, &stderr); code != 2 {
			t.Fatalf("expected exit 2 for unsupported -wrapper, got %d; err=%s", code, stderr.String())
		}
	})

	// JSON-only runs (no -emit, -format json) must not fail on Lean template max_output_bytes.
	t.Run("json_only_skips_lean_output_budget", func(t *testing.T) {
		specBytes := buildSieveSpecJSON(t, "json_small_budget", 3, []any{1}, "2", 0, 1, 1, 96, 10, 64, 10)
		var stdout, stderr bytes.Buffer
		if code := run([]string{"-spec", "-", "-format", "json"}, bytes.NewReader(specBytes), &stdout, &stderr); code != 0 {
			t.Fatalf("expected exit 0 for JSON-only run, got %d; out=%s err=%s", code, stdout.String(), stderr.String())
		}
		var rep report
		if err := json.Unmarshal(stdout.Bytes(), &rep); err != nil {
			t.Fatalf("decode report: %v\nstdout=%s", err, stdout.String())
		}
		if rep.Status != sieveCertified || rep.Sieve == nil || rep.Sieve.Budget != "" {
			t.Fatalf("expected %s with empty budget, got %+v", sieveCertified, rep)
		}
		// Same spec with -format lean must still enforce max_output_bytes and exit 1.
		stdout.Reset()
		stderr.Reset()
		if code := run([]string{"-spec", "-", "-format", "lean"}, bytes.NewReader(specBytes), &stdout, &stderr); code != 1 {
			t.Fatalf("expected exit 1 for -format lean exceeding max_output_bytes, got %d; out=%s err=%s", code, stdout.String(), stderr.String())
		}
	})
}

func TestModularSieveMaxChunkEmptyAndLargeStartLean(t *testing.T) {
	cases := []struct {
		name          string
		spec          []byte
		wantSurvivors int
	}{
		{
			name:          "empty_survivors",
			spec:          buildSieveSpecJSON(t, "empty_surv", 3, []any{1}, "2", 1, 5, 2, 65536, 100, 64, 10),
			wantSurvivors: 0,
		},
		{
			name:          "large_start_chunked_setup",
			spec:          buildSieveSpecJSON(t, "large_start", 3, []any{1}, "2", 2500, 2505, 1024, 65536, 3000, 64, 10),
			wantSurvivors: 0,
		},
		{
			name:          "max_chunk_size_2048",
			spec:          buildSieveSpecJSON(t, "max_chunk_2048", 10, []any{1, 3, 7, 9}, serreModulus, 8, 2056, 2048, 524288, 4096, 1024, 4096),
			wantSurvivors: -1, // any valid count; verified in real Lean 4.33.1
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			leanPath := filepath.Join(t.TempDir(), tc.name+".lean")
			var stdout, stderr bytes.Buffer
			if code := run([]string{"-spec", "-", "-format", "json", "-emit", leanPath}, bytes.NewReader(tc.spec), &stdout, &stderr); code != 0 {
				t.Fatalf("expected exit 0, got %d; out=%s err=%s", code, stdout.String(), stderr.String())
			}
			var rep report
			if err := json.Unmarshal(stdout.Bytes(), &rep); err != nil {
				t.Fatalf("decode report: %v", err)
			}
			if rep.Status != sieveCertified || rep.Sieve == nil {
				t.Fatalf("expected sieve_certified, got %+v", rep)
			}
			if tc.wantSurvivors >= 0 && rep.Sieve.SurvivorCount != tc.wantSurvivors {
				t.Fatalf("survivors=%d, want %d", rep.Sieve.SurvivorCount, tc.wantSurvivors)
			}
			emitted, err := os.ReadFile(leanPath)
			if err != nil {
				t.Fatalf("read lean: %v", err)
			}
			leancore.Verify(t, tc.name+".lean", string(emitted))
		})
	}
}
