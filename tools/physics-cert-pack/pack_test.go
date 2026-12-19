package main

import (
	"bytes"
	"context"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func requirePython3(t *testing.T) {
	t.Helper()
	if _, err := exec.LookPath(defaultPythonBin); err != nil {
		t.Skip("python3 not available in PATH")
	}
}

func TestPackPolytopeLPBellFacetReplay(t *testing.T) {
	requirePython3(t)
	// CHSH-style Bell-facet / LP bound:
	// maximize x0 + x1 subject to x0 + x1 <= 2, x0 <= 3/2, x1 <= 3/2, x >= 0.
	// Primal x = (1, 1) -> 2; dual y = (1, 0, 0) -> 2.
	in := PackInput{
		Kind:        KindPolytopeLP,
		Engine:      "polytope-cert",
		Description: "Bell-facet LP primal-dual bound certifying exact local optimum 2.",
		PolytopeLP: &PolytopeLPCert{
			Objective:    []string{"1", "1"},
			ConstraintsA: [][]string{{"1", "1"}, {"1", "0"}, {"0", "1"}},
			ConstraintsB: []string{"2", "3/2", "3/2"},
			PrimalX:      []string{"1", "1"},
			DualY:        []string{"1", "0", "0"},
			NonnegX:      true,
		},
	}

	outDir := t.TempDir()
	res, err := PackageBundle(context.Background(), in, PackOptions{
		Problem: "bell-chsh-local-bound",
		Login:   "m66se",
		Seq:     1,
		OutDir:  outDir,
	})
	if err != nil {
		t.Fatalf("PackageBundle polytope_lp failed: %v", err)
	}
	if !res.SelfCheckPassed {
		t.Fatalf("expected SelfCheckPassed=true")
	}
	if res.ComputedInterval != [2]string{"2", "2"} || res.ClaimedInterval != [2]string{"2", "2"} {
		t.Fatalf("unexpected intervals: computed=%v claimed=%v", res.ComputedInterval, res.ClaimedInterval)
	}

	claimRaw, err := os.ReadFile(res.ClaimPath)
	if err != nil {
		t.Fatalf("read claim.json: %v", err)
	}
	var claimMap map[string]any
	if err := json.Unmarshal(claimRaw, &claimMap); err != nil {
		t.Fatalf("unmarshal claim.json: %v", err)
	}
	if len(claimMap) != 1 || claimMap["interval"] == nil {
		t.Fatalf("claim.json must have only key 'interval', got %+v", claimMap)
	}

	readmeRaw, err := os.ReadFile(res.ReadmePath)
	if err != nil {
		t.Fatalf("read README.md: %v", err)
	}
	if len(strings.TrimSpace(string(readmeRaw))) < 200 {
		t.Fatalf("README.md shorter than 200 chars (%d)", len(strings.TrimSpace(string(readmeRaw))))
	}

	runPyRaw, err := os.ReadFile(res.RunPyPath)
	if err != nil {
		t.Fatalf("read run.py: %v", err)
	}
	for _, forbidden := range []string{"import os", "import subprocess", "import socket", "import urllib", "import http"} {
		if strings.Contains(string(runPyRaw), forbidden) {
			t.Fatalf("run.py contains forbidden import %q", forbidden)
		}
	}
}

func TestPackSOSBoundReplay(t *testing.T) {
	requirePython3(t)
	// p(x, y) = 2*x^2 - 2*x*y + y^2 + 3 = 3 + 1*(x - y)^2 + 1*x^2.
	// Witness (1, 0) gives p(1, 0) = 5 -> computed interval [3, 5] inside claimed [2, 6].
	in := PackInput{
		Kind:            KindSOSBound,
		Engine:          "sos-cert",
		ClaimedInterval: []string{"2", "6"},
		SOSBound: &SOSBoundCert{
			NumVars: 2,
			Poly: []PolyTerm{
				{Exponents: []int{2, 0}, Coeff: "2"},
				{Exponents: []int{1, 1}, Coeff: "-2"},
				{Exponents: []int{0, 2}, Coeff: "1"},
				{Exponents: []int{0, 0}, Coeff: "3"},
			},
			Gamma: "3",
			Squares: []SOSTerm{
				{
					Weight: "1",
					Poly: []PolyTerm{
						{Exponents: []int{1, 0}, Coeff: "1"},
						{Exponents: []int{0, 1}, Coeff: "-1"},
					},
				},
				{
					Weight: "1",
					Poly: []PolyTerm{
						{Exponents: []int{1, 0}, Coeff: "1"},
					},
				},
			},
			WitnessX: []string{"1", "0"},
		},
	}

	res, err := PackageBundle(context.Background(), in, PackOptions{
		Problem: "quartic-potential-lower-bound",
		Login:   "1-13rm0d",
		Seq:     2,
		OutDir:  t.TempDir(),
	})
	if err != nil {
		t.Fatalf("PackageBundle sos_bound failed: %v", err)
	}
	if res.ComputedInterval != [2]string{"3", "5"} || res.ClaimedInterval != [2]string{"2", "6"} {
		t.Fatalf("unexpected SOS intervals: computed=%v claimed=%v", res.ComputedInterval, res.ClaimedInterval)
	}
}

func TestPackTaylorIntervalReplay(t *testing.T) {
	requirePython3(t)
	// 1. Self-verified Maclaurin Taylor model for cos(x) of degree 2 on [-1/2, 1/2]:
	// T_2(x) = 1 - (1/2)*x^2 in [7/8, 1]; exact Lagrange remainder = 1*(1/2)^3 / 3! = 1/48
	// => certified enclosure [7/8 - 1/48, 1 + 1/48] = [41/48, 49/48].
	in := PackInput{
		Kind:   KindTaylorInterval,
		Engine: "taylor-cert",
		TaylorInterval: &TaylorIntervalCert{
			NumVars:      1,
			AnalyticFunc: "cos",
			Degree:       2,
			Domain:       [][]string{{"-1/2", "1/2"}},
		},
	}

	res, err := PackageBundle(context.Background(), in, PackOptions{
		Problem: "cosine-taylor-enclosure-demo",
		Login:   "m66se",
		Seq:     1,
		OutDir:  t.TempDir(),
	})
	if err != nil {
		t.Fatalf("PackageBundle taylor_interval (cos) failed: %v", err)
	}
	if res.ComputedInterval != [2]string{"41/48", "49/48"} {
		t.Fatalf("expected [41/48, 49/48], got %v", res.ComputedInterval)
	}

	// 2. Exact polynomial interval enclosure (zero unverified remainder):
	// p(x) = 1 - (1/2)*x^2 on [-1/2, 1/2] => exact [7/8, 1].
	polyIn := PackInput{
		Kind:   KindTaylorInterval,
		Engine: "taylor-cert",
		TaylorInterval: &TaylorIntervalCert{
			NumVars: 1,
			Poly: []PolyTerm{
				{Exponents: []int{0}, Coeff: "1"},
				{Exponents: []int{2}, Coeff: "-1/2"},
			},
			Domain: [][]string{{"-1/2", "1/2"}},
		},
	}
	resPoly, err := PackageBundle(context.Background(), polyIn, PackOptions{
		Problem: "poly-interval-enclosure-demo",
		Login:   "m66se",
		Seq:     1,
		OutDir:  t.TempDir(),
	})
	if err != nil {
		t.Fatalf("PackageBundle taylor_interval (poly) failed: %v", err)
	}
	if resPoly.ComputedInterval != [2]string{"7/8", "1"} {
		t.Fatalf("expected [7/8, 1], got %v", resPoly.ComputedInterval)
	}
}

func TestPackExactAlgebraEigenpairAndLUDetReplay(t *testing.T) {
	requirePython3(t)

	// 1. Eigenpair: [[2, 1], [1, 2]] * [1, 1] = 3 * [1, 1].
	eigIn := PackInput{
		Kind:   KindExactAlgebra,
		Engine: "exact-algebra",
		ExactAlgebra: &ExactAlgebraCert{
			Mode:       "eigenpair",
			MatrixA:    [][]string{{"2", "1"}, {"1", "2"}},
			VectorV:    []string{"1", "1"},
			Eigenvalue: "3",
		},
	}
	resEig, err := PackageBundle(context.Background(), eigIn, PackOptions{
		Problem: "exact-spectral-gap-demo",
		Login:   "m66se",
		Seq:     1,
		OutDir:  t.TempDir(),
	})
	if err != nil {
		t.Fatalf("PackageBundle exact_algebra eigenpair failed: %v", err)
	}
	if resEig.ComputedInterval != [2]string{"3", "3"} {
		t.Fatalf("expected [3, 3], got %v", resEig.ComputedInterval)
	}

	// 2. LU det with row swap: A = [[0, 1], [2, 3]], perm = [1, 0] (sgn = -1)
	// P A = [[2, 3], [0, 1]] = I * [[2, 3], [0, 1]] => det = -1 * (2 * 1) = -2.
	luIn := PackInput{
		Kind:   KindExactAlgebra,
		Engine: "exact-algebra",
		ExactAlgebra: &ExactAlgebraCert{
			Mode:     "lu_det",
			MatrixA:  [][]string{{"0", "1"}, {"2", "3"}},
			MatrixL:  [][]string{{"1", "0"}, {"0", "1"}},
			MatrixU:  [][]string{{"2", "3"}, {"0", "1"}},
			Perm:     []int{1, 0},
			DetValue: "-2",
		},
	}
	resLU, err := PackageBundle(context.Background(), luIn, PackOptions{
		Problem: "exact-lu-determinant-demo",
		Login:   "m66se",
		Seq:     3,
		OutDir:  t.TempDir(),
	})
	if err != nil {
		t.Fatalf("PackageBundle exact_algebra lu_det failed: %v", err)
	}
	if resLU.ComputedInterval != [2]string{"-2", "-2"} {
		t.Fatalf("expected [-2, -2], got %v", resLU.ComputedInterval)
	}
}

func TestCLIFloatRejectionAndMalformedMetadata(t *testing.T) {
	requirePython3(t)
	dir := t.TempDir()

	// Floating-point JSON number must be rejected fail-closed.
	floatJSON := `{"kind":"taylor_interval","taylor_interval":{"num_vars":1,"poly":[{"exponents":[0],"coeff":0.5}],"domain":[["0","1"]]}}`
	floatPath := filepath.Join(dir, "float.json")
	if err := os.WriteFile(floatPath, []byte(floatJSON), 0o600); err != nil {
		t.Fatalf("write float.json: %v", err)
	}
	var out, errBuf bytes.Buffer
	if code := run([]string{"-input", floatPath, "-problem", "valid-problem-slug", "-login", "m66se", "-seq", "1", "-out-dir", dir}, &out, &errBuf); code != 2 {
		t.Fatalf("expected exit 2 for float JSON number, got %d (stderr=%s)", code, errBuf.String())
	}

	// Valid JSON via CLI (-format json and -format text).
	validJSON := `{"kind":"exact_algebra","exact_algebra":{"mode":"eigenpair","matrix_a":[["2","0"],["0","5"]],"vector_v":["0","1"],"eigenvalue":"5"}}`
	validPath := filepath.Join(dir, "valid.json")
	if err := os.WriteFile(validPath, []byte(validJSON), 0o600); err != nil {
		t.Fatalf("write valid.json: %v", err)
	}

	// Malformed problem slugs, login, and seq rejected fail-closed.
	for _, badArgs := range [][]string{
		{"-input", validPath, "-problem", "ab", "-login", "m66se", "-seq", "1", "-out-dir", dir},
		{"-input", validPath, "-problem", "Bad_Slug", "-login", "m66se", "-seq", "1", "-out-dir", dir},
		{"-input", validPath, "-problem", "../escape-slug", "-login", "m66se", "-seq", "1", "-out-dir", dir},
		{"-input", validPath, "-problem", "valid-problem-slug", "-login", "bad_login", "-seq", "1", "-out-dir", dir},
		{"-input", validPath, "-problem", "valid-problem-slug", "-login", "m66se", "-seq", "0", "-out-dir", dir},
	} {
		out.Reset()
		errBuf.Reset()
		if code := run(badArgs, &out, &errBuf); code != 2 {
			t.Fatalf("expected exit 2 for %v, got %d (stderr=%s)", badArgs, code, errBuf.String())
		}
	}

	out.Reset()
	errBuf.Reset()
	if code := run([]string{"-input", validPath, "-problem", "valid-problem-slug", "-login", "m66se", "-seq", "1", "-out-dir", dir, "-format", "text"}, &out, &errBuf); code != 0 {
		t.Fatalf("expected exit 0 for valid CLI run, got %d (stderr=%s)", code, errBuf.String())
	}
	if !strings.Contains(out.String(), "PACKED valid-problem-slug (exact_algebra)") || !strings.Contains(out.String(), "self_check=PASS") {
		t.Fatalf("unexpected text output: %s", out.String())
	}
}

func TestNegativeControlCertificateRejections(t *testing.T) {
	badInputs := []struct {
		name string
		in   PackInput
	}{
		{
			name: "non_rational_mixed_decimal_fraction",
			in: PackInput{
				Kind: KindTaylorInterval,
				TaylorInterval: &TaylorIntervalCert{
					NumVars: 1,
					Poly:    []PolyTerm{{Exponents: []int{0}, Coeff: "1.5/2"}},
					Domain:  [][]string{{"0", "1"}},
				},
			},
		},
		{
			name: "negative_sos_weight",
			in: PackInput{
				Kind: KindSOSBound,
				SOSBound: &SOSBoundCert{
					NumVars:  1,
					Poly:     []PolyTerm{{Exponents: []int{2}, Coeff: "-1"}},
					Gamma:    "0",
					Squares:  []SOSTerm{{Weight: "-1", Poly: []PolyTerm{{Exponents: []int{1}, Coeff: "1"}}}},
					WitnessX: []string{"0"},
				},
			},
		},
		{
			name: "claimed_interval_does_not_contain_computed",
			in: PackInput{
				Kind:            KindExactAlgebra,
				ClaimedInterval: []string{"0", "2"},
				ExactAlgebra: &ExactAlgebraCert{
					Mode:       "eigenpair",
					MatrixA:    [][]string{{"3"}},
					VectorV:    []string{"1"},
					Eigenvalue: "3",
				},
			},
		},
		{
			name: "html_script_in_description",
			in: PackInput{
				Kind:        KindExactAlgebra,
				Description: "<script>alert(1)</script>",
				ExactAlgebra: &ExactAlgebraCert{
					Mode:       "eigenpair",
					MatrixA:    [][]string{{"1"}},
					VectorV:    []string{"1"},
					Eigenvalue: "1",
				},
			},
		},
		{
			name: "zero_eigenvector_rejected",
			in: PackInput{
				Kind: KindExactAlgebra,
				ExactAlgebra: &ExactAlgebraCert{
					Mode:       "eigenpair",
					MatrixA:    [][]string{{"1"}},
					VectorV:    []string{"0"},
					Eigenvalue: "99",
				},
			},
		},
		{
			name: "html_script_in_engine_rejected",
			in: PackInput{
				Kind:   KindExactAlgebra,
				Engine: "<script>alert(1)</script>",
				ExactAlgebra: &ExactAlgebraCert{
					Mode:       "eigenpair",
					MatrixA:    [][]string{{"1"}},
					VectorV:    []string{"1"},
					Eigenvalue: "1",
				},
			},
		},
		{
			name: "html_img_tag_in_description_rejected",
			in: PackInput{
				Kind:        KindExactAlgebra,
				Description: `<img src="https://attacker.example/pixel">`,
				ExactAlgebra: &ExactAlgebraCert{
					Mode:       "eigenpair",
					MatrixA:    [][]string{{"1"}},
					VectorV:    []string{"1"},
					Eigenvalue: "1",
				},
			},
		},
		{
			name: "markdown_image_in_description_rejected",
			in: PackInput{
				Kind:        KindExactAlgebra,
				Description: `![pixel](https://attacker.example/pixel)`,
				ExactAlgebra: &ExactAlgebraCert{
					Mode:       "eigenpair",
					MatrixA:    [][]string{{"1"}},
					VectorV:    []string{"1"},
					Eigenvalue: "1",
				},
			},
		},
		{
			name: "newline_in_engine_rejected",
			in: PackInput{
				Kind:   KindExactAlgebra,
				Engine: "exact-algebra\n- injected",
				ExactAlgebra: &ExactAlgebraCert{
					Mode:       "eigenpair",
					MatrixA:    [][]string{{"1"}},
					VectorV:    []string{"1"},
					Eigenvalue: "1",
				},
			},
		},
	}

	for _, tc := range badInputs {
		t.Run(tc.name, func(t *testing.T) {
			if _, err := VerifyPackInput(tc.in); err == nil {
				t.Fatalf("expected VerifyPackInput to fail for %s", tc.name)
			}
		})
	}
}

func TestSymlinkAndAliasRejection(t *testing.T) {
	requirePython3(t)

	// 1. Symlinked evidence/ ancestor under -out-dir must be rejected without creating nested dirs in target.
	baseDir := t.TempDir()
	symlinkTarget := t.TempDir()
	if err := os.Symlink(symlinkTarget, filepath.Join(baseDir, "evidence")); err != nil {
		t.Fatalf("create symlink: %v", err)
	}
	in := PackInput{
		Kind: KindExactAlgebra,
		ExactAlgebra: &ExactAlgebraCert{
			Mode:       "eigenpair",
			MatrixA:    [][]string{{"1"}},
			VectorV:    []string{"1"},
			Eigenvalue: "1",
		},
	}
	if _, err := PackageBundle(context.Background(), in, PackOptions{
		Problem: "valid-problem-slug",
		Login:   "m66se",
		Seq:     1,
		OutDir:  baseDir,
	}); err == nil {
		t.Fatal("expected symlinked evidence/ directory to fail closed")
	}
	if entries, err := os.ReadDir(symlinkTarget); err != nil || len(entries) != 0 {
		t.Fatalf("expected symlink target to remain untouched, got entries=%v err=%v", entries, err)
	}

	// 2. -input aliasing claim.json in the output bundle must fail closed with exit 2.
	aliasRoot := t.TempDir()
	bundleDir := filepath.Join(aliasRoot, "evidence", "physics", "valid-problem-slug", "m66se-1")
	if err := os.MkdirAll(bundleDir, 0o755); err != nil {
		t.Fatalf("mkdir bundleDir: %v", err)
	}
	aliasInput := filepath.Join(bundleDir, "claim.json")
	validJSON := `{"kind":"exact_algebra","exact_algebra":{"mode":"eigenpair","matrix_a":[["1"]],"vector_v":["1"],"eigenvalue":"1"}}`
	if err := os.WriteFile(aliasInput, []byte(validJSON), 0o600); err != nil {
		t.Fatalf("write aliasInput: %v", err)
	}
	var out, errBuf bytes.Buffer
	if code := run([]string{"-input", aliasInput, "-problem", "valid-problem-slug", "-login", "m66se", "-seq", "1", "-out-dir", aliasRoot}, &out, &errBuf); code != 2 {
		t.Fatalf("expected exit 2 for -input aliasing claim.json, got %d (stderr=%s)", code, errBuf.String())
	}
}

func TestSOSExpansionBudgetRejection(t *testing.T) {
	// 501 terms -> 501*501 = 251001 > maxSOSProductTerms (250000), rejected before expansion.
	bigPoly := make([]PolyTerm, 501)
	for i := range bigPoly {
		bigPoly[i] = PolyTerm{Exponents: []int{i % 100}, Coeff: "1"}
	}
	in := PackInput{
		Kind: KindSOSBound,
		SOSBound: &SOSBoundCert{
			NumVars:  1,
			Poly:     []PolyTerm{{Exponents: []int{0}, Coeff: "1"}},
			Gamma:    "0",
			Squares:  []SOSTerm{{Weight: "1", Poly: bigPoly}},
			WitnessX: []string{"0"},
		},
	}
	if _, err := VerifyPackInput(in); err == nil || !strings.Contains(err.Error(), "exceeds budget") {
		t.Fatalf("expected SOS expansion budget error, got %v", err)
	}
}

func TestNoPartialBundleLeftOnWriteFailure(t *testing.T) {
	requirePython3(t)
	root := t.TempDir()
	bundleDir := filepath.Join(root, "evidence", "physics", "valid-problem-slug", "m66se-1")
	if err := os.MkdirAll(filepath.Join(bundleDir, "claim.json"), 0o755); err != nil {
		t.Fatalf("create blocking claim.json dir: %v", err)
	}
	in := PackInput{
		Kind: KindExactAlgebra,
		ExactAlgebra: &ExactAlgebraCert{
			Mode:       "eigenpair",
			MatrixA:    [][]string{{"1"}},
			VectorV:    []string{"1"},
			Eigenvalue: "1",
		},
	}
	if _, err := PackageBundle(context.Background(), in, PackOptions{
		Problem: "valid-problem-slug",
		Login:   "m66se",
		Seq:     1,
		OutDir:  root,
	}); err == nil {
		t.Fatal("expected PackageBundle to fail when claim.json is a directory")
	}
	if _, err := os.Stat(filepath.Join(bundleDir, "run.py")); !os.IsNotExist(err) {
		t.Fatalf("expected no partial run.py left behind, stat err=%v", err)
	}
}

func TestWitnessBitBudgetRejection(t *testing.T) {
	// 100-digit witness raised to exponent 128 -> ~42500 bits > maxRatBits (16384), rejected before powering.
	hugeWitness := "1" + strings.Repeat("0", 100)
	in := PackInput{
		Kind: KindSOSBound,
		SOSBound: &SOSBoundCert{
			NumVars:  1,
			Poly:     []PolyTerm{{Exponents: []int{128}, Coeff: "1"}},
			Gamma:    "0",
			Squares:  []SOSTerm{{Weight: "1", Poly: []PolyTerm{{Exponents: []int{64}, Coeff: "1"}}}},
			WitnessX: []string{hugeWitness},
		},
	}
	if _, err := VerifyPackInput(in); err == nil || !strings.Contains(err.Error(), "budget") {
		t.Fatalf("expected bit-budget rejection on huge witness power, got %v", err)
	}
}
