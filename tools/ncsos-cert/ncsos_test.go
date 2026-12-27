package main

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/1-13rm0d/sublemma/tools/internal/certkit"
	"github.com/1-13rm0d/sublemma/tools/internal/leancore"
)

func mustMarshal(t *testing.T, v any) []byte {
	t.Helper()
	b, err := json.Marshal(v)
	if err != nil {
		t.Fatalf("json.Marshal: %v", err)
	}
	return b
}

func sha256Hex(b []byte) string {
	s := sha256.Sum256(b)
	return hex.EncodeToString(s[:])
}

// buildTiltedCHSHSpec constructs the gold-standard Tilted CHSH (alpha = 1)
// certificate certifying I_1^2 <= 10 (hence <I_1> <= sqrt(10)) via an exact
// Gram LDL^T factorization 10 - I_1^2 = J_3^* J_3 (mod A_i^2=B_j^2=1, [A_i,B_j]=0)
// together with the attaining two-qubit strategy over Q(sqrt(10), sqrt(15)).
func buildTiltedCHSHSpec() map[string]any {
	// I_1 = A0 + A0*B0 + A0*B1 + A1*B0 - A1*B1
	i1Terms := []map[string]any{
		{"coeff": "1", "word": []string{"A0"}},
		{"coeff": "1", "word": []string{"A0", "B0"}},
		{"coeff": "1", "word": []string{"A0", "B1"}},
		{"coeff": "1", "word": []string{"A1", "B0"}},
		{"coeff": "-1", "word": []string{"A1", "B1"}},
	}
	// Expand I_1^2 in the free algebra directly (25 terms).
	var i1SqTerms []map[string]any
	for _, a := range i1Terms {
		ca := a["coeff"].(string)
		wa := a["word"].([]string)
		for _, b := range i1Terms {
			cb := b["coeff"].(string)
			wb := b["word"].([]string)
			sign := "1"
			if (ca == "-1") != (cb == "-1") {
				sign = "-1"
			}
			w := append(append([]string{}, wa...), wb...)
			i1SqTerms = append(i1SqTerms, map[string]any{"coeff": sign, "word": w})
		}
	}

	// J_3 = A0*B0 - A0*B1 + A1*B0 + A1*B1 - A1
	// Represented as a 5x5 rank-1 Gram block G = L D L^T with basis [A0B0, A0B1, A1B0, A1B1, A1],
	// L = [[1], [-1], [1], [1], [-1]], D = [1].
	lVec := []string{"1", "-1", "1", "1", "-1"}
	gMat := make([][]string, 5)
	lMat := make([][]string, 5)
	for i := 0; i < 5; i++ {
		lMat[i] = []string{lVec[i]}
		gMat[i] = make([]string, 5)
		for j := 0; j < 5; j++ {
			if lVec[i] == lVec[j] {
				gMat[i][j] = "1"
			} else {
				gMat[i][j] = "-1"
			}
		}
	}

	// Attaining two-qubit strategy in Q(sqrt(10), sqrt(15)):
	// Basis: [1, sqrt(10), sqrt(15), sqrt(150)]
	// c = (1/5)*sqrt(10), s = (1/5)*sqrt(15), u = (1/4)*sqrt(10), v = (1/20)*sqrt(150) = (1/4)*sqrt(6).
	z := []string{"0", "0", "0", "0"}
	one := []string{"1", "0", "0", "0"}
	negOne := []string{"-1", "0", "0", "0"}
	u := []string{"0", "1/4", "0", "0"}
	negU := []string{"0", "-1/4", "0", "0"}
	v := []string{"0", "0", "0", "1/20"}
	negV := []string{"0", "0", "0", "-1/20"}
	halfPlusC := []string{"1/2", "1/10", "0", "0"}
	halfMinusC := []string{"1/2", "-1/10", "0", "0"}
	halfS := []string{"0", "0", "1/10", "0"}

	// A0 = Z \otimes I, A1 = X \otimes I
	opA0 := [][][]string{
		{one, z, z, z},
		{z, one, z, z},
		{z, z, negOne, z},
		{z, z, z, negOne},
	}
	opA1 := [][][]string{
		{z, z, one, z},
		{z, z, z, one},
		{one, z, z, z},
		{z, one, z, z},
	}
	// B0 = I \otimes (u Z + v X), B1 = I \otimes (u Z - v X)
	opB0 := [][][]string{
		{u, v, z, z},
		{v, negU, z, z},
		{z, z, u, v},
		{z, z, v, negU},
	}
	opB1 := [][][]string{
		{u, negV, z, z},
		{negV, negU, z, z},
		{z, z, u, negV},
		{z, z, negV, negU},
	}
	rho := [][][]string{
		{halfPlusC, z, z, halfS},
		{z, z, z, z},
		{z, z, z, z},
		{halfS, z, z, halfMinusC},
	}

	return map[string]any{
		"version":      1,
		"mode":         "bound",
		"theorem_name": "tilted_chsh_sqrt10",
		"direction":    "upper",
		"bound":        "10",
		"generators": []map[string]any{
			{"name": "A0", "party": "A", "self_adjoint": true},
			{"name": "A1", "party": "A", "self_adjoint": true},
			{"name": "B0", "party": "B", "self_adjoint": true},
			{"name": "B1", "party": "B", "self_adjoint": true},
		},
		"relations": []map[string]any{
			{"kind": "involution", "gen": "A0"},
			{"kind": "involution", "gen": "A1"},
			{"kind": "involution", "gen": "B0"},
			{"kind": "involution", "gen": "B1"},
			{"kind": "commute", "a": "A0", "b": "B0"},
			{"kind": "commute", "a": "A0", "b": "B1"},
			{"kind": "commute", "a": "A1", "b": "B0"},
			{"kind": "commute", "a": "A1", "b": "B1"},
		},
		"objective": i1SqTerms,
		"gram_blocks": []map[string]any{
			{
				"basis":  [][]string{{"A0", "B0"}, {"A0", "B1"}, {"A1", "B0"}, {"A1", "B1"}, {"A1"}},
				"l":      lMat,
				"d":      []string{"1"},
				"matrix": gMat,
			},
		},
		"attainment": map[string]any{
			"dim":      4,
			"radicals": []int{10, 15},
			"operators": map[string]any{
				"A0": opA0,
				"A1": opA1,
				"B0": opB0,
				"B1": opB1,
			},
			"density_matrix":   rho,
			"linear_objective": i1Terms,
			"linear_value":     []string{"0", "1", "0", "0"}, // sqrt(10)
		},
	}
}

// build4MUBRefutationSpec constructs the gold-standard 4-MUB nonexistence
// refutation in C^2 using traceless Hermitian involutions S_b = 2 P_b - I
// (b = 0..3), pairwise anticommutation S_b S_c + S_c S_b = 0, and the exact
// dimension-2 Amitsur-Levitzki identity s_4(S_0, S_1, S_2, S_3) = 0 on M_2(C).
func build4MUBRefutationSpec() map[string]any {
	names := []string{"S0", "S1", "S2", "S3"}
	// Generate all 24 permutations of (0,1,2,3) with their sign for s_4.
	var s4Terms []map[string]any
	var perm func(arr []int, l int, sign int)
	perm = func(arr []int, l int, sign int) {
		if l == len(arr) {
			w := make([]string, len(arr))
			for i, idx := range arr {
				w[i] = names[idx]
			}
			c := "1"
			if sign < 0 {
				c = "-1"
			}
			s4Terms = append(s4Terms, map[string]any{"coeff": c, "word": w})
			return
		}
		for i := l; i < len(arr); i++ {
			arr[l], arr[i] = arr[i], arr[l]
			nextSign := sign
			if i != l {
				nextSign = -sign
			}
			perm(arr, l+1, nextSign)
			arr[l], arr[i] = arr[i], arr[l]
		}
	}
	perm([]int{0, 1, 2, 3}, 0, 1)

	return map[string]any{
		"version":      1,
		"mode":         "refutation",
		"theorem_name": "mub4_c2_refutation",
		"generators": []map[string]any{
			{"name": "S0", "self_adjoint": true},
			{"name": "S1", "self_adjoint": true},
			{"name": "S2", "self_adjoint": true},
			{"name": "S3", "self_adjoint": true},
		},
		"relations": []map[string]any{
			{"kind": "involution", "gen": "S0"},
			{"kind": "involution", "gen": "S1"},
			{"kind": "involution", "gen": "S2"},
			{"kind": "involution", "gen": "S3"},
			{"kind": "anticommute", "a": "S0", "b": "S1"},
			{"kind": "anticommute", "a": "S0", "b": "S2"},
			{"kind": "anticommute", "a": "S0", "b": "S3"},
			{"kind": "anticommute", "a": "S1", "b": "S2"},
			{"kind": "anticommute", "a": "S1", "b": "S3"},
			{"kind": "anticommute", "a": "S2", "b": "S3"},
			{"kind": "poly", "name": "amitsur_levitzki_s4", "poly": s4Terms},
		},
		"ideal_multipliers": []map[string]any{
			{
				"relation": 10,
				"left":     []map[string]any{{"coeff": "-1/24", "word": []string{"S3", "S2", "S1", "S0"}}},
				"right":    []map[string]any{{"coeff": "1", "word": []string{}}},
			},
		},
	}
}

func TestGoldBenchmarkTiltedCHSHSqrt10(t *testing.T) {
	t.Parallel()
	raw := mustMarshal(t, buildTiltedCHSHSpec())
	spec, err := ParseSpec(raw, DefaultMaxSpecBytes)
	if err != nil {
		t.Fatalf("ParseSpec: %v", err)
	}
	rep, vc := Verify(spec, raw, sha256Hex(raw))
	if rep.Status != statusVerified {
		t.Fatalf("expected verified, got %s (%s: %s)", rep.Status, rep.Reason, rep.Detail)
	}
	if !rep.AttainmentVerified {
		t.Fatalf("expected AttainmentVerified=true")
	}
	leanCode, err := EmitLean(vc)
	if err != nil {
		t.Fatalf("EmitLean: %v", err)
	}
	if err := certkit.LintLeanSource(leanCode); err != nil {
		t.Fatalf("LintLeanSource: %v", err)
	}
	if len(leanCode) > 36000 {
		t.Fatalf("expected TiltedCHSHSqrt10.lean <= 36000 bytes, got %d", len(leanCode))
	}
	for _, forbidden := range []string{"def sosAcc_", "def idealAcc_", "attObjPoly_acc_", "attLinObjPoly_acc_"} {
		if strings.Contains(leanCode, forbidden) {
			t.Fatalf("expected %q to be elided from TiltedCHSHSqrt10.lean", forbidden)
		}
	}
	start := time.Now()
	leancore.Verify(t, "TiltedCHSHSqrt10.lean", leanCode)
	t.Logf("TiltedCHSHSqrt10: cert_bytes=%d lean_bytes=%d lean_wall=%v rewrite_steps=%d",
		len(raw), len(leanCode), time.Since(start), rep.RewriteSteps)
}

func TestGoldBenchmark4MUBRefutationC2(t *testing.T) {
	t.Parallel()
	raw := mustMarshal(t, build4MUBRefutationSpec())
	spec, err := ParseSpec(raw, DefaultMaxSpecBytes)
	if err != nil {
		t.Fatalf("ParseSpec: %v", err)
	}
	rep, vc := Verify(spec, raw, sha256Hex(raw))
	if rep.Status != statusVerified {
		t.Fatalf("expected verified, got %s (%s: %s)", rep.Status, rep.Reason, rep.Detail)
	}
	leanCode, err := EmitLean(vc)
	if err != nil {
		t.Fatalf("EmitLean: %v", err)
	}
	if err := certkit.LintLeanSource(leanCode); err != nil {
		t.Fatalf("LintLeanSource: %v", err)
	}
	if len(leanCode) > 36000 {
		t.Fatalf("expected MUB4RefutationC2.lean <= 36000 bytes, got %d", len(leanCode))
	}
	for _, forbidden := range []string{"def sosAcc_", "def idealAcc_"} {
		if strings.Contains(leanCode, forbidden) {
			t.Fatalf("expected %q to be elided from MUB4RefutationC2.lean", forbidden)
		}
	}
	start := time.Now()
	leancore.Verify(t, "MUB4RefutationC2.lean", leanCode)
	t.Logf("MUB4RefutationC2: cert_bytes=%d lean_bytes=%d lean_wall=%v rewrite_steps=%d",
		len(raw), len(leanCode), time.Since(start), rep.RewriteSteps)
}

func TestNonSelfAdjointAndProjectorLeanReplay(t *testing.T) {
	t.Parallel()

	t.Run("non_self_adjoint_lower", func(t *testing.T) {
		t.Parallel()
		// Lower bound: 0 <= (1/2) * (X*Y)^*(X*Y) = (1/2) * Y^* X^* X Y
		raw := mustMarshal(t, map[string]any{
			"version":      1,
			"mode":         "bound",
			"theorem_name": "non_self_adjoint_lower",
			"direction":    "lower",
			"bound":        "0",
			"generators": []map[string]any{
				{"name": "X", "adjoint": "Xd"},
				{"name": "Xd", "adjoint": "X"},
				{"name": "Y", "adjoint": "Yd"},
				{"name": "Yd", "adjoint": "Y"},
			},
			"objective": []map[string]any{
				{"coeff": "1/2", "word": []string{"Yd", "Xd", "X", "Y"}},
			},
			"squares": []map[string]any{
				{
					"weight": "1/2",
					"poly":   []map[string]any{{"coeff": "1", "word": []string{"X", "Y"}}},
				},
			},
		})
		spec, err := ParseSpec(raw, DefaultMaxSpecBytes)
		if err != nil {
			t.Fatalf("ParseSpec: %v", err)
		}
		rep, vc := Verify(spec, raw, sha256Hex(raw))
		if rep.Status != statusVerified {
			t.Fatalf("expected verified, got %s (%s: %s)", rep.Status, rep.Reason, rep.Detail)
		}
		leanCode, err := EmitLean(vc)
		if err != nil {
			t.Fatalf("EmitLean: %v", err)
		}
		leancore.Verify(t, "NonSelfAdjointLower.lean", leanCode)
	})

	t.Run("ortho_proj_sum", func(t *testing.T) {
		t.Parallel()
		// Orthogonal projectors: P0^2 = P0, P1^2 = P1, P0*P1 = 0, P1*P0 = 0 => 0 <= (P0 + P1) <= 1?
		// Specifically: 1 - (P0 + P1) = (1 - P0 - P1)^*(1 - P0 - P1) mod projector & zero_product!
		rawProj := mustMarshal(t, map[string]any{
			"version":      1,
			"mode":         "bound",
			"theorem_name": "ortho_proj_sum_le_one",
			"direction":    "upper",
			"bound":        "1",
			"generators": []map[string]any{
				{"name": "P0", "self_adjoint": true},
				{"name": "P1", "self_adjoint": true},
			},
			"relations": []map[string]any{
				{"kind": "projector", "gen": "P0"},
				{"kind": "projector", "gen": "P1"},
				{"kind": "zero_product", "a": "P0", "b": "P1"},
				{"kind": "zero_product", "a": "P1", "b": "P0"},
			},
			"objective": []map[string]any{
				{"coeff": "1", "word": []string{"P0"}},
				{"coeff": "1", "word": []string{"P1"}},
			},
			"squares": []map[string]any{
				{
					"weight": "1",
					"poly": []map[string]any{
						{"coeff": "1", "word": []string{}},
						{"coeff": "-1", "word": []string{"P0"}},
						{"coeff": "-1", "word": []string{"P1"}},
					},
				},
			},
		})
		specP, err := ParseSpec(rawProj, DefaultMaxSpecBytes)
		if err != nil {
			t.Fatalf("ParseSpec(proj): %v", err)
		}
		repP, vcP := Verify(specP, rawProj, sha256Hex(rawProj))
		if repP.Status != statusVerified {
			t.Fatalf("expected verified, got %s (%s: %s)", repP.Status, repP.Reason, repP.Detail)
		}
		leanProj, err := EmitLean(vcP)
		if err != nil {
			t.Fatalf("EmitLean(proj): %v", err)
		}
		leancore.Verify(t, "OrthoProjSum.lean", leanProj)
	})
}

func TestNegativeControlIllicitSamePartyCommutation(t *testing.T) {
	t.Parallel()
	// (a1) Undeclared same-party commutation A0*A1 = A1*A0 omitted from relations:
	// Claiming A0*A1 - A1*A0 <= 0 with zero SOS fails poly_mismatch.
	rawOmitted := mustMarshal(t, map[string]any{
		"version":      1,
		"mode":         "bound",
		"theorem_name": "illicit_omitted",
		"direction":    "upper",
		"bound":        "0",
		"generators": []map[string]any{
			{"name": "A0", "party": "A", "self_adjoint": true},
			{"name": "A1", "party": "A", "self_adjoint": true},
		},
		"objective": []map[string]any{
			{"coeff": "1", "word": []string{"A0", "A1"}},
			{"coeff": "-1", "word": []string{"A1", "A0"}},
		},
	})
	spec1, err := ParseSpec(rawOmitted, DefaultMaxSpecBytes)
	if err != nil {
		t.Fatalf("ParseSpec: %v", err)
	}
	rep1, _ := Verify(spec1, rawOmitted, sha256Hex(rawOmitted))
	if rep1.Status != statusRejected || rep1.Reason != "poly_mismatch" {
		t.Fatalf("expected rejected/poly_mismatch, got %s/%s", rep1.Status, rep1.Reason)
	}

	// (a2) Injected same-party commute relation into relations list:
	rawInjected := mustMarshal(t, map[string]any{
		"version":      1,
		"mode":         "bound",
		"theorem_name": "illicit_injected",
		"direction":    "upper",
		"bound":        "0",
		"generators": []map[string]any{
			{"name": "A0", "party": "A", "self_adjoint": true},
			{"name": "A1", "party": "A", "self_adjoint": true},
		},
		"relations": []map[string]any{
			{"kind": "commute", "a": "A0", "b": "A1"},
		},
		"objective": []map[string]any{
			{"coeff": "1", "word": []string{"A0", "A1"}},
			{"coeff": "-1", "word": []string{"A1", "A0"}},
		},
	})
	spec2, err := ParseSpec(rawInjected, DefaultMaxSpecBytes)
	if err != nil {
		t.Fatalf("ParseSpec: %v", err)
	}
	rep2, _ := Verify(spec2, rawInjected, sha256Hex(rawInjected))
	if rep2.Status != statusRejected || rep2.Reason != "illicit_same_party_commutation" {
		t.Fatalf("expected rejected/illicit_same_party_commutation, got %s/%s", rep2.Status, rep2.Reason)
	}

	// (a3) Smuggled same-party commutator via kind="poly":
	rawSmuggled := mustMarshal(t, map[string]any{
		"version":      1,
		"mode":         "bound",
		"theorem_name": "illicit_smuggled",
		"direction":    "upper",
		"bound":        "0",
		"generators": []map[string]any{
			{"name": "A0", "party": "A", "self_adjoint": true},
			{"name": "A1", "party": "A", "self_adjoint": true},
		},
		"relations": []map[string]any{
			{
				"kind": "poly",
				"name": "sneaky_comm",
				"poly": []map[string]any{
					{"coeff": "3", "word": []string{"A0", "A1"}},
					{"coeff": "-3", "word": []string{"A1", "A0"}},
				},
			},
		},
		"objective": []map[string]any{
			{"coeff": "1", "word": []string{"A0", "A1"}},
			{"coeff": "-1", "word": []string{"A1", "A0"}},
		},
	})
	spec3, err := ParseSpec(rawSmuggled, DefaultMaxSpecBytes)
	if err != nil {
		t.Fatalf("ParseSpec: %v", err)
	}
	rep3, _ := Verify(spec3, rawSmuggled, sha256Hex(rawSmuggled))
	if rep3.Status != statusRejected || rep3.Reason != "illicit_same_party_commutation" {
		t.Fatalf("expected rejected/illicit_same_party_commutation, got %s/%s", rep3.Status, rep3.Reason)
	}

	// (a4) Padded/disguised same-party commutator via kind="poly":
	// A0*A1 - A1*A0 + C^2 - 1 = 0 alongside C^2 - 1 = 0 must also be rejected!
	rawPadded := mustMarshal(t, map[string]any{
		"version":      1,
		"mode":         "bound",
		"theorem_name": "illicit_padded",
		"direction":    "upper",
		"bound":        "0",
		"generators": []map[string]any{
			{"name": "A0", "party": "A", "self_adjoint": true},
			{"name": "A1", "party": "A", "self_adjoint": true},
			{"name": "C", "party": "B", "self_adjoint": true},
		},
		"relations": []map[string]any{
			{"kind": "involution", "gen": "C"},
			{
				"kind": "poly",
				"name": "padded_comm",
				"poly": []map[string]any{
					{"coeff": "1", "word": []string{"A0", "A1"}},
					{"coeff": "-1", "word": []string{"A1", "A0"}},
					{"coeff": "1", "word": []string{"C", "C"}},
					{"coeff": "-1", "word": []string{}},
				},
			},
		},
		"objective": []map[string]any{
			{"coeff": "1", "word": []string{"A0", "A1"}},
			{"coeff": "-1", "word": []string{"A1", "A0"}},
		},
		"ideal_multipliers": []map[string]any{
			{
				"relation": 1,
				"left":     []map[string]any{{"coeff": "-1", "word": []string{}}},
				"right":    []map[string]any{{"coeff": "1", "word": []string{}}},
			},
		},
	})
	spec4, err := ParseSpec(rawPadded, DefaultMaxSpecBytes)
	if err != nil {
		t.Fatalf("ParseSpec: %v", err)
	}
	rep4, _ := Verify(spec4, rawPadded, sha256Hex(rawPadded))
	if rep4.Status != statusRejected || rep4.Reason != "illicit_same_party_commutation" {
		t.Fatalf("expected rejected/illicit_same_party_commutation for padded commutator, got %s/%s", rep4.Status, rep4.Reason)
	}
}

func TestNegativeControlNegativeWeight(t *testing.T) {
	t.Parallel()
	// Negative weight in squares:
	rawSq := mustMarshal(t, map[string]any{
		"version":      1,
		"mode":         "refutation",
		"theorem_name": "neg_weight_sq",
		"generators":   []map[string]any{{"name": "A0", "self_adjoint": true}},
		"squares": []map[string]any{
			{"weight": "-1", "poly": []map[string]any{{"coeff": "1", "word": []string{}}}},
		},
	})
	spec1, err := ParseSpec(rawSq, DefaultMaxSpecBytes)
	if err != nil {
		t.Fatalf("ParseSpec: %v", err)
	}
	rep1, _ := Verify(spec1, rawSq, sha256Hex(rawSq))
	if rep1.Status != statusRejected || rep1.Reason != "negative_weight" {
		t.Fatalf("expected rejected/negative_weight, got %s/%s", rep1.Status, rep1.Reason)
	}

	// Negative weight in gram_blocks.d:
	rawGram := mustMarshal(t, map[string]any{
		"version":      1,
		"mode":         "refutation",
		"theorem_name": "neg_weight_gram",
		"generators":   []map[string]any{{"name": "A0", "self_adjoint": true}},
		"gram_blocks": []map[string]any{
			{
				"basis": [][]string{{}},
				"l":     [][]string{{"1"}},
				"d":     []string{"-1/2"},
			},
		},
	})
	spec2, err := ParseSpec(rawGram, DefaultMaxSpecBytes)
	if err != nil {
		t.Fatalf("ParseSpec: %v", err)
	}
	rep2, _ := Verify(spec2, rawGram, sha256Hex(rawGram))
	if rep2.Status != statusRejected || rep2.Reason != "negative_weight" {
		t.Fatalf("expected rejected/negative_weight, got %s/%s", rep2.Status, rep2.Reason)
	}
}

func TestNegativeControlClaimed3MUBRefutationC2(t *testing.T) {
	t.Parallel()
	// 3 MUBs exist in C^2 (Pauli eigenbases X, Y, Z), so any refutation attempt
	// under involutions S_b^2 = 1 and pairwise anticommutation S_b S_c + S_c S_b = 0
	// MUST be rejected fail-closed!
	raw := mustMarshal(t, map[string]any{
		"version":      1,
		"mode":         "refutation",
		"theorem_name": "claimed_3mub_refutation",
		"generators": []map[string]any{
			{"name": "S0", "self_adjoint": true},
			{"name": "S1", "self_adjoint": true},
			{"name": "S2", "self_adjoint": true},
		},
		"relations": []map[string]any{
			{"kind": "involution", "gen": "S0"},
			{"kind": "involution", "gen": "S1"},
			{"kind": "involution", "gen": "S2"},
			{"kind": "anticommute", "a": "S0", "b": "S1"},
			{"kind": "anticommute", "a": "S0", "b": "S2"},
			{"kind": "anticommute", "a": "S1", "b": "S2"},
		},
		"squares": []map[string]any{
			{
				"weight": "1",
				"poly": []map[string]any{
					{"coeff": "1", "word": []string{"S0", "S1", "S2"}},
				},
			},
		},
	})
	spec, err := ParseSpec(raw, DefaultMaxSpecBytes)
	if err != nil {
		t.Fatalf("ParseSpec: %v", err)
	}
	rep, _ := Verify(spec, raw, sha256Hex(raw))
	if rep.Status != statusRejected || rep.Reason != "poly_mismatch" {
		t.Fatalf("expected rejected/poly_mismatch for 3-MUB refutation, got %s/%s", rep.Status, rep.Reason)
	}
}

func TestNegativeControlsGramAndAttainment(t *testing.T) {
	t.Parallel()
	// Non-symmetric Gram matrix:
	rawNonSym := mustMarshal(t, map[string]any{
		"version":      1,
		"mode":         "bound",
		"theorem_name": "nonsym_gram",
		"direction":    "lower",
		"bound":        "0",
		"generators":   []map[string]any{{"name": "A0", "self_adjoint": true}},
		"objective":    []map[string]any{{"coeff": "1", "word": []string{}}},
		"gram_blocks": []map[string]any{
			{
				"basis":  [][]string{{}, {"A0"}},
				"l":      [][]string{{"1"}, {"0"}},
				"d":      []string{"1"},
				"matrix": [][]string{{"1", "1"}, {"0", "0"}},
			},
		},
	})
	s1, err := ParseSpec(rawNonSym, DefaultMaxSpecBytes)
	if err != nil {
		t.Fatalf("ParseSpec: %v", err)
	}
	r1, _ := Verify(s1, rawNonSym, sha256Hex(rawNonSym))
	if r1.Status != statusRejected || r1.Reason != "gram_not_symmetric" {
		t.Fatalf("expected gram_not_symmetric, got %s/%s", r1.Status, r1.Reason)
	}

	// Mismatched Gram matrix != L D L^T:
	rawMismatch := mustMarshal(t, map[string]any{
		"version":      1,
		"mode":         "bound",
		"theorem_name": "mismatch_gram",
		"direction":    "lower",
		"bound":        "0",
		"generators":   []map[string]any{{"name": "A0", "self_adjoint": true}},
		"objective":    []map[string]any{{"coeff": "1", "word": []string{}}},
		"gram_blocks": []map[string]any{
			{
				"basis":  [][]string{{}},
				"l":      [][]string{{"1"}},
				"d":      []string{"1"},
				"matrix": [][]string{{"2"}},
			},
		},
	})
	s2, err := ParseSpec(rawMismatch, DefaultMaxSpecBytes)
	if err != nil {
		t.Fatalf("ParseSpec: %v", err)
	}
	r2, _ := Verify(s2, rawMismatch, sha256Hex(rawMismatch))
	if r2.Status != statusRejected || r2.Reason != "gram_mismatch" {
		t.Fatalf("expected gram_mismatch, got %s/%s", r2.Status, r2.Reason)
	}

	// Attainment with tampered linear_value:
	badAtt := buildTiltedCHSHSpec()
	badAtt["attainment"].(map[string]any)["linear_value"] = []string{"0", "2", "0", "0"}
	rawBadAtt := mustMarshal(t, badAtt)
	s3, err := ParseSpec(rawBadAtt, DefaultMaxSpecBytes)
	if err != nil {
		t.Fatalf("ParseSpec: %v", err)
	}
	r3, _ := Verify(s3, rawBadAtt, sha256Hex(rawBadAtt))
	if r3.Status != statusRejected || r3.Reason != "attainment_linear_mismatch" {
		t.Fatalf("expected attainment_linear_mismatch, got %s/%s", r3.Status, r3.Reason)
	}
}

func TestStrictJSONAndCLIAtomicPublish(t *testing.T) {
	t.Parallel()
	// Duplicate JSON key rejected:
	dupJSON := `{"version":1,"version":1,"mode":"refutation","theorem_name":"t","generators":[{"name":"A","self_adjoint":true}]}`
	if _, err := ParseSpec([]byte(dupJSON), DefaultMaxSpecBytes); err == nil {
		t.Fatalf("expected duplicate JSON key to fail")
	}

	// Trailing token rejected:
	trailJSON := `{"version":1,"mode":"refutation","theorem_name":"t","generators":[{"name":"A","self_adjoint":true}]} 123`
	if _, err := ParseSpec([]byte(trailJSON), DefaultMaxSpecBytes); err == nil {
		t.Fatalf("expected trailing token to fail")
	}

	// Unknown field rejected:
	unkJSON := `{"version":1,"mode":"refutation","theorem_name":"t","extra":1,"generators":[{"name":"A","self_adjoint":true}]}`
	if _, err := ParseSpec([]byte(unkJSON), DefaultMaxSpecBytes); err == nil {
		t.Fatalf("expected unknown field to fail")
	}

	// CLI atomic publish, no-clobber, -force, symlink, and aliasing checks:
	dir := t.TempDir()
	specPath := filepath.Join(dir, "spec.json")
	raw := mustMarshal(t, build4MUBRefutationSpec())
	if err := os.WriteFile(specPath, raw, 0o600); err != nil {
		t.Fatal(err)
	}

	emitPath := filepath.Join(dir, "out.lean")
	var stdout, stderr bytes.Buffer
	code := run([]string{"-spec", specPath, "-emit", emitPath, "-format", "json"}, strings.NewReader(""), &stdout, &stderr)
	if code != certkit.ExitOK {
		t.Fatalf("expected exit 0, got %d (stderr: %s)", code, stderr.String())
	}
	if !strings.Contains(stdout.String(), `"status": "verified"`) {
		t.Fatalf("unexpected stdout: %s", stdout.String())
	}

	// No-clobber without -force must fail BEFORE writing stdout!
	stdout.Reset()
	stderr.Reset()
	code = run([]string{"-spec", specPath, "-emit", emitPath, "-format", "json"}, strings.NewReader(""), &stdout, &stderr)
	if code != certkit.ExitInvalid {
		t.Fatalf("expected exit 1 on no-clobber, got %d", code)
	}
	if stdout.Len() != 0 {
		t.Fatalf("expected empty stdout when -emit publish fails, got %q", stdout.String())
	}

	// With -force, overwrite succeeds:
	stdout.Reset()
	stderr.Reset()
	code = run([]string{"-spec", specPath, "-emit", emitPath, "-force", "-format", "markdown"}, strings.NewReader(""), &stdout, &stderr)
	if code != certkit.ExitOK {
		t.Fatalf("expected exit 0 with -force, got %d (stderr: %s)", code, stderr.String())
	}
	if !strings.Contains(stdout.String(), "VERIFIED") {
		t.Fatalf("expected markdown VERIFIED, got %s", stdout.String())
	}

	// Aliasing -emit == -spec must fail even with -force:
	stdout.Reset()
	stderr.Reset()
	code = run([]string{"-spec", specPath, "-emit", specPath, "-force"}, strings.NewReader(""), &stdout, &stderr)
	if code != certkit.ExitInvalid {
		t.Fatalf("expected exit 1 on input/output alias, got %d", code)
	}
	if stdout.Len() != 0 {
		t.Fatalf("expected empty stdout on alias error, got %q", stdout.String())
	}

	// Symlink -spec must fail:
	symSpec := filepath.Join(dir, "sym_spec.json")
	if err := os.Symlink(specPath, symSpec); err != nil {
		t.Fatal(err)
	}
	stdout.Reset()
	stderr.Reset()
	code = run([]string{"-spec", symSpec}, strings.NewReader(""), &stdout, &stderr)
	if code != certkit.ExitUsage {
		t.Fatalf("expected exit 2 on symlink -spec, got %d", code)
	}

	// Symlink -emit must fail even with -force:
	symEmit := filepath.Join(dir, "sym_emit.lean")
	if err := os.Symlink(emitPath, symEmit); err != nil {
		t.Fatal(err)
	}
	stdout.Reset()
	stderr.Reset()
	code = run([]string{"-spec", specPath, "-emit", symEmit, "-force"}, strings.NewReader(""), &stdout, &stderr)
	if code != certkit.ExitInvalid {
		t.Fatalf("expected exit 1 on symlink -emit, got %d", code)
	}

	// Stdin -spec - with -format lean:
	stdout.Reset()
	stderr.Reset()
	code = run([]string{"-spec", "-", "-format", "lean"}, bytes.NewReader(raw), &stdout, &stderr)
	if code != certkit.ExitOK {
		t.Fatalf("expected exit 0 for stdin lean format, got %d (stderr: %s)", code, stderr.String())
	}
	if !strings.Contains(stdout.String(), "theorem mub4_c2_refutation") {
		t.Fatalf("expected Lean theorem in stdout")
	}
}

func TestEmittedLeanTamperNegativeControls(t *testing.T) {
	t.Parallel()
	// Small verified bound certificate with Gram LDL^T, SOS square, ideal
	// multiplier, and 2x2 attainment witness:
	//   1 - A0 = (1/2)(1 - A0)^*(1 - A0) - (1/2)(A0^2 - 1), attained by A0 = Z, rho = |0><0|.
	z := []string{"0"}
	one := []string{"1"}
	negOne := []string{"-1"}
	raw := mustMarshal(t, map[string]any{
		"version":      1,
		"mode":         "bound",
		"theorem_name": "tamper_ctrl",
		"direction":    "upper",
		"bound":        "1",
		"generators": []map[string]any{
			{"name": "A0", "self_adjoint": true},
		},
		"relations": []map[string]any{
			{"kind": "involution", "gen": "A0"},
		},
		"objective": []map[string]any{
			{"coeff": "1", "word": []string{"A0"}},
		},
		"gram_blocks": []map[string]any{
			{
				"basis":  [][]string{{}, {"A0"}},
				"l":      [][]string{{"1"}, {"-1"}},
				"d":      []string{"1/2"},
				"matrix": [][]string{{"1/2", "-1/2"}, {"-1/2", "1/2"}},
			},
		},
		"attainment": map[string]any{
			"dim":      2,
			"radicals": []int{},
			"operators": map[string]any{
				"A0": [][][]string{{one, z}, {z, negOne}},
			},
			"density_matrix":   [][][]string{{one, z}, {z, z}},
			"linear_objective": []map[string]any{{"coeff": "1", "word": []string{"A0"}}},
			"linear_value":     one,
		},
	})
	spec, err := ParseSpec(raw, DefaultMaxSpecBytes)
	if err != nil {
		t.Fatalf("ParseSpec: %v", err)
	}
	rep, vc := Verify(spec, raw, sha256Hex(raw))
	if rep.Status != statusVerified {
		t.Fatalf("expected verified, got %s (%s: %s)", rep.Status, rep.Reason, rep.Detail)
	}
	baseLean, err := EmitLean(vc)
	if err != nil {
		t.Fatalf("EmitLean: %v", err)
	}
	if err := certkit.LintLeanSource(baseLean); err != nil {
		t.Fatalf("LintLeanSource: %v", err)
	}

	// Adjacent positive control: untampered emitted Lean must kernel-check cleanly.
	ran, err := leancore.Check(context.Background(), "", "TamperCtrlPos.lean", baseLean)
	if err != nil {
		t.Fatalf("positive control failed Lean check: %v", err)
	}
	if !ran {
		if os.Getenv(leancore.RequireEnvVar) != "" {
			t.Fatalf("%s set but leancore.Check did not run Lean", leancore.RequireEnvVar)
		}
		t.Skip("lean not on PATH; skipping emitted-Lean tamper negative controls")
	}

	replaceExact := func(t *testing.T, src, old, new string) string {
		t.Helper()
		if !strings.Contains(src, old) {
			t.Fatalf("expected snippet %q in emitted Lean", old)
		}
		return strings.Replace(src, old, new, 1)
	}

	cases := []struct {
		name     string
		filename string
		mutate   func(t *testing.T, src string) string
		wantErr  string
	}{
		{
			name:     "sos_coeff",
			filename: "TamperSOSCoeff.lean",
			mutate: func(t *testing.T, src string) string {
				return replaceExact(t, src,
					"def sosChunk_0 : List (Prod Nat Poly) := [\n  (1, [(1, []), ((-1), [0])])\n]",
					"def sosChunk_0 : List (Prod Nat Poly) := [\n  (2, [(1, []), ((-1), [0])])\n]")
			},
			wantErr: "polyEqB",
		},
		{
			name:     "ideal_rel_index",
			filename: "TamperIdealRelIdx.lean",
			mutate: func(t *testing.T, src string) string {
				return replaceExact(t, src,
					"def idealChunk_0 : List (Prod Nat (Prod Poly Poly)) := [\n  (0, (",
					"def idealChunk_0 : List (Prod Nat (Prod Poly Poly)) := [\n  (1, (")
			},
			wantErr: "polyEqB",
		},
		{
			name:     "gram_entry",
			filename: "TamperGramEntry.lean",
			mutate: func(t *testing.T, src string) string {
				return replaceExact(t, src,
					"def gramMat_0 : List (List Int) := [\n  [1, (-1)],",
					"def gramMat_0 : List (List Int) := [\n  [2, (-1)],")
			},
			wantErr: "intMatEqB",
		},
		{
			name:     "attainment_coeff",
			filename: "TamperAttCoeff.lean",
			mutate: func(t *testing.T, src string) string {
				return replaceExact(t, src,
					"def attObjPoly : Poly := [(1, [0])]",
					"def attObjPoly : Poly := [(2, [0])]")
			},
			wantErr: "qiEqB",
		},
		{
			name:     "attainment_row_shape",
			filename: "TamperAttRowShape.lean",
			mutate: func(t *testing.T, src string) string {
				return replaceExact(t, src,
					"def attOp_0 : QIMat := [[{ c0 := 1, c1 := 0, c2 := 0, c3 := 0 }, { c0 := 0, c1 := 0, c2 := 0, c3 := 0 }],",
					"def attOp_0 : QIMat := [[{ c0 := 1, c1 := 0, c2 := 0, c3 := 0 }],")
			},
			wantErr: "qiMatEqB",
		},
	}

	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			tampered := tc.mutate(t, baseLean)
			ran, err := leancore.Check(context.Background(), "", tc.filename, tampered)
			if !ran {
				t.Fatalf("expected lean kernel to execute (ran == true) for %s", tc.name)
			}
			if err == nil {
				t.Fatalf("expected tampered %s to be rejected by Lean kernel, but it passed", tc.name)
			}
			if !strings.Contains(err.Error(), tc.wantErr) {
				t.Fatalf("expected Lean error for %s to mention %q, got:\n%v", tc.name, tc.wantErr, err)
			}
		})
	}
}

func TestParseSpecRejectsKeywordCollisionAndNullRelations(t *testing.T) {
	cases := []struct {
		name string
		raw  string
	}{
		{
			name: "extra_lean_keyword_forall",
			raw:  `{"version":1,"mode":"refutation","theorem_name":"forall","generators":[{"name":"x","self_adjoint":true}]}`,
		},
		{
			name: "generated_decl_collision",
			raw:  `{"version":1,"mode":"refutation","theorem_name":"free_algebra_identity","generators":[{"name":"x","self_adjoint":true}]}`,
		},
		{
			name: "generated_prefix_collision",
			raw:  `{"version":1,"mode":"refutation","theorem_name":"rel_0","generators":[{"name":"x","self_adjoint":true}]}`,
		},
		{
			name: "generated_gram_symm_prefix_collision",
			raw:  `{"version":1,"mode":"refutation","theorem_name":"gram_symm_0","generators":[{"name":"x","self_adjoint":true}]}`,
		},
		{
			name: "generated_att_rel_prefix_collision",
			raw:  `{"version":1,"mode":"refutation","theorem_name":"attRelPoly_0","generators":[{"name":"x","self_adjoint":true}]}`,
		},
		{
			name: "generated_att_decl_collision",
			raw:  `{"version":1,"mode":"refutation","theorem_name":"qiZero","generators":[{"name":"x","self_adjoint":true}]}`,
		},
		{
			name: "generated_att_ops_collision",
			raw:  `{"version":1,"mode":"refutation","theorem_name":"attOps","generators":[{"name":"x","self_adjoint":true}]}`,
		},
		{
			name: "explicit_null_relations",
			raw:  `{"version":1,"mode":"refutation","theorem_name":"null_rel_test","generators":[{"name":"x","self_adjoint":true}],"relations":null}`,
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if _, err := ParseSpec([]byte(tc.raw), DefaultMaxSpecBytes); err == nil {
				t.Fatalf("expected ParseSpec to reject %s, got nil error", tc.name)
			}
		})
	}
}
