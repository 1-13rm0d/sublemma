package main

import (
	"context"
	"math/big"
	"os"
	"strings"
	"testing"

	"github.com/1-13rm0d/sublemma/tools/internal/toolindex"
)

func TestFiniteNative(t *testing.T) {
	const tool = "finite-enum"
	t.Setenv("PATH", buildRealTool(t, "../"+tool, tool)+":"+os.Getenv("PATH"))
	for _, typ := range []string{
		"∀ x : Fin 5, x.val < 5",
		"∀ b : Bool, b = true ∨ ¬ (b = true)",
		"∀ x : ZMod 5, x + 5 = x",
		"∀ x : ℤ, -2 ≤ x ∧ x ≤ 3 → 2 ∣ x * (x + 1) ∧ x ^ 2 ≥ 0",
		"∀ x : Int, x ∈ Finset.Icc 1 5 → x / 2 ≤ x ∧ x % 2 < 2",
		"∀ (b : Bool) (i : Fin 3), b = false → i - i = 0",
	} {
		p, code, spec := realCart(t, tool, "forall_check", typ)
		if spec["max_bits"] != float64(256) || spec["max_decisions"] != float64(cartLimit) {
			t.Fatal(spec)
		}
		for _, bad := range []string{strings.Replace(code, "i.val / 1", "i.val / 2", 1), strings.Replace(code, "predicate a = true", "predicate a = false", 1), strings.Replace(code, "v0 _a", "v1 _a", 1)} {
			if _, _, err := p.verifyAndBind(bad); err == nil {
				t.Fatal("accepted tamper", typ)
			}
		}
	}
	for _, typ := range []string{"∀ x : Fin 4, ∃ y : Fin 4, x + y = 0", "∀ x : Bool, ∃ y : Bool, x ≠ y", "∀ x : ℤ, x ∈ Set.Icc (-2) 2 → ∃ y : ℤ, -2 ≤ y ∧ y ≤ 2 ∧ x = y"} {
		p, code, spec := realCart(t, tool, "forall_exists", typ)
		if spec["witness_vars"] == nil {
			t.Fatal(spec)
		}
		if _, _, err := p.verifyAndBind(strings.Replace(code, "#[0,", "#[1,", 1)); strings.Contains(code, "#[0,") && err == nil {
			t.Fatal("accepted wrong witness")
		}
		if _, _, err := p.verifyAndBind(strings.Replace(code, "#[", "#[999, ", 1)); err == nil {
			t.Fatal("accepted extra witness")
		}
	}
}

func TestFiniteRejectAndPrecedence(t *testing.T) {
	for _, typ := range []string{"∀ x : Fin 100001, x = x", "∀ x : Fin 1000, ∃ y : Fin 101, x.val = y.val", "∀ x : Int, -9223372036854775808 ≤ x ∧ x ≤ 9223372036854775807 → x = x", "∀ x : Fin 3, ∃ x : Fin 3, x = x", "∀ x : Fin 4, x ^ x = x", "∀ x : Bool, x + 1 = x", "∀ x : Fin 2, f x = x", "∀ x : Int, x = x", "∀ (x : Fin 2) (h : True), x = x", "∀ x : Other.Fin 3, x = x"} {
		if _, ok := adaptFiniteEnum(cartStatement(t, typ)); ok {
			t.Error(typ)
		}
	}
	for typ, want := range map[string]string{"∀ n : Nat, 1 ≤ n → n ≤ 5 → n ≠ 8": "arith-witness", "∀ x : ℚ, x ≤ 1 → x ≤ 2": "farkas-cert", "∀ x : ZMod 3, x ^ 2 ≠ 2": "residue-cert", "∀ x : Fin 3, x = x": "finite-enum"} {
		p, ok := adaptStatementForStage(cartStatement(t, typ), false)
		if !ok || p.toolName != want {
			t.Error(typ, p)
		}
	}
}

func TestFiniteBindingsAndFallback(t *testing.T) {
	for _, tool := range []string{"finite-enum", "residue-cert"} {
		t.Setenv("PATH", buildRealTool(t, "../"+tool, tool)+":"+os.Getenv("PATH"))
	}
	const finite = "finite-enum"
	const residue = "residue-cert"
	for _, tc := range []struct {
		header, route string
		refute        bool
	}{
		{"goal : ∀ x : ℤ, -5 ≤ x ∧ x ≤ 5 → x * x ≠ 9", finite, true},
		{"goal : ∀ x : Bool, ∃ y : Bool, x = y ∧ y = true", finite, true},
		{"goal : ∀ x : Fin 3, ∃ (b : Bool) (y : Fin 3), b = false ∧ x = y ∧ y = 0", finite, true},
		{"goal : ∀ x : ℤ, -2 ≤ x ∧ x ≤ 2 → ∃ y : ℤ, (-1 ≤ y ∧ y ≤ 1) ∧ x = y", finite, true},
		{"goal : ∀ x : Fin 4, x.val < 3", finite, true},
		{"goal : ∀ x : Bool, x = true", finite, true},
		{"goal : ∀ x : ZMod 3, x ^ 2 ≠ 1", residue + "," + finite, true},
		{"goal : ∀ x : ZMod 3, x ^ 2 ≠ 2", residue, false},
		{"goal : ∀ x : Fin 4, ∃ y : Fin 4, x + y = 0 ∧ x = y", finite, true},
		{"goal : ∀ (b : Bool) (x : Fin 3), b = false ∨ x.val < 2", finite, true},
		{"goal : ∀ x : ℤ, x ∈ Set.Icc (-2) 2 → ∃ y : ℤ, -1 ≤ y ∧ y ≤ 1 ∧ x = y", finite, true},
		{"goal : ∀ x : ℤ, x ∈ Finset.Icc (-2) 2 → ∃ y : ℤ, y ∈ Finset.Icc 0 1 ∧ x = y", finite, true},
		{"goal : ∀ x : ZMod 4, ∃ y : ZMod 4, x + y = 0 ∧ x = y", finite, true},
		{"goal : ∀ x : ZMod 4, ∃ y : ZMod 4, x + y = 0", finite, false},
		{"goal : ∀ (x y : ZMod 5), x + y = y + x", finite, false},
		{"goal : ∀ x : ℤ, 0 ≤ x ∧ x ≤ 2 → (-1) - 2 = -3", finite, false},
		{"goal : ∀ x : ℤ, 0 ≤ x ∧ x ≤ 2 → 1 - 2 = -1", finite, false},
		{"goal (x : ZMod 3) : x ^ 2 ≠ 2", residue, false},
		{"goal (x : ℤ) : -2 ≤ x ∧ x ≤ 3 → x ^ 2 ≥ 0", finite, false},
		{"goal (x : ℤ) : -2 ≤ x ∧ x ≤ 3 → x ≠ 1", finite, true},
		{"goal (x : Fin 5) : x.val < 5", finite, false},
		{"goal : orderOf (-2 : ZMod 7) = 6", residue, false},
	} {
		t.Run(tc.header, func(t *testing.T) {
			src := "namespace Demo\nlemma " + tc.header + " := by sorry\nend Demo"
			want, header := "proved_t0", "lemma "+tc.header
			if tc.refute {
				s, err := parseStatement(src, true)
				if err != nil {
					t.Fatal(err)
				}
				closed, ok := universallyClosed(s)
				if !ok {
					t.Fatal(src)
				}
				want, header = "refuted_t0", "theorem goal : ¬ ("+closed.rawType+")"
			}
			pipe := setup(t, verifyFunc(func(_ context.Context, code, decl string) ([]string, error) {
				if decl != "Demo.goal" || !strings.Contains(code, "namespace Demo\n"+header+" := by\n") || strings.Contains(code, "intro  ") {
					t.Fatal(code)
				}
				if strings.Contains(src, "x y : ZMod") && strings.Count(code, "ZMod.natCast_zmod_val") != 1 {
					t.Fatal(code)
				}
				return []string{}, nil
			}))
			pipe.runner = commands{}
			r := pipe.run(t.Context(), &src, "", "")
			if r.Verdict != want || strings.Join(r.Matched, ",") != tc.route {
				t.Fatal(r)
			}
		})
	}
}

func TestFiniteCounterexampleTampering(t *testing.T) {
	const tool = "finite-enum"
	t.Setenv("PATH", buildRealTool(t, "../"+tool, tool)+":"+os.Getenv("PATH"))
	for _, typ := range []string{"∀ x : Fin 4, x = 0", "∀ x : Fin 4, ∃ y : Fin 4, x + y = 0 ∧ x = y"} {
		p, ok := adaptFiniteEnum(cartStatement(t, typ))
		if !ok {
			t.Fatal(typ)
		}
		code, err := (commands{}).Run(t.Context(), toolindex.ToolEntry{Name: tool, Role: "certifier"}, p.nativeQuery)
		if err != nil {
			t.Fatal(err)
		}
		if _, _, err := p.verifyAndBind(code); err != nil || !p.refute {
			t.Fatal(err, code)
		}
		for _, bad := range []string{
			strings.Replace(code, "counterexample : A := 1", "counterexample : A := 4", 1),
			strings.Replace(code, "counterexampleTuple : Int := 1", "counterexampleTuple : Int := 0", 1),
			strings.Replace(code, "by decide +kernel", "by decide", 1),
			strings.Replace(code, "cases bad", "contradiction", 1),
			strings.ReplaceAll(code, ":= 1\n", ":= 0\n"),
			strings.ReplaceAll(code, ":= 1\n", ":= 3\n"),
			code + "\n",
		} {
			if _, _, err := p.verifyAndBind(bad); err != errEnum {
				t.Fatal(err, bad)
			}
		}
	}
}

func TestFinitePlanFailures(t *testing.T) {
	src := "lemma goal : ∀ x : ZMod 3, x ^ 2 ≠ 1 := by sorry"
	pipe := setup(t, nil)
	pipe.runner = artifact("")
	r := pipe.run(t.Context(), &src, "", "")
	unresolved(t, r)
	if strings.Join(r.Matched, ",") != "residue-cert,finite-enum" {
		t.Fatal(r)
	}
	pipe.runner = artifact("theorem bogus : True := by trivial")
	r = pipe.run(t.Context(), &src, "", "")
	unresolved(t, r)
	last := r.Stages[len(r.Stages)-1]
	if strings.Join(r.Matched, ",") != "residue-cert" || last.Name != "kernel_verify" || last.Status != "rejected" {
		t.Fatal(r)
	}
}

func TestFiniteNatSubRejectsNegativeOperands(t *testing.T) {
	for _, pair := range [][2]int64{{-1, 2}, {1, -2}} {
		node := enumOp("nat_sub", "", enumTerm{json: big.NewInt(pair[0])}, enumTerm{json: big.NewInt(pair[1])})
		if enumEval(node.json, nil) != nil {
			t.Fatal(pair)
		}
	}
}
