package main

import (
	"context"
	"encoding/json"
	"os"
	"strings"
	"testing"

	"github.com/1-13rm0d/sublemma/tools/internal/toolindex"
)

func cartStatement(t *testing.T, typ string) *parsedStmt {
	t.Helper()
	s, err := parseStatement("namespace Demo\nlemma goal : "+typ+" := by sorry\nend Demo", true)
	if err != nil {
		t.Fatal(err)
	}
	return s
}

func realCart(t *testing.T, tool, mode, typ string) (*adaptedPlan, string, map[string]any) {
	t.Helper()
	s := cartStatement(t, typ)
	p, ok := adaptStatementForStage(s, false)
	if !ok || p.toolName != tool {
		t.Fatalf("wrong route for %s: %+v", typ, p)
	}
	var spec map[string]any
	if err := json.Unmarshal([]byte(strings.TrimPrefix(p.nativeQuery, tool+" ")), &spec); err != nil || spec["mode"] != mode {
		t.Fatal(p.nativeQuery, err)
	}
	code, err := (commands{}).Run(t.Context(), toolindex.ToolEntry{Name: tool, Role: "certifier"}, p.nativeQuery)
	if err != nil {
		t.Fatal(p.nativeQuery, err)
	}
	bound, name, err := p.verifyAndBind(code)
	if err != nil || name != "Demo.goal" || !strings.Contains(bound, s.rawHeader+" := by") {
		t.Fatal(err, code, bound)
	}
	if _, err := audit(bound, true); err != nil {
		t.Fatal(err)
	}
	for _, suffix := range []string{"axiom bad : False", "theorem bad : True := by trivial", "def bad := 0", "private theorem bad : True := by sorry", "native_decide", "admit"} {
		if _, _, err := p.verifyAndBind(code + "\n" + suffix); err == nil {
			t.Fatal("accepted", suffix)
		}
	}
	src := "namespace Demo\n" + s.rawHeader + " := by sorry\nend Demo"
	for _, bad := range []bool{false, true} {
		pipe := setup(t, verifyFunc(func(_ context.Context, c, d string) ([]string, error) {
			if d != name || c != bound {
				t.Fatal("wrong verifier input")
			}
			if bad {
				return []string{"untrusted"}, nil
			}
			return []string{}, nil
		}))
		pipe.runner = artifact(code)
		r := pipe.run(t.Context(), &src, "", "")
		if bad {
			unresolved(t, r)
		} else if r.Verdict != "proved_t0" {
			t.Fatal(r)
		}
	}
	return p, code, spec
}

func TestResidueNative(t *testing.T) {
	const tool = "residue-cert"
	t.Setenv("PATH", buildRealTool(t, "../"+tool, tool)+":"+os.Getenv("PATH"))
	for _, typ := range []string{"orderOf (2 : ZMod 7) = 3", "orderOf (↑2 : ZMod 7) = 3"} {
		p, code, spec := realCart(t, tool, "order", typ)
		if spec["expected_order"] != float64(3) || spec["base"] != float64(2) || spec["modulus"] != float64(7) {
			t.Fatal(spec)
		}
		if _, _, err := p.verifyAndBind(strings.ReplaceAll(code, "= 3 :=", "= 4 :=")); err == nil {
			t.Fatal("wrong order")
		}
	}
	p, code, spec := realCart(t, tool, "obstruction", "∀ (x₁ : ZMod 3), x₁ ^ 2 + -1 ≠ 1")
	if spec["max_modulus"] != float64(3) || spec["expression"].(map[string]any)["op"] != "+" {
		t.Fatal(spec)
	}
	for _, bad := range []string{strings.ReplaceAll(code, "ZMod 3", "ZMod 4"), strings.ReplaceAll(code, "[1]", "[0]"), strings.ReplaceAll(code, "+ (-1", "- (-1")} {
		if _, _, err := p.verifyAndBind(bad); err == nil {
			t.Fatal("accepted altered modular statement")
		}
	}
	for _, typ := range []string{"∀ x : ℤ, x ^ 2 ≠ -1", "¬ ∃ (x y : ℤ), x * x + y ^ 2 = 3"} {
		p, code, spec := realCart(t, tool, "search_obstruction", typ)
		if spec["min_modulus"] != float64(2) || spec["max_modulus"] != float64(64) || spec["max_assignments"] != float64(cartLimit) {
			t.Fatal(spec)
		}
		fallback, _, _ := strings.Cut(code, "theorem ResidueCert.intObstructed")
		if _, _, err := p.verifyAndBind(fallback); err == nil {
			t.Fatal("accepted modular-only proof")
		}
	}
}

func TestResidueReject(t *testing.T) {
	for _, typ := range []string{"orderOf (2 : ZMod 4) = 1", "orderOf (2 : ZMod 1) = 1", "orderOf (3 : ZMod 1000000000001) = 4", "orderOf (2 : ZMod 5) = 0", "Other.orderOf (2 : ZMod 7) = 3", "∀ x : ℤ, x ^ x ≠ 1", "∀ x : ℤ, x ^ (-1) ≠ 2", "∀ x : ℤ, x % 2 ≠ 3", "∀ x : ℤ, x > 2 → x ≠ 1", "∀ x x : ℤ, x ≠ 0", "∀ (x : ZMod 3) (y : ZMod 5), x ≠ 0", "∀ x y : ZMod 317, x * y ≠ 2", "∀ x : ℤ, x + y ≠ 2", "∀ x : ℤ, x ^ 18446744073709551616 ≠ 2"} {
		if _, ok := adaptResidueCert(cartStatement(t, typ)); ok {
			t.Error(typ)
		}
	}
}

func TestCartesianParseAndCollisions(t *testing.T) {
	for _, lhs := range []string{"-1 ^ 2", "x ^ 2 + -1 ^ 2", "(-1) ^ 2", "x ^ 2 + (-1) ^ 2"} {
		s := cartStatement(t, "∀ x : ZMod 3, "+lhs+" ≠ 2")
		_, residue := adaptResidueCert(s)
		_, finite := adaptFiniteEnum(cartStatement(t, "∀ x : ℤ, 0 ≤ x ∧ x ≤ 3 → "+lhs+" ≠ 2"))
		want := strings.Contains(lhs, "(-1)")
		if residue != want || finite != want {
			t.Errorf("%s: residue=%v finite=%v", lhs, residue, finite)
		}
	}
	reject := func(src string) {
		t.Helper()
		s, err := parseStatement(src, true)
		if err != nil {
			t.Fatal(src, err)
		}
		if _, ok := adaptResidueCert(s); ok {
			t.Error("residue", src)
		}
		if _, ok := adaptFiniteEnum(s); ok {
			t.Error("finite", src)
		}
	}
	for _, ns := range []string{"FiniteEnum", "ResidueCert"} {
		reject("namespace " + ns + "\nlemma goal : ∀ x : ZMod 3, x ^ 2 ≠ 2 := by sorry\nend " + ns)
	}
	for _, name := range []string{"_t0bridge", "powerStep", "modPower", "finiteObstruction", "emod_eq_of_zmod_eq", "zmodReduce", "modPower_eq", "orderPow7"} {
		reject("lemma " + name + " : ∀ x : ZMod 3, x ^ 2 ≠ 2 := by sorry")
	}
	reject("lemma goal (List : ℤ) : List ^ 2 ≠ -1 := by sorry")
	for _, name := range []string{"List", "Eq", "congrArg", "Option", "Prod"} {
		reject("lemma goal (" + name + " : ZMod 3) : " + name + " ^ 2 ≠ 2 := by sorry")
	}
}
