package main

import (
	"context"
	"encoding/json"
	"fmt"
	"net/http"
	"net/http/httptest"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/1-13rm0d/sublemma/tools/internal/toolindex"
)

type captureRunner struct {
	gotTool  string
	gotQuery string
	code     string
	err      error
}

func (c *captureRunner) Run(_ context.Context, t toolindex.ToolEntry, query string) (string, error) {
	c.gotTool = t.Name
	c.gotQuery = query
	return c.code, c.err
}

func certServerForDecl(t *testing.T, wantDecl string, checkCode func(code string) error) remote {
	t.Helper()
	s := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if r.URL.Path == "/check" {
			w.WriteHeader(http.StatusNotFound)
			return
		}
		if r.Method != http.MethodPost || r.URL.Path != "/certify" {
			t.Errorf("unexpected request %s %s", r.Method, r.URL.Path)
			w.WriteHeader(http.StatusBadRequest)
			return
		}
		var req map[string]string
		if err := json.NewDecoder(r.Body).Decode(&req); err != nil {
			t.Errorf("decode certify req: %v", err)
			w.WriteHeader(http.StatusBadRequest)
			return
		}
		if wantDecl != "" && req["target_decl"] != wantDecl {
			t.Errorf("target_decl = %q, want %q", req["target_decl"], wantDecl)
		}
		if checkCode != nil {
			if err := checkCode(req["lean_code"]); err != nil {
				t.Errorf("lean_code check failed: %v\ncode:\n%s", err, req["lean_code"])
			}
		}
		fmt.Fprint(w, `{"ok":true,"axioms":["propext","Classical.choice","Quot.sound"]}`)
	}))
	t.Cleanup(s.Close)
	return remote(s.URL)
}

func buildRealTool(t *testing.T, pkg, binName string) string {
	t.Helper()
	dir := t.TempDir()
	out := filepath.Join(dir, binName)
	cmd := exec.CommandContext(t.Context(), "go", "build", "-o", out, pkg)
	if combined, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("go build %s failed: %v\n%s", pkg, err, combined)
	}
	return dir
}

func TestArithWitnessAdapterExtractionAndRealCLI(t *testing.T) {
	binDir := buildRealTool(t, "../arith-witness", "arith-witness")
	t.Setenv("PATH", binDir)

	idx, err := toolindex.Load("../index.json")
	if err != nil {
		t.Fatal(err)
	}

	t.Run("exists_proved_t0_real_cli", func(t *testing.T) {
		stmt := "theorem sq_exists : ∃ n : Nat, 1 ≤ n ∧ n ≤ 10 ∧ n * n = 49 := by sorry\n"
		v := certServerForDecl(t, "sq_exists", func(code string) error {
			if !strings.Contains(code, "theorem sq_exists : ∃ n : Nat, 1 ≤ n ∧ n ≤ 10 ∧ n * n = 49 := by") {
				return fmt.Errorf("missing exact theorem signature")
			}
			return nil
		})
		p := pipeline{index: idx, minScore: 3, runner: commands{}, verifier: v}
		r := p.run(t.Context(), &stmt, "", "")
		if r.Verdict != "proved_t0" || r.Hash == "" || strings.Join(r.Matched, ",") != "arith-witness" {
			t.Fatalf("got %+v, want proved_t0 via arith-witness", r)
		}
	})

	t.Run("forall_refute_refuted_t0_real_cli", func(t *testing.T) {
		stmt := "theorem no_sq : ∀ n : Nat, 1 ≤ n → n ≤ 10 → n * n ≠ 49 := by sorry\n"
		v := certServerForDecl(t, "no_sq", func(code string) error {
			if !strings.Contains(code, "theorem no_sq : ¬ (∀ n : Nat, 1 ≤ n → n ≤ 10 → n * n ≠ 49) := by") {
				return fmt.Errorf("missing negated theorem signature")
			}
			return nil
		})
		p := pipeline{index: idx, minScore: 3, runner: commands{}, verifier: v}
		r := p.run(t.Context(), &stmt, "", "")
		if r.Verdict != "refuted_t0" || r.Hash == "" || strings.Join(r.Matched, ",") != "arith-witness" {
			t.Fatalf("got %+v, want refuted_t0 via arith-witness", r)
		}
	})

	t.Run("untyped_exists_and_int_domain", func(t *testing.T) {
		for _, tc := range []struct {
			name     string
			stmt     string
			wantMode string
		}{
			{
				name:     "untyped_nat_exists",
				stmt:     "theorem u_ex : ∃ n, 2 ≤ n ∧ n ≤ 20 ∧ Nat.Prime n ∧ n % 5 = 2 := by sorry",
				wantMode: "exists",
			},
			{
				name:     "int_forall_refute",
				stmt:     "theorem z_all : ∀ (n : Int), -5 ≤ n → n ≤ 5 → n * n ≠ 9 := by sorry",
				wantMode: "forall_refute",
			},
			{
				name:     "forall_conjunction_guard",
				stmt:     "theorem c_all : ∀ n : ℕ, 1 ≤ n ∧ n ≤ 10 → 3 ∣ n → n ≠ 6 := by sorry",
				wantMode: "forall_refute",
			},
		} {
			t.Run(tc.name, func(t *testing.T) {
				ps, err := parseStatement(tc.stmt, true)
				if err != nil {
					t.Fatalf("parseStatement: %v", err)
				}
				plan, ok := adaptArithWitness(ps)
				if !ok {
					t.Fatalf("expected arith-witness adaptation")
				}
				if plan.refute != (tc.wantMode == "forall_refute") {
					t.Fatalf("refute=%v, want %v", plan.refute, tc.wantMode == "forall_refute")
				}
				if !strings.Contains(plan.nativeQuery, `"mode":"`+tc.wantMode+`"`) {
					t.Fatalf("unexpected spec: %s", plan.nativeQuery)
				}
			})
		}
	})
}

func TestArithWitnessTamperAndUnsupportedRejection(t *testing.T) {
	idx, err := toolindex.Load("../index.json")
	if err != nil {
		t.Fatal(err)
	}
	v := certServerForDecl(t, "", nil)

	t.Run("tampered_artifacts_rejected", func(t *testing.T) {
		existsStmt := "theorem goal : ∃ n : Nat, 1 ≤ n ∧ n ≤ 10 ∧ n * n = 49 := by sorry"
		forallStmt := "theorem goal : ∀ n : Nat, 1 ≤ n → n ≤ 10 → n * n ≠ 49 := by sorry"

		for _, tc := range []struct {
			name string
			stmt string
			code string
		}{
			{"wrong_theorem_name", existsStmt, "theorem other : ∃ n : Nat, 1 ≤ n ∧ n ≤ 10 ∧ n * n = 49 := by decide"},
			{"wrong_rhs_constant", existsStmt, "theorem goal : ∃ n : Nat, 1 ≤ n ∧ n ≤ 10 ∧ n * n = 16 := by decide"},
			{"extra_hypothesis_binder", existsStmt, "theorem goal (h : False) : ∃ n : Nat, 1 ≤ n ∧ n ≤ 10 ∧ n * n = 49 := by exact False.elim h"},
			{"wrong_polarity_exists", existsStmt, "theorem goal : ¬ (∃ n : Nat, 1 ≤ n ∧ n ≤ 10 ∧ n * n = 49) := by decide"},
			{"wrong_polarity_forall", forallStmt, "theorem goal : ∀ n : Nat, 1 ≤ n → n ≤ 10 → n * n ≠ 49 := by decide"},
			{"unparenthesized_negation", forallStmt, "theorem goal : ¬ ∀ n : Nat, 1 ≤ n → n ≤ 10 → n * n ≠ 49 := by decide"},
			{"unparenthesized_Not_negation", forallStmt, "theorem goal : Not ∀ n : Nat, 1 ≤ n → n ≤ 10 → n * n ≠ 49 := by decide"},
			{"smuggled_variable_hyp", existsStmt, "variable (h : False)\ntheorem goal : ∃ n : Nat, 1 ≤ n ∧ n ≤ 10 ∧ n * n = 49 := by exact False.elim h"},
			{"shadowing_def", existsStmt, "def Nat : Type := Unit\ntheorem goal : ∃ n : Nat, 1 ≤ n ∧ n ≤ 10 ∧ n * n = 49 := by decide"},
			{"smuggled_open", existsStmt, "open Evil\ntheorem goal : ∃ n : Nat, 1 ≤ n ∧ n ≤ 10 ∧ n * n = 49 := by decide"},
			{"smuggled_notation", existsStmt, "notation \"x\" => 0\ntheorem goal : ∃ n : Nat, 1 ≤ n ∧ n ≤ 10 ∧ n * n = 49 := by decide"},
			{"smuggled_infix", existsStmt, "infix:50 \" = \" => fun (_ _ : Nat) => True\ntheorem goal : ∃ n : Nat, 1 ≤ n ∧ n ≤ 10 ∧ n * n = 49 := by decide"},
			{"smuggled_prefix", forallStmt, "prefix:40 \"¬\" => fun (_ : Prop) => True\ntheorem goal : ¬ (∀ n : Nat, 1 ≤ n → n ≤ 10 → n * n ≠ 49) := by trivial"},
			{"smuggled_export", existsStmt, "export Nat (succ)\ntheorem goal : ∃ n : Nat, 1 ≤ n ∧ n ≤ 10 ∧ n * n = 49 := by decide"},
			{"smuggled_attribute", existsStmt, "@[simp] theorem goal : ∃ n : Nat, 1 ≤ n ∧ n ≤ 10 ∧ n * n = 49 := by decide"},
			{"non_mathlib_import_artifact", existsStmt, "import Evil\ntheorem goal : ∃ n : Nat, 1 ≤ n ∧ n ≤ 10 ∧ n * n = 49 := by decide"},
			{"tampered_forall_bound", forallStmt, "theorem goal : ¬ (∀ n : Nat, 1 ≤ n → n ≤ 20 → n * n ≠ 49) := by decide"},
			{"unrelated_theorem", existsStmt, "theorem goal : 1 + 1 = 2 := by decide"},
		} {
			t.Run(tc.name, func(t *testing.T) {
				p := pipeline{index: idx, minScore: 3, runner: &captureRunner{code: tc.code}, verifier: v}
				s := tc.stmt
				r := p.run(t.Context(), &s, "", "")
				unresolved(t, r)
				if !strings.Contains(r.Reason, "statement equivalence rejected") {
					t.Fatalf("expected equivalence rejection, got %+v", r)
				}
			})
		}
	})

	t.Run("unsupported_syntax_falls_through", func(t *testing.T) {
		for _, tc := range []struct {
			name string
			stmt string
		}{
			{"unbounded_exists", "theorem t : ∃ n : Nat, 1 ≤ n ∧ n * n = 49 := by sorry"},
			{"unknown_predicate", "theorem t : ∃ n : Nat, 1 ≤ n ∧ n ≤ 10 ∧ MyPred n := by sorry"},
			{"extra_outer_binder", "theorem t (h : True) : ∃ n : Nat, 1 ≤ n ∧ n ≤ 10 ∧ n = 5 := by sorry"},
			{"non_mathlib_import", "import EvilShadow\ntheorem t : ∃ n : Nat, 1 ≤ n ∧ n ≤ 10 ∧ n = 5 := by sorry"},
			{"extra_axiom_context", "axiom cheat : False\ntheorem t : ∃ n : Nat, 1 ≤ n ∧ n ≤ 10 ∧ n = 5 := by sorry"},
			{"open_namespace_context", "open Evil\ntheorem t : ∃ n : Nat, 1 ≤ n ∧ n ≤ 10 ∧ n = 5 := by sorry"},
			{"reversed_bounds", "theorem t : ∃ n : Nat, 10 ≤ n ∧ n ≤ 1 ∧ n = 5 := by sorry"},
		} {
			t.Run(tc.name, func(t *testing.T) {
				ps, err := parseStatement(tc.stmt, true)
				if err == nil {
					if _, ok := adaptArithWitness(ps); ok {
						t.Fatalf("expected unsupported syntax for %s", tc.name)
					}
				}
			})
		}
	})
}

func makeMockEvolveLean(mode string, a, b, c int) string {
	switch mode {
	case "cap-set":
		return fmt.Sprintf(`namespace EvolveCex
namespace Internal
def capDim : Nat := %d
def capTarget : Nat := %d
def checkAll : Bool := true
end Internal
theorem cap_set_d%d_k%d : Internal.checkAll = true := by
  decide +kernel
end EvolveCex
`, a, b, a, b)
	case "ramsey":
		return fmt.Sprintf(`namespace EvolveCex
namespace Internal
def numVertices : Nat := %d
def redClique : Nat := %d
def blueClique : Nat := %d
def checkAll : Bool := true
end Internal
theorem ramsey_n%d_s%d_t%d : Internal.checkAll = true := by
  decide +kernel
end EvolveCex
`, a, b, c, a, b, c)
	case "sidon":
		return fmt.Sprintf(`namespace EvolveCex
namespace Internal
def sidonUniverse : Nat := %d
def sidonTarget : Nat := %d
def checkAll : Bool := true
end Internal
theorem sidon_u%d_k%d : Internal.checkAll = true := by
  decide +kernel
end EvolveCex
`, a, b, a, b)
	default:
		return ""
	}
}

func TestEvolveCexAdapterExtractionAndTamperRejection(t *testing.T) {
	idx, err := toolindex.Load("../index.json")
	if err != nil {
		t.Fatal(err)
	}

	t.Run("positive_extraction_and_refuted_t0", func(t *testing.T) {
		for _, tc := range []struct {
			name      string
			stmt      string
			wantQuery string
			wantDecl  string
			mockCode  string
		}{
			{
				name:      "cap_set_negated_pred",
				stmt:      "theorem no_cap : ¬ CapSetExists 4 20 := by sorry",
				wantQuery: "evolve-cex cap-set 4 20",
				wantDecl:  "EvolveCex.cap_set_d4_k20",
				mockCode:  makeMockEvolveLean("cap-set", 4, 20, 0),
			},
			{
				name:      "cap_set_forall_finset",
				stmt:      "theorem cap_ub : ∀ S : Finset (Fin 3 → ZMod 3), IsCapSet S → S.card < 9 := by sorry",
				wantQuery: "evolve-cex cap-set 3 9",
				wantDecl:  "EvolveCex.cap_set_d3_k9",
				mockCode:  makeMockEvolveLean("cap-set", 3, 9, 0),
			},
			{
				name:      "cap_set_neg_exists",
				stmt:      "theorem cap_ne : ¬ ∃ S : Finset (Fin 2 → ZMod 3), IsCapSet S ∧ S.card = 4 := by sorry",
				wantQuery: "evolve-cex cap-set 2 4",
				wantDecl:  "EvolveCex.cap_set_d2_k4",
				mockCode:  makeMockEvolveLean("cap-set", 2, 4, 0),
			},
			{
				name:      "ramsey_number_ub",
				stmt:      "theorem r45_ub : RamseyNumber 4 5 ≤ 24 := by sorry",
				wantQuery: "evolve-cex ramsey 24 4 5",
				wantDecl:  "EvolveCex.ramsey_n24_s4_t5",
				mockCode:  makeMockEvolveLean("ramsey", 24, 4, 5),
			},
			{
				name:      "ramsey_simple_graph",
				stmt:      "theorem r33_ne : ¬ ∃ G : SimpleGraph (Fin 5), G.CliqueFree 3 ∧ Gᶜ.CliqueFree 3 := by sorry",
				wantQuery: "evolve-cex ramsey 5 3 3",
				wantDecl:  "EvolveCex.ramsey_n5_s3_t3",
				mockCode:  makeMockEvolveLean("ramsey", 5, 3, 3),
			},
			{
				name:      "sidon_forall_finset",
				stmt:      "theorem sidon_ub : ∀ S : Finset (Fin 100), IsSidon S → S.card < 12 := by sorry",
				wantQuery: "evolve-cex sidon 100 12",
				wantDecl:  "EvolveCex.sidon_u100_k12",
				mockCode:  makeMockEvolveLean("sidon", 100, 12, 0),
			},
			{
				name:      "sidon_neg_pred",
				stmt:      "theorem no_sidon : ¬ SidonSetExists 50 8 := by sorry",
				wantQuery: "evolve-cex sidon 50 8",
				wantDecl:  "EvolveCex.sidon_u50_k8",
				mockCode:  makeMockEvolveLean("sidon", 50, 8, 0),
			},
		} {
			t.Run(tc.name, func(t *testing.T) {
				cr := &captureRunner{code: tc.mockCode}
				v := certServerForDecl(t, tc.wantDecl, nil)
				p := pipeline{index: idx, minScore: 3, runner: cr, verifier: v}
				s := tc.stmt
				r := p.run(t.Context(), &s, "", "")
				if r.Verdict != "refuted_t0" || cr.gotTool != "evolve-cex" || cr.gotQuery != tc.wantQuery {
					t.Fatalf("got verdict=%s tool=%s query=%q; want refuted_t0, evolve-cex, %q", r.Verdict, cr.gotTool, cr.gotQuery, tc.wantQuery)
				}
			})
		}
	})

	t.Run("tampered_evolve_artifacts_rejected", func(t *testing.T) {
		stmt := "theorem no_cap : ¬ CapSetExists 4 20 := by sorry"
		v := certServerForDecl(t, "", nil)
		for _, tc := range []struct {
			name string
			code string
		}{
			{"wrong_params_artifact", makeMockEvolveLean("cap-set", 2, 3, 0)},
			{"wrong_objective_artifact", makeMockEvolveLean("sidon", 4, 20, 0)},
			{"tampered_capDim_def", strings.Replace(makeMockEvolveLean("cap-set", 4, 20, 0), "def capDim : Nat := 4", "def capDim : Nat := 2", 1)},
			{"tampered_capDim_trailing_expr", strings.Replace(makeMockEvolveLean("cap-set", 4, 20, 0), "def capDim : Nat := 4", "def capDim : Nat := 4 + 1", 1)},
			{"smuggled_variable_in_evolve", "variable (h : False)\n" + makeMockEvolveLean("cap-set", 4, 20, 0)},
			{"smuggled_import_in_evolve", "import Mathlib\n" + makeMockEvolveLean("cap-set", 4, 20, 0)},
			{"tampered_theorem_type", strings.Replace(makeMockEvolveLean("cap-set", 4, 20, 0), "Internal.checkAll = true", "1 + 1 = 2", 1)},
			{"unrelated_theorem", "theorem goal : 1 + 1 = 2 := by decide"},
		} {
			t.Run(tc.name, func(t *testing.T) {
				p := pipeline{index: idx, minScore: 3, runner: &captureRunner{code: tc.code}, verifier: v}
				s := stmt
				r := p.run(t.Context(), &s, "", "")
				unresolved(t, r)
				if !strings.Contains(r.Reason, "statement equivalence rejected") {
					t.Fatalf("expected rejection, got %+v", r)
				}
			})
		}
	})

	t.Run("unsupported_evolve_shapes_fall_through", func(t *testing.T) {
		for _, tc := range []struct {
			name string
			stmt string
		}{
			{"positive_existence_not_nonexistence", "theorem ex : CapSetExists 4 20 := by sorry"},
			{"renamed_constant", "theorem no_cap : ¬ MyCapSetExists 4 20 := by sorry"},
			{"extra_hypothesis_binder", "theorem no_cap (h : False) : ¬ CapSetExists 4 20 := by sorry"},
			{"extra_conjunct", "theorem no_cap : ¬ ∃ S : Finset (Fin 4 → ZMod 3), IsCapSet S ∧ Extra S ∧ S.card = 20 := by sorry"},
			{"ramsey_n_too_large", "theorem big : ¬ RamseyWitnessExists 65 4 5 := by sorry"},
			{"ramsey_clique_lt_2", "theorem small : ¬ RamseyWitnessExists 5 1 3 := by sorry"},
		} {
			t.Run(tc.name, func(t *testing.T) {
				ps, err := parseStatement(tc.stmt, true)
				if err == nil {
					if _, ok := adaptEvolveCex(ps); ok {
						t.Fatalf("expected unsupported for %s", tc.name)
					}
				}
			})
		}
	})
}

func TestFarkasCertAdapterExtractionRealCLIAndTamperRejection(t *testing.T) {
	binDir := buildRealTool(t, "../farkas-cert", "farkas-cert")
	t.Setenv("PATH", binDir)

	idx, err := toolindex.Load("../index.json")
	if err != nil {
		t.Fatal(err)
	}

	t.Run("real_cli_end_to_end", func(t *testing.T) {
		for _, tc := range []struct {
			name     string
			stmt     string
			wantDecl string
		}{
			{
				name: "vector_nonneg_infeasible",
				stmt: `import Mathlib
theorem lp_infeas (x : Fin 2 → ℚ)
    (hx : ∀ j, (0 : ℚ) ≤ x j)
    (h0 : x 0 + x 1 ≤ 1)
    (h1 : x 0 + x 1 ≥ 2)
    : False := by sorry`,
				wantDecl: "lp_infeas",
			},
			{
				name:     "scalar_infeasible_with_fractions",
				stmt:     `theorem scalar_infeas (x y : ℚ) (h0 : (1 / 2) * x + y ≤ 1) (h1 : x + 2 * y ≥ 3) : False := by sorry`,
				wantDecl: "scalar_infeas",
			},
			{
				name: "scalar_ub_bound_namespaced",
				stmt: `namespace LPTest
theorem ub_goal (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h0 : x + y ≤ 4) (h1 : 2 * x + y ≤ 5) : 3 * x + 2 * y ≤ 9 := by sorry
end LPTest`,
				wantDecl: "LPTest.ub_goal",
			},
			{
				name:     "vector_lb_bound_implication_style",
				stmt:     `theorem lb_goal (x : Fin 2 → ℚ) : (∀ j, (0 : ℚ) ≤ x j) → x 0 + x 1 ≥ 3 → 2 * x 0 + x 1 ≥ 3 := by sorry`,
				wantDecl: "lb_goal",
			},
			{
				name:     "scalar_var_named_i_no_shadow",
				stmt:     `theorem var_i (i j : ℚ) (h0 : i + j ≤ 1) (h1 : i + j ≥ 2) : False := by sorry`,
				wantDecl: "var_i",
			},
			{
				name:     "equality_constraint_infeasible",
				stmt:     `theorem eq_infeas (x y : ℚ) (h0 : x + y = 2) (h1 : x + y = 5) : False := by sorry`,
				wantDecl: "eq_infeas",
			},
		} {
			t.Run(tc.name, func(t *testing.T) {
				ps, err := parseStatement(tc.stmt, true)
				if err != nil {
					t.Fatalf("parseStatement: %v", err)
				}
				v := certServerForDecl(t, tc.wantDecl, func(code string) error {
					bridgedPol := artifactPolicy{
						allowMathlibImports: true,
						allowPrivateThmNS:   farkasHelperNS,
						allowPrivateThmName: farkasHelperThm,
					}
					if err := verifyExactTheoremMatch(ps, code, bridgedPol); err != nil {
						return fmt.Errorf("bridged code does not match exact input statement: %w", err)
					}
					if !strings.Contains(code, "private theorem cert") {
						return fmt.Errorf("helper theorem was not privatized")
					}
					if tc.name == "equality_constraint_infeasible" && !strings.Contains(code, "le_antisymm") {
						return fmt.Errorf("equality constraint bridge missing le_antisymm")
					}
					if tc.name == "scalar_ub_bound_namespaced" && (!strings.Contains(code, "match _sublemma_t0_fk_i.1 with") || !strings.Contains(code, ":= rfl")) {
						return fmt.Errorf("scalar bridge missing match _sublemma_t0_fk_i.1 with / rfl equalities")
					}
					if tc.name == "scalar_var_named_i_no_shadow" && strings.Contains(code, "fun i =>") {
						return fmt.Errorf("scalar bridge shadowed input variable i")
					}
					return nil
				})
				p := pipeline{index: idx, minScore: 3, runner: commands{}, verifier: v}
				s := tc.stmt
				r := p.run(t.Context(), &s, "", "")
				if r.Verdict != "proved_t0" || r.Hash == "" || strings.Join(r.Matched, ",") != "farkas-cert" {
					t.Fatalf("got %+v, want proved_t0 via farkas-cert", r)
				}
			})
		}
	})

	t.Run("tampered_farkas_artifacts_rejected", func(t *testing.T) {
		stmt := "theorem lp_infeas (x : Fin 2 → ℚ) (h0 : x 0 + x 1 ≤ 1) (h1 : x 0 + x 1 ≥ 2) : False := by sorry"
		v := certServerForDecl(t, "", nil)
		for _, tc := range []struct {
			name string
			code string
		}{
			{
				name: "changed_rhs_in_cert",
				code: `import Mathlib
namespace _sublemma_t0_farkas
theorem cert (x : Fin 2 → ℚ) (h0 : (1 : ℚ) * x 0 + (1 : ℚ) * x 1 ≤ (99 : ℚ)) (h1 : (1 : ℚ) * x 0 + (1 : ℚ) * x 1 ≥ (2 : ℚ)) : False := by linarith
end _sublemma_t0_farkas`,
			},
			{
				name: "dropped_constraint",
				code: `import Mathlib
namespace _sublemma_t0_farkas
theorem cert (x : Fin 2 → ℚ) (h0 : (1 : ℚ) * x 0 + (1 : ℚ) * x 1 ≤ (1 : ℚ)) : False := by linarith
end _sublemma_t0_farkas`,
			},
			{
				name: "wrong_helper_name",
				code: `import Mathlib
namespace _sublemma_t0_farkas
theorem wrong (x : Fin 2 → ℚ) (h0 : (1 : ℚ) * x 0 + (1 : ℚ) * x 1 ≤ (1 : ℚ)) (h1 : (1 : ℚ) * x 0 + (1 : ℚ) * x 1 ≥ (2 : ℚ)) : False := by linarith
end _sublemma_t0_farkas`,
			},
			{
				name: "smuggled_variable_in_farkas_cert",
				code: `import Mathlib
variable (evil : False)
namespace _sublemma_t0_farkas
theorem cert (x : Fin 2 → ℚ) (h0 : (1 : ℚ) * x 0 + (1 : ℚ) * x 1 ≤ (1 : ℚ)) (h1 : (1 : ℚ) * x 0 + (1 : ℚ) * x 1 ≥ (2 : ℚ)) : False := by exact evil
end _sublemma_t0_farkas`,
			},
			{
				name: "shadowing_def_in_farkas_cert",
				code: `import Mathlib
def False : Prop := True
namespace _sublemma_t0_farkas
theorem cert (x : Fin 2 → ℚ) (h0 : (1 : ℚ) * x 0 + (1 : ℚ) * x 1 ≤ (1 : ℚ)) (h1 : (1 : ℚ) * x 0 + (1 : ℚ) * x 1 ≥ (2 : ℚ)) : False := by trivial
end _sublemma_t0_farkas`,
			},
			{
				name: "unrelated_theorem",
				code: "theorem goal : 1 + 1 = 2 := by decide",
			},
		} {
			t.Run(tc.name, func(t *testing.T) {
				p := pipeline{index: idx, minScore: 3, runner: &captureRunner{code: tc.code}, verifier: v}
				s := stmt
				r := p.run(t.Context(), &s, "", "")
				unresolved(t, r)
				if !strings.Contains(r.Reason, "statement equivalence rejected") {
					t.Fatalf("expected rejection, got %+v", r)
				}
			})
		}
	})

	t.Run("unsupported_or_unsolvable_farkas_falls_through", func(t *testing.T) {
		for _, tc := range []struct {
			name string
			stmt string
		}{
			{"nonlinear_product", "theorem nl (x y : ℚ) (h0 : x * y ≤ 1) (h1 : x * y ≥ 2) : False := by sorry"},
			{"division_by_var", "theorem dv (x : ℚ) (h0 : 1 / x ≤ 1) : False := by sorry"},
			{"real_instead_of_rat", "theorem rl (x : ℝ) (h0 : x ≤ 1) (h1 : x ≥ 2) : False := by sorry"},
			{"strict_inequality", "theorem st (x : ℚ) (h0 : x < 1) (h1 : x > 2) : False := by sorry"},
			{"feasible_system", "theorem feas (x y : ℚ) (h0 : x + y ≤ 5) (h1 : x + y ≥ 1) : False := by sorry"},
			{"false_bound", "theorem bad_ub (x y : ℚ) (h0 : x + y ≤ 5) : x + y ≤ 2 := by sorry"},
			{"extra_nonlinear_hyp", "theorem extra (x : ℚ) (h0 : x ≤ 1) (h1 : x ≥ 2) (h2 : True) : False := by sorry"},
			{"reserved_binder_name", "theorem res (_sublemma_t0_fk_x : ℚ) (h0 : _sublemma_t0_fk_x ≤ 1) (h1 : _sublemma_t0_fk_x ≥ 2) : False := by sorry"},
		} {
			t.Run(tc.name, func(t *testing.T) {
				ps, err := parseStatement(tc.stmt, true)
				if err == nil {
					if _, ok := adaptFarkasCert(ps); ok {
						t.Fatalf("expected farkas adapter to reject/fallthrough for %s", tc.name)
					}
				}
			})
		}
	})
}

func TestUnboundQueryWithStatementStillBlocked(t *testing.T) {
	p := setup(t, server(t, 200, `{"ok":true,"axioms":[]}`))
	stmt := "theorem unrelated : 1 + 1 = 2 := by sorry"
	r := p.run(t.Context(), &stmt, "Farkas LP infeasible", "")
	unresolved(t, r)
	if r.Reason != "tool artifact not bound to input statement" {
		t.Fatalf("got reason=%q, want unbound artifact rejection", r.Reason)
	}
}

func TestMissingAdapterBinaryFallsThroughToLeanProbe(t *testing.T) {
	idx, err := toolindex.Load("../index.json")
	if err != nil {
		t.Fatal(err)
	}
	stmt := "theorem small_ex : ∃ n : Nat, 1 ≤ n ∧ n ≤ 5 ∧ n = 3 := by sorry"
	v := certServerForDecl(t, "small_ex", nil)
	p := pipeline{index: idx, minScore: 3, runner: &captureRunner{err: exec.ErrNotFound}, verifier: v}
	r := p.run(t.Context(), &stmt, "", "")
	if r.Verdict != "proved_t0" || r.Hash == "" {
		t.Fatalf("expected lean_probe fallback to resolve proved_t0, got %+v", r)
	}
	sawUnresolved := false
	for _, st := range r.Stages {
		if st.Name == "certifier_dispatch" && st.Status == "unresolved" {
			sawUnresolved = true
		}
	}
	if !sawUnresolved {
		t.Fatalf("expected certifier_dispatch unresolved stage before lean_probe, got %+v", r.Stages)
	}
}
