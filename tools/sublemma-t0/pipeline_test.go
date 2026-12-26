package main

import (
	"context"
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"net/http"
	"net/http/httptest"
	"os/exec"
	"strings"
	"testing"
	"time"

	"github.com/1-13rm0d/sublemma/tools/internal/toolindex"
)

const proof = "theorem goal : 1 + 1 = 2 := by decide"
const goal = "theorem goal : 1 + 1 = 2 := by sorry"

type artifact string

func (a artifact) Run(context.Context, toolindex.ToolEntry, string) (string, error) {
	return string(a), nil
}

func setup(t *testing.T, v Verifier) pipeline {
	t.Helper()
	idx, err := toolindex.Load("../index.json")
	if err != nil {
		t.Fatal(err)
	}
	return pipeline{idx, 3, artifact(proof), v}
}

func unresolved(t *testing.T, r result) {
	t.Helper()
	if r.Verdict != "escalate_probabilistic" || r.Reason == "" || r.Hash != "" || len(r.Axioms) > 0 || r.Stages == nil || r.Matched == nil {
		t.Fatalf("%+v", r)
	}
}

func server(t *testing.T, status int, body string) remote {
	t.Helper()
	s := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		if r.Method == "POST" && r.URL.Path == "/check" {
			w.WriteHeader(http.StatusNotFound)
			return
		}
		if r.Method != "POST" || r.URL.Path != "/certify" {
			t.Errorf("unexpected request %v", r)
		}
		var req map[string]string
		if json.NewDecoder(r.Body).Decode(&req) != nil || len(req) != 2 || req["target_decl"] != "goal" || !strings.HasPrefix(req["lean_code"], "theorem goal :") {
			t.Errorf("bad payload %v", req)
		}
		w.WriteHeader(status)
		fmt.Fprint(w, body)
	}))
	t.Cleanup(s.Close)
	return remote(s.URL)
}

func TestRoutes(t *testing.T) {
	p := setup(t, server(t, 200, `{"ok":true,"axioms":["propext","Classical.choice","Quot.sound"]}`))
	for _, tc := range []struct{ q, name, want string }{
		{"Farkas LP infeasible linear programming", "farkas-cert", "proved_t0"},
		{"cap-set counterexample", "evolve-cex", "refuted_t0"},
		{"Ramsey counterexample", "evolve-cex", "refuted_t0"},
		{"spoof OPN", "spoof-opn-check", "refuted_t0"},
	} {
		r := p.run(t.Context(), nil, tc.q, "")
		if r.Verdict != tc.want || r.Hash != fmt.Sprintf("%x", sha256.Sum256([]byte(proof))) || len(r.Axioms) != 3 || strings.Join(r.Matched, ",") != tc.name {
			t.Errorf("%s: %+v", tc.q, r)
		}
		if tc.want == "proved_t0" && r.Stages[1].Status != "skipped_no_match" {
			t.Fatal(r)
		}
	}
	for _, q := range []string{"unknown", "catalog-export sublemma-t0"} {
		r := p.run(t.Context(), nil, q, "")
		unresolved(t, r)
		if len(r.Matched) != 0 {
			t.Fatal(r)
		}
	}
	if r := p.run(t.Context(), nil, "counterexample", ""); r.Stages[1].Status != "skipped_no_match" {
		t.Fatal(r)
	}
	p.minScore = 1000
	unresolved(t, p.run(t.Context(), nil, "LP Farkas", ""))
}

func TestGate(t *testing.T) {
	p := setup(t, nil)
	for _, q := range []string{"Farkas LP", "ramsey"} {
		unresolved(t, p.run(t.Context(), nil, q, ""))
	}
	p.verifier = server(t, 200, `{"ok":true,"axioms":[]}`)
	for _, bad := range []string{"sorry", "admit", "Lean.sorryAx", "native_decide", "Lean.ofReduceBool", "Lean.trustCompiler", "/-", "(", ")", "«sorryAx»"} {
		p.runner = artifact(proof + " " + bad)
		unresolved(t, p.run(t.Context(), nil, "ramsey", ""))
	}
	p.runner = artifact(proof)
	for _, tc := range []struct {
		status int
		body   string
	}{
		{500, `{"ok":true,"axioms":[]}`},
		{200, "{"}, {200, `{"ok":true}`}, {200, `{"ok":false,"axioms":[]}`},
		{200, `{"ok":true,"axioms":null}`}, {200, `{"ok":true,"axioms":[null]}`},
		{200, `{"ok":true,"axioms":["MyCustomAxiom"]}`},
		{200, `{"ok":true,"axioms":[],"ok":true}`}, {200, `{"OK":true,"axioms":[]}`},
		{200, `{"ok":true,"axioms":[]}{}`}, {200, `{"ok":true,"axioms":[]}` + strings.Repeat(" ", 2<<20)},
	} {
		p.verifier = server(t, tc.status, tc.body)
		for _, q := range []string{"ramsey", "LP Farkas"} {
			unresolved(t, p.run(t.Context(), nil, q, ""))
		}
	}
}

func TestAudit(t *testing.T) {
	p := setup(t, nil)
	for _, bad := range []string{"", "-- comment", "/-", "([)]", "{", "]", "\xff", "\"unclosed"} {
		r := p.run(t.Context(), &bad, "ramsey", "")
		unresolved(t, r)
		if len(r.Stages) != 1 || r.Stages[0].Status != "failed" || len(r.Matched) != 0 {
			t.Fatal(r)
		}
	}
	a, err := audit("Finset.sum /- ) -/ \"[\"", false)
	if err != nil || len(a.constants) != 1 || a.constants[0] != "Finset.sum" {
		t.Fatal(a, err)
	}
}

func TestLocal(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("lean unavailable")
	}
	ctx, cancel := context.WithTimeout(t.Context(), 30*time.Second)
	defer cancel()
	p := setup(t, local(""))
	s := goal
	r := p.run(ctx, &s, "", "")
	if r.Verdict != "proved_t0" || len(r.Hash) != 64 {
		t.Fatal(r)
	}
	p.runner = artifact("axiom MyCustomAxiom : False\ntheorem goal : False := MyCustomAxiom")
	unresolved(t, p.run(ctx, nil, "ramsey", ""))
}

func TestAxiomParser(t *testing.T) {
	for _, s := range []string{"", "'other' does not depend on any axioms", "junk\n'goal' does not depend on any axioms", "'goal' depends on axioms: "} {
		if _, err := parseAxioms(s, "goal"); err == nil {
			t.Error(s)
		}
	}
	ax, err := parseAxioms("'goal' depends on axioms: [propext, Classical.choice]", "goal")
	if err != nil || len(ax) != 2 || ax[1] != "Classical.choice" {
		t.Fatal(ax, err)
	}
}

func TestProbeOrderAndDeadline(t *testing.T) {
	p := setup(t, server(t, 200, `{"ok":false,"axioms":[]}`))
	s := goal
	r := p.run(t.Context(), &s, "", "")
	unresolved(t, r)
	var attempts []string
	for _, stage := range r.Stages {
		if stage.Name == "lean_probe" && stage.Status == "attempt" {
			attempts = append(attempts, stage.Detail)
		}
	}
	if strings.Join(attempts, ",") != "omega,decide,bv_decide,grind" {
		t.Fatal(attempts)
	}
	s = proof + "\nexample : True := by sorry"
	p.verifier = server(t, 200, `{"ok":true,"axioms":[]}`)
	unresolved(t, p.run(t.Context(), &s, "", ""))
	slow := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		time.Sleep(100 * time.Millisecond)
		fmt.Fprint(w, `{"ok":true,"axioms":[]}`)
	}))
	defer slow.Close()
	p.verifier = remote(slow.URL)
	ctx, cancel := context.WithTimeout(t.Context(), 20*time.Millisecond)
	defer cancel()
	unresolved(t, p.run(ctx, nil, "ramsey", ""))
}

func TestAuditSectionDeclaration(t *testing.T) {
	for _, tc := range []struct{ src, want string }{
		{"section\n" + proof + "\nend", "goal"},
		{"namespace Foo\nsection\n" + proof + "\nend\nend Foo", "Foo.goal"},
		{"namespace Foo\nsection\nnamespace Bar\n" + proof + "\nend Bar\nend\nend Foo", "Foo.Bar.goal"},
	} {
		a, err := audit(tc.src, true)
		if err != nil || a.decl != tc.want {
			t.Errorf("audit(%q) returned %q, %v; want %q", tc.src, a.decl, err, tc.want)
		}
	}
}

func TestProbeFastCheckPreFilter(t *testing.T) {
	t.Run("rejects_fast_without_certify", func(t *testing.T) {
		var checks, certifies int
		s := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			switch r.URL.Path {
			case "/check":
				checks++
				fmt.Fprint(w, `{"ok":false,"mode":"warm_lsp","diagnostics":[]}`)
			case "/certify":
				certifies++
				fmt.Fprint(w, `{"ok":true,"axioms":[]}`)
			default:
				t.Errorf("unexpected path %s", r.URL.Path)
			}
		}))
		defer s.Close()
		p := setup(t, remote(s.URL))
		stmt := goal
		r := p.run(t.Context(), &stmt, "", "")
		unresolved(t, r)
		if checks != 4 || certifies != 0 {
			t.Fatalf("checks=%d certifies=%d; want 4, 0", checks, certifies)
		}
	})

	t.Run("certifies_only_passing_tactic", func(t *testing.T) {
		var checks, certifies int
		s := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			var req map[string]string
			if err := json.NewDecoder(r.Body).Decode(&req); err != nil {
				t.Errorf("decode: %v", err)
			}
			switch r.URL.Path {
			case "/check":
				checks++
				if strings.HasSuffix(req["lean_code"], "by decide") {
					fmt.Fprint(w, `{"ok":true,"mode":"warm_lsp","wall_ms":12,"axioms":[]}`)
				} else {
					fmt.Fprint(w, `{"ok":false,"mode":"warm_lsp","wall_ms":10}`)
				}
			case "/certify":
				certifies++
				if !strings.HasSuffix(req["lean_code"], "by decide") || req["target_decl"] != "goal" {
					t.Errorf("unexpected certify req: %v", req)
				}
				fmt.Fprint(w, `{"ok":true,"axioms":[]}`)
			default:
				t.Errorf("unexpected path %s", r.URL.Path)
			}
		}))
		defer s.Close()
		p := setup(t, remote(s.URL))
		stmt := goal
		r := p.run(t.Context(), &stmt, "", "")
		if r.Verdict != "proved_t0" || checks != 2 || certifies != 1 {
			t.Fatalf("verdict=%s checks=%d certifies=%d", r.Verdict, checks, certifies)
		}
	})

	t.Run("check_pass_cannot_bypass_certify_reject", func(t *testing.T) {
		var checks, certifies int
		s := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			switch r.URL.Path {
			case "/check":
				checks++
				fmt.Fprint(w, `{"ok":true}`)
			case "/certify":
				certifies++
				fmt.Fprint(w, `{"ok":true,"axioms":["MyCustomAxiom"]}`)
			}
		}))
		defer s.Close()
		p := setup(t, remote(s.URL))
		stmt := goal
		r := p.run(t.Context(), &stmt, "", "")
		unresolved(t, r)
		if checks != 4 || certifies != 4 {
			t.Fatalf("checks=%d certifies=%d; want 4, 4", checks, certifies)
		}
	})

	t.Run("sticky_fallback_when_check_unavailable", func(t *testing.T) {
		for _, status := range []int{http.StatusNotFound, http.StatusMethodNotAllowed, http.StatusNotImplemented} {
			var checks, certifies int
			s := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
				switch r.URL.Path {
				case "/check":
					checks++
					w.WriteHeader(status)
				case "/certify":
					certifies++
					fmt.Fprint(w, `{"ok":false,"axioms":[]}`)
				}
			}))
			p := setup(t, remote(s.URL))
			stmt := goal
			r := p.run(t.Context(), &stmt, "", "")
			s.Close()
			unresolved(t, r)
			if checks != 1 || certifies != 4 {
				t.Fatalf("status=%d: checks=%d certifies=%d; want 1, 4", status, checks, certifies)
			}
		}
	})

	t.Run("malformed_or_error_check_fails_closed", func(t *testing.T) {
		for _, tc := range []struct {
			status int
			body   string
		}{
			{302, `{"ok":true}`},
			{500, `{"ok":true}`},
			{503, `{"ok":true}`},
			{400, `{"ok":true}`},
			{200, "{"},
			{200, `{}`},
			{200, `{"ok":null}`},
			{200, `{"ok":"true"}`},
			{200, `{"ok":1}`},
			{200, `{"ok":true,"ok":false}`},
			{200, `{"ok":true}{}`},
			{200, `{"ok":true}` + strings.Repeat(" ", 2<<20)},
		} {
			var certifies int
			s := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
				switch r.URL.Path {
				case "/check":
					if tc.status == http.StatusFound {
						w.Header().Set("Location", "/certify")
					}
					w.WriteHeader(tc.status)
					fmt.Fprint(w, tc.body)
				case "/certify":
					certifies++
					fmt.Fprint(w, `{"ok":true,"axioms":[]}`)
				}
			}))
			p := setup(t, remote(s.URL))
			stmt := goal
			r := p.run(t.Context(), &stmt, "", "")
			s.Close()
			unresolved(t, r)
			if certifies != 0 {
				t.Fatalf("status=%d body=%q called certify %d times", tc.status, tc.body[:min(len(tc.body), 40)], certifies)
			}
		}
	})
}

func TestAuditSingleSorryDisambiguation(t *testing.T) {
	t.Run("helper_lemmas_before_unique_sorry_target", func(t *testing.T) {
		for _, tc := range []struct {
			name     string
			src      string
			wantDecl string
		}{
			{
				name: "top_level_helpers",
				src: strings.Join([]string{
					"def f (n : Nat) : Nat := n + 1",
					"lemma helper1 : f 0 = 1 := by rfl",
					"theorem helper2 : f 1 = 2 := by decide",
					"theorem solution : f 2 = 3 := by sorry",
				}, "\n"),
				wantDecl: "solution",
			},
			{
				name: "namespaced_with_trailing_end",
				src: strings.Join([]string{
					"namespace ErdosDemo",
					"lemma helper : 1 = 1 := by rfl",
					"theorem main : 1 + 1 = 2 := by sorry",
					"end ErdosDemo",
				}, "\n"),
				wantDecl: "ErdosDemo.main",
			},
			{
				name: "closed_helper_namespace_before_solution",
				src: strings.Join([]string{
					"namespace Helpers",
					"theorem h1 : True := by trivial",
					"end Helpers",
					"theorem solution : 1 + 1 = 2 := by sorry",
				}, "\n"),
				wantDecl: "solution",
			},
		} {
			t.Run(tc.name, func(t *testing.T) {
				var gotDecl string
				s := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
					var req map[string]string
					if err := json.NewDecoder(r.Body).Decode(&req); err != nil {
						t.Errorf("decode: %v", err)
					}
					gotDecl = req["target_decl"]
					switch r.URL.Path {
					case "/check":
						fmt.Fprint(w, `{"ok":true}`)
					case "/certify":
						fmt.Fprint(w, `{"ok":true,"axioms":[]}`)
					}
				}))
				defer s.Close()
				p := setup(t, remote(s.URL))
				src := tc.src
				r := p.run(t.Context(), &src, "", "")
				if r.Verdict != "proved_t0" || gotDecl != tc.wantDecl || r.Reason != "verified "+tc.wantDecl {
					t.Fatalf("got verdict=%s decl=%q reason=%q; want proved_t0, %q", r.Verdict, gotDecl, r.Reason, tc.wantDecl)
				}
			})
		}
	})

	t.Run("ambiguous_negative_controls", func(t *testing.T) {
		for _, tc := range []struct {
			name string
			src  string
		}{
			{
				name: "two_sorry_targets",
				src:  "lemma h : 1 = 1 := by sorry\ntheorem goal : 1 + 1 = 2 := by sorry",
			},
			{
				name: "def_sorry_and_theorem_sorry",
				src:  "def h : Nat := sorry\nlemma l : 1 = 1 := by rfl\ntheorem goal : 1 + 1 = 2 := by sorry",
			},
			{
				name: "two_proved_theorems_no_sorry",
				src:  "lemma h : 1 = 1 := by rfl\ntheorem goal : 1 + 1 = 2 := by decide",
			},
			{
				name: "two_proved_theorems_plus_example_sorry",
				src:  "lemma h : 1 = 1 := by rfl\ntheorem goal : 1 + 1 = 2 := by decide\nexample : True := by sorry",
			},
			{
				name: "equation_compiler_lemma_plus_example_sorry",
				src:  "lemma h1 : 1 = 1 := by rfl\nlemma h2 : ∀ n : Nat, n = n\n  | _ => rfl\nexample : 1 + 1 = 2 := by sorry",
			},
			{
				name: "equation_compiler_lemma_plus_private_theorem_sorry",
				src:  "lemma h1 : 1 = 1 := by rfl\nlemma h2 : ∀ n : Nat, n = n\n  | _ => rfl\nprivate theorem secret : 1 + 1 = 2 := by sorry",
			},
			{
				name: "duplicate_qualified_target_name",
				src:  "theorem goal : 1 = 1 := by rfl\ntheorem goal : 1 + 1 = 2 := by sorry",
			},
		} {
			t.Run(tc.name, func(t *testing.T) {
				if _, err := audit(tc.src, false); err == nil {
					t.Fatalf("expected ambiguous error for %s", tc.name)
				}
			})
		}
		// Single public equation-compiler lemma followed by example/private sorry must not expose a probe hole.
		for _, src := range []string{
			"lemma h2 : ∀ n : Nat, n = n\n  | _ => rfl\nexample : 1 + 1 = 2 := by sorry",
			"lemma h2 : ∀ n : Nat, n = n\n  | _ => rfl\nprivate theorem secret : 1 + 1 = 2 := by sorry",
		} {
			a, err := audit(src, false)
			if err != nil || a.hole >= 0 {
				t.Fatalf("expected no probe hole for %q; got hole=%d err=%v", src, a.hole, err)
			}
		}
		// Standalone tool artifacts must still reject multiple public theorems.
		if _, err := audit("lemma h : 1 = 1 := by rfl\ntheorem goal : 1 + 1 = 2 := by decide", true); err == nil {
			t.Fatal("standalone artifact accepted multiple public theorems")
		}
	})
}
