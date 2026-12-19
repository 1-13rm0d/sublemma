package main

import (
	"fmt"
	"math/big"
	"slices"
	"sort"
	"strings"
	"unicode"
)

// A target type is a Lean term supplied by the caller. Keep it on one
// declaration line and exclude tactic blocks, commands and comment delimiters.
func validLeanType(s string) bool {
	if strings.TrimSpace(s) == "" || strings.IndexFunc(s, func(r rune) bool {
		return unicode.IsControl(r) || unicode.Is(unicode.Cf, r) || r == '\u2028' || r == '\u2029'
	}) >= 0 {
		return false
	}
	for _, token := range []string{"/-", "-/", "--", "#", "`", ";", "\"", "\\", "«", "»"} {
		if strings.Contains(s, token) {
			return false
		}
	}
	for _, word := range strings.FieldsFunc(s, func(r rune) bool {
		return !unicode.IsLetter(r) && !unicode.IsDigit(r) && r != '_' && r != '\''
	}) {
		switch word {
		case "by", "sorry", "admit", "native_decide", "axiom", "run_tac", "unsafe":
			return false
		}
	}
	return true
}

func renderExpr(x *expr, vars []string, tables string) string {
	a := make([]string, len(x.args))
	for i, arg := range x.args {
		a[i] = renderExpr(arg, vars, tables)
	}
	binary := func(op string) string { return "(" + a[0] + " " + op + " " + a[1] + ")" }
	switch x.op {
	case "var":
		return vars[x.index]
	case "literal":
		return leanInt(x.val.String())
	case "true":
		return "True"
	case "false":
		return "False"
	case "lookup":
		return fmt.Sprintf("(%s%s.getD (Int.toNat %s) 0)", tables, x.table, a[0])
	case "+", "*", "=", "<", "<=", ">", ">=":
		return binary(x.op)
	case "-", "int_sub":
		return binary("-")
	case "nat_sub":
		return "(max 0 " + binary("-") + ")"
	case "div", "div_euclid":
		return binary("/")
	case "mod":
		return binary("%")
	case "div_trunc":
		return fmt.Sprintf("(Int.tdiv %s %s)", a[0], a[1])
	case "mod_trunc":
		return fmt.Sprintf("(Int.tmod %s %s)", a[0], a[1])
	case "pow", "powmod":
		power := fmt.Sprintf("(%s ^ Int.toNat %s)", a[0], a[1])
		if x.op == "powmod" {
			return "(" + power + " % " + a[2] + ")"
		}
		return power
	case "gcd", "lcm":
		return fmt.Sprintf("(Int.ofNat (Int.%s %s %s))", x.op, a[0], a[1])
	case "factorial":
		return "(Int.ofNat (Nat.factorial (Int.toNat " + a[0] + ")))"
	case "isqrt":
		return "(Int.ofNat (Nat.sqrt (Int.toNat " + a[0] + ")))"
	case "is_square":
		root := "(Int.ofNat (Nat.sqrt (Int.toNat " + a[0] + ")))"
		return fmt.Sprintf("(%s * %s = %s)", root, root, a[0])
	case "!=":
		return binary("≠")
	case "dvd":
		return binary("∣")
	case "prime":
		return "(Nat.Prime (Int.toNat " + a[0] + "))"
	case "composite":
		return fmt.Sprintf("(2 ≤ %s ∧ ¬ Nat.Prime (Int.toNat %s))", a[0], a[0])
	case "and":
		return conjunction(a)
	case "or":
		return "(" + strings.Join(a, " ∨ ") + ")"
	case "not":
		return "(¬ " + a[0] + ")"
	case "implies":
		return binary("→")
	}
	panic("unhandled typed expression: " + x.op)
}

func conjunction(terms []string) string {
	if len(terms) == 0 {
		return "True"
	}
	return "(" + strings.Join(terms, " ∧ ") + ")"
}

func leanInt(s string) string { return "(" + s + " : Int)" }

func leanType(v variable) string {
	if v.Domain == "nat" {
		return "Nat"
	}
	return "Int"
}

func renderLean(s *spec, r *result, wrapper string) string {
	name := "arith_witness"
	if s.Target != nil {
		name = s.Target.Name
	}
	if wrapper == "oma" {
		name = "OMA.solution"
		if s.Mode == "forall_refute" {
			name = "OMA.disproof"
		}
	}
	var out strings.Builder
	fmt.Fprintf(&out, "-- arith-witness spec %s\n-- SHA-256 %s\n-- mode %s\n-- wrapper %s\n", s.ID, r.SpecSHA256, s.Mode, wrapper)
	var tuple, binders, vars, witnesses []string
	for i, v := range s.Vars {
		value := r.values[i].String()
		tuple = append(tuple, v.Name+"="+value)
		local := fmt.Sprintf("aw_x%d", i+1)
		typ := leanType(v)
		binders = append(binders, "("+local+" : "+typ+")")
		witnesses = append(witnesses, "("+value+" : "+typ+")")
		if typ == "Nat" {
			local = "(Int.ofNat " + local + ")"
		}
		vars = append(vars, local)
	}
	fmt.Fprintf(&out, "-- witness (%s)\n", strings.Join(tuple, ", "))
	imports := []string{
		"Mathlib.Data.Nat.Factorial.Basic",
		"Mathlib.Data.Nat.Sqrt",
		"Mathlib.Tactic.NormNum.Prime",
		"Mathlib.Tactic.Use",
	}
	if s.Mode == "forall_refute" && s.Target != nil {
		imports = append(imports, "Mathlib.Tactic.Push")
	}
	for _, imp := range s.Imports {
		if !slices.Contains(imports, imp) {
			imports = append(imports, imp)
		}
	}
	for _, imp := range imports {
		fmt.Fprintf(&out, "import %s\n", imp)
	}
	tablePrefix := "aw_" + r.SpecSHA256[:16] + "_table_"
	var tableNames []string
	for key := range s.tables {
		tableNames = append(tableNames, key)
	}
	sort.Strings(tableNames)
	for _, key := range tableNames {
		fmt.Fprintf(&out, "\nprivate def %s%s : List Int := [", tablePrefix, key)
		for i, n := range s.tables[key] {
			if i > 0 {
				out.WriteString(", ")
			}
			out.WriteString(n.String())
		}
		out.WriteString("]\n")
	}
	// Search ranges and symmetry are enumeration restrictions. The theorem
	// uses the DSL guards and the declared prime/residue hypotheses.
	var guards []string
	for i, v := range s.Vars {
		if v.Prime {
			guards = append(guards, "(Nat.Prime (Int.toNat "+vars[i]+"))")
		}
		if v.mod != nil {
			guards = append(guards, fmt.Sprintf("(%s %% %s = %s)", vars[i], leanInt(v.mod.String()), leanInt(v.residue.String())))
		}
	}
	for _, g := range s.guards {
		guards = append(guards, renderExpr(g, vars, tablePrefix))
	}
	predicate := renderExpr(s.predicate, vars, tablePrefix)
	condition := conjunction(guards)
	binderList := strings.Join(binders, " ")
	typeText := "∃ " + binderList + ", " + condition + " ∧ " + predicate
	if s.Mode == "forall_refute" {
		typeText = "∀ " + binderList + ", " + condition + " → " + predicate
	}
	if s.Target != nil && s.Target.Type != "" {
		typeText = s.Target.Type
	}
	if s.Mode == "forall_refute" {
		typeText = "¬ (" + typeText + ")"
	}
	fmt.Fprintf(&out, "\ntheorem %s : %s := by\n", name, typeText)

	keys := make([]string, 0, len(r.Divisors))
	for n := range r.Divisors {
		keys = append(keys, n)
	}
	sort.Strings(keys)
	var lemmas []string
	for i, n := range keys {
		d, _ := new(big.Int).SetString(r.Divisors[n], 10)
		value, _ := new(big.Int).SetString(n, 10)
		q := new(big.Int).Quo(value, d)
		lemma := fmt.Sprintf("aw_composite_%d", i+1)
		lemmas = append(lemmas, lemma)
		fmt.Fprintf(&out, "  have %s : ¬ Nat.Prime %s :=\n", lemma, n)
		fmt.Fprintf(&out, "    Nat.not_prime_of_mul_eq (a := %s) (b := %s)\n", d, q)
		out.WriteString("      (by norm_num) (by norm_num) (by norm_num)\n")
	}
	finish := "solve | norm_num [" + strings.Join(lemmas, ", ") + "] | decide +kernel"
	if s.Target != nil {
		if s.Mode == "forall_refute" {
			out.WriteString("  push Not\n")
		}
		// A closed guard can appear between existential binders in a
		// supplied type. Discharge it before inserting the next witness.
		for i, w := range witnesses {
			fmt.Fprintf(&out, "  use (discharger := skip) %s\n", w)
			if i+1 < len(witnesses) {
				out.WriteString("  all_goals (repeat' apply And.intro)\n")
				fmt.Fprintf(&out, "  all_goals (first | guard_target =~ @Exists _ _ | (%s))\n", finish)
			}
		}
		fmt.Fprintf(&out, "  all_goals (%s)\n", finish)
	} else if s.Mode == "exists" {
		fmt.Fprintf(&out, "  use (discharger := skip) %s\n  all_goals (%s)\n", strings.Join(witnesses, ", "), finish)
	} else {
		guardProof := finish
		if len(guards) == 0 {
			guardProof = "trivial"
		}
		fmt.Fprintf(&out, "  intro aw_claim\n  have aw_fact := aw_claim %s (by %s)\n", strings.Join(witnesses, " "), guardProof)
		// Supplying the instantiated proposition gives decide a closed goal.
		concrete := make([]string, len(witnesses))
		for i, w := range witnesses {
			concrete[i] = w
			if s.Vars[i].Domain == "nat" {
				concrete[i] = "(Int.ofNat " + w + ")"
			}
		}
		fmt.Fprintf(&out, "  have aw_not : ¬ %s := by\n    %s\n  exact aw_not aw_fact\n",
			renderExpr(s.predicate, concrete, tablePrefix), finish)
	}
	return out.String()
}
