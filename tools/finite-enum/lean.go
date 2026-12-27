package main

import (
	"fmt"
	"sort"
	"strconv"
	"strings"
)

func renderLean(s *spec, r *result) string {
	var out strings.Builder
	out.WriteString("import Init\n\nnamespace FiniteEnum\n\n")
	out.WriteString("set_option maxRecDepth 10000\nset_option maxHeartbeats 10000000\n\n")
	name := "certificate"
	if s.design != nil {
		renderDesign(&out, s.design, r, name)
	} else {
		renderEnumeration(&out, s, r, name)
	}
	out.WriteString("\nend FiniteEnum\n")
	return out.String()
}

func renderEnumeration(out *strings.Builder, s *spec, r *result, name string) {
	fmt.Fprintf(out, "abbrev A := Fin %d\n", r.OuterSize)
	if s.Mode == "forall_exists" {
		fmt.Fprintf(out, "abbrev B := Fin %d\n", r.InnerSize)
	}
	fmt.Fprintln(out)
	renderDomains(out, s.outer, 0, "A", "tuple")
	if s.Mode == "forall_exists" {
		renderDomains(out, s.inner, len(s.outer), "B", "witnessTuple")
	}

	uses := make(map[string]bool)
	s.predicate.collectLeanUses(uses)
	if uses["pow"] {
		out.WriteString("def intPow (base : Int) (exponent : Nat) : Int :=\n" +
			"  if exponent == 0 then 1 else if base == 0 then 0 else if base == 1 then 1 else\n" +
			"    if base == -1 then (if exponent % 2 == 0 then 1 else -1) else base ^ exponent\n\n")
	}
	if uses["powmod"] {
		out.WriteString(leanPowMod)
	}
	if uses["dvd"] {
		out.WriteString("def divides (a b : Int) : Bool :=\n  if a == 0 then b == 0 else b % a == 0\n\n")
	}
	var tables []string
	for table := range s.Tables {
		if uses["table:"+table] {
			tables = append(tables, table)
		}
	}
	sort.Strings(tables)
	for _, table := range tables {
		fmt.Fprintf(out, "def table_%s : Array Int := #[", table)
		for i, n := range s.Tables[table] {
			comma(out, i)
			out.WriteString(n.String())
		}
		out.WriteString("]\n\n")
	}

	arguments := "(_a : A)"
	indices := make([]string, len(s.outer)+len(s.inner))
	for i := range indices {
		side := "_a"
		if i >= len(s.outer) {
			side = "_b"
		}
		indices[i] = fmt.Sprintf("(v%d %s)", i, side)
	}
	if s.Mode == "forall_exists" {
		arguments += " (_b : B)"
	}
	fmt.Fprintf(out, "def predicate %s : Bool :=\n  %s\n\n", arguments, s.predicate.lean(indices))

	switch s.Mode {
	case "forall_check":
		if r.Status == "counterexample" {
			renderCounterexample(out, s, r)
			out.WriteString("theorem failure : predicate counterexample = false := by decide +kernel\n\n")
			fmt.Fprintf(out, "theorem %s : ¬ (∀ a : A, predicate a = true) := by\n  intro h\n  have bad := h counterexample\n  rw [failure] at bad\n  cases bad\n", name)
		} else {
			fmt.Fprintf(out, "theorem %s : ∀ a : A, predicate a = true := by decide +kernel\n", name)
		}
	case "forall_exists":
		if r.Status == "counterexample" {
			renderCounterexample(out, s, r)
			out.WriteString("theorem failure : ∀ b : B, predicate counterexample b = false := by decide +kernel\n\n")
			fmt.Fprintf(out, "theorem %s : ¬ (∀ a : A, ∃ b : B, predicate a b = true) := by\n  intro h\n  obtain ⟨b, bad⟩ := h counterexample\n  rw [failure b] at bad\n  cases bad\n", name)
		} else {
			out.WriteString("def witnessTable : Array B := #")
			writeInts(out, r.witnesses)
			out.WriteString("\n\ndef witness (a : A) : B := witnessTable.getD a.val 0\n")
			out.WriteString("def lookupWitness (a : A) := witnessTuple (witness a)\n\n")
			fmt.Fprintf(out, "theorem witnessTableComplete : witnessTable.size = %d := by decide +kernel\n", r.OuterSize)
			out.WriteString("theorem witnessCorrect : ∀ a : A, predicate a (witness a) = true := by decide +kernel\n\n")
			fmt.Fprintf(out, "theorem %s : ∀ a : A, ∃ b : B, predicate a b = true :=\n  fun a => ⟨witness a, witnessCorrect a⟩\n", name)
		}
	case "count":
		out.WriteString("def satisfying : List A := ")
		writeInts(out, r.satisfying)
		fmt.Fprintf(out, "\n\ndef satisfyingTuples : List (%s) := [", leanTupleType(s.outer))
		for i, index := range r.satisfying {
			comma(out, i)
			renderTuple(out, s.outer, index)
		}
		out.WriteString("]\n\n")
		fmt.Fprintf(out, `theorem %s :
    (List.finRange %d).filter predicate = satisfying ∧
    satisfying.map tuple = satisfyingTuples ∧
    satisfyingTuples.length = %d := by decide +kernel
`, name, r.OuterSize, *r.Count)
	}
}

func renderCounterexample(out *strings.Builder, s *spec, r *result) {
	fmt.Fprintf(out, "def counterexample : A := %d\ndef counterexampleTuple : %s := ",
		r.counterexample, leanTupleType(s.outer))
	renderTuple(out, s.outer, r.counterexample)
	out.WriteString("\n\ntheorem counterexampleDecoded : tuple counterexample = counterexampleTuple := by decide +kernel\n\n")
}

func leanTupleType(domains []domain) string {
	if len(domains) == 0 {
		return "Unit"
	}
	types := make([]string, len(domains))
	for i, d := range domains {
		types[i] = "Int"
		if d.Kind == "bool" {
			types[i] = "Bool"
		}
	}
	return strings.Join(types, " × ")
}

func renderTuple(out *strings.Builder, domains []domain, index int) {
	row := tuple(domains, index)
	if len(row) != 1 {
		out.WriteByte('(')
	}
	for i, v := range row {
		comma(out, i)
		if v.n != nil {
			out.WriteString(v.n.String())
		} else {
			out.WriteString(strconv.FormatBool(v.b))
		}
	}
	if len(row) != 1 {
		out.WriteByte(')')
	}
}

func renderDomains(out *strings.Builder, domains []domain, offset int, indexType, tupleName string) {
	strides := make([]int, len(domains))
	stride := 1
	for i := len(domains) - 1; i >= 0; i-- {
		strides[i] = stride
		stride *= domains[i].length
	}
	for i, d := range domains {
		digit := fmt.Sprintf("((i.val / %d) %% %d)", strides[i], d.length)
		typ := "Int"
		term := "(Int.ofNat " + digit + ")"
		switch d.Kind {
		case "icc":
			term = fmt.Sprintf("(%d : Int) + %s", *d.Lo, term)
		case "set":
			var list strings.Builder
			list.WriteString("#[")
			for j, n := range d.Values {
				comma(&list, j)
				fmt.Fprint(&list, n)
			}
			list.WriteByte(']')
			term = fmt.Sprintf("(%s : Array Int).getD %s 0", list.String(), digit)
		case "bool":
			typ, term = "Bool", digit+" == 1"
		}
		fmt.Fprintf(out, "def v%d (i : %s) : %s := %s\n", offset+i, indexType, typ, term)
	}
	fmt.Fprintf(out, "\ndef %s (%s : %s) := ", tupleName, tupleArgument(domains), indexType)
	switch len(domains) {
	case 0:
		out.WriteString("()")
	case 1:
		fmt.Fprintf(out, "v%d i", offset)
	default:
		out.WriteByte('(')
		for i := range domains {
			comma(out, i)
			fmt.Fprintf(out, "v%d i", offset+i)
		}
		out.WriteByte(')')
	}
	out.WriteString("\n\n")
}

func tupleArgument(domains []domain) string {
	if len(domains) == 0 {
		return "_"
	}
	return "i"
}

func (e *expression) collectLeanUses(uses map[string]bool) {
	uses[e.op] = true
	if e.op == "lookup" {
		uses["table:"+e.tableName] = true
	}
	for _, arg := range e.args {
		arg.collectLeanUses(uses)
	}
}

func (e *expression) lean(variables []string) string {
	switch e.op {
	case "var":
		return variables[e.index]
	case "":
		if e.kind == boolean {
			return strconv.FormatBool(e.value.b)
		}
		return "(" + e.value.n.String() + " : Int)"
	}
	args := make([]string, len(e.args))
	for i, arg := range e.args {
		args[i] = arg.lean(variables)
	}
	a := args[0]
	switch e.op {
	case "not":
		return "(!" + a + ")"
	case "abs":
		return "(Int.ofNat (Int.natAbs " + a + "))"
	case "lookup":
		return fmt.Sprintf("(table_%s.getD (Int.toNat %s) 0)", e.tableName, a)
	}
	b := args[1]
	switch e.op {
	case "if":
		return fmt.Sprintf("(if %s then %s else %s)", a, b, args[2])
	case "div":
		return fmt.Sprintf("(Int.ediv %s %s)", a, b)
	case "mod":
		return fmt.Sprintf("(Int.emod %s %s)", a, b)
	case "pow":
		return fmt.Sprintf("(intPow %s (Int.toNat %s))", a, b)
	case "powmod":
		return fmt.Sprintf("(powMod %s (Int.toNat %s) %s)", a, b, args[2])
	case "nat_sub":
		return fmt.Sprintf("(max (0 : Int) (%s - %s))", a, b)
	case "gcd":
		return fmt.Sprintf("(Int.ofNat (Int.gcd %s %s))", a, b)
	case "dvd":
		return fmt.Sprintf("(divides %s %s)", a, b)
	case "int_sub":
		return fmt.Sprintf("(%s - %s)", a, b)
	case "and":
		return fmt.Sprintf("(%s && %s)", a, b)
	case "or":
		return fmt.Sprintf("(%s || %s)", a, b)
	case "implies":
		return fmt.Sprintf("(!%s || %s)", a, b)
	case "=", "!=", "<", "<=", ">", ">=":
		relation := e.op
		if relation == "!=" {
			relation = "≠"
		}
		return fmt.Sprintf("(decide (%s %s %s))", a, relation, b)
	default:
		return fmt.Sprintf("(%s %s %s)", a, e.op, b)
	}
}

const leanPowMod = `def powModLoop (modulus : Int) : Nat → Int → Nat → Int
  | 0, _, _ => 1 % modulus
  | fuel + 1, base, exponent =>
    if exponent == 0 then 1 % modulus else
      let next := powModLoop modulus fuel (base * base % modulus) (exponent / 2)
      if exponent % 2 == 0 then next else base * next % modulus

def powMod (base : Int) (exponent : Nat) (modulus : Int) : Int :=
  powModLoop modulus (exponent.log2 + 1) (base % modulus) exponent

`

func renderDesign(out *strings.Builder, d *design, r *result, name string) {
	out.WriteString("def blocks : List (List Nat) := [")
	for i, block := range r.Blocks {
		comma(out, i)
		writeInts(out, block)
	}
	out.WriteString("]\n\n")
	out.WriteString(`def subsets (size : Nat) (points : List Nat) : List (List Nat) :=
  if size > points.length then [] else
  match size, points with
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, point :: rest => (subsets k rest).map (point :: ·) ++ subsets (k + 1) rest

`)
	fmt.Fprintf(out, "def incidences := blocks.flatMap (subsets %d)\n\n", d.T)
	fmt.Fprintf(out, `theorem %s :
    blocks.Nodup ∧
    blocks.length = %d ∧
    blocks.all (fun block => block.length == %d &&
      decide (block.Pairwise (· < ·)) && block.all (fun point => decide (point < %d))) = true ∧
    (subsets %d (List.range %d)).all (fun incidence => incidences.count incidence == 1) = true := by
  decide +kernel
`, name, len(r.Blocks), d.K, d.V, d.T, d.V)
}

func comma(out *strings.Builder, i int) {
	if i > 0 {
		out.WriteString(", ")
	}
}

func writeInts(out *strings.Builder, values []int) {
	out.WriteByte('[')
	for i, n := range values {
		comma(out, i)
		fmt.Fprint(out, n)
	}
	out.WriteByte(']')
}
