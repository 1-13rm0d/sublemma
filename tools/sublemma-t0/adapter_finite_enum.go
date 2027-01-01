package main

import (
	"errors"
	"fmt"
	"math/big"
	"strconv"
	"strings"
)

func intervalBound(ts []lexTok) (int64, bool) {
	ts = stripOuterParens(ts)
	if len(ts) > 2 && ts[len(ts)-2].text == ":" && (ts[len(ts)-1].text == "ℤ" || ts[len(ts)-1].text == "Int") {
		ts = ts[:len(ts)-2]
	}
	n, ok := parseIntLiteralToks(ts)
	if !ok || !n.IsInt64() {
		return 0, false
	}
	return n.Int64(), true
}

func intervalGuard(ts []lexTok, v *cartVar) bool {
	ts = stripOuterParens(ts)
	var lo, hi int64
	var ok bool
	if len(ts) >= 5 && ts[0].text == v.source && ts[1].text == "∈" && (ts[2].text == "Finset.Icc" || ts[2].text == "Set.Icc") {
		if ts[2].text == "Finset.Icc" {
			v.guard = "finset"
		} else {
			v.guard = "set"
		}
		end := 4
		if ts[3].text == "(" {
			end = findMatchingDelim(ts, 3, "(", ")") + 1
		}
		if end < 4 {
			return false
		}
		lo, ok = intervalBound(ts[3:end])
		if !ok {
			return false
		}
		hi, ok = intervalBound(ts[end:])
	} else {
		v.guard = "range"
		parts := splitTopLevelOp(ts, "∧", "∧")
		if len(parts) != 2 {
			return false
		}
		a, b := stripOuterParens(parts[0]), stripOuterParens(parts[1])
		if len(a) < 3 || len(b) < 3 || a[len(a)-2].text != "≤" || a[len(a)-1].text != v.source || b[0].text != v.source || b[1].text != "≤" {
			return false
		}
		lo, ok = intervalBound(a[:len(a)-2])
		if !ok {
			return false
		}
		hi, ok = intervalBound(b[2:])
	}
	if !ok || hi < lo || uint64(hi)-uint64(lo) >= cartLimit {
		return false
	}
	v.Lo = &lo
	v.Hi = &hi
	v.length = int(hi-lo) + 1
	return true
}

func cartGuards(ts []lexTok, vs []cartVar, exists bool) ([]lexTok, bool) {
	sep := "→"
	if exists {
		sep = "∧"
	}
	for i, v := range vs {
		if v.Kind != "icc" {
			continue
		}
		parts := splitTopLevelOp(ts, sep, sep)
		if len(parts) < 2 {
			return nil, false
		}
		end := len(parts[0])
		if !intervalGuard(ts[:end], &vs[i]) {
			if !exists || len(parts) < 3 {
				return nil, false
			}
			vs[i].splitGuard = true
			end += 1 + len(parts[1])
			if !intervalGuard(ts[:end], &vs[i]) {
				return nil, false
			}
		}
		ts = stripOuterParens(ts[end+1:])
	}
	return ts, len(ts) > 0
}

func adaptFiniteEnum(s *parsedStmt) (*adaptedPlan, bool) {
	ts, ok := cartGoal(s)
	if !ok {
		return nil, false
	}
	var vs []cartVar
	body, ok := cartBinders(ts, "∀", &vs)
	if !ok {
		return nil, false
	}
	body, ok = cartGuards(body, vs, false)
	if !ok {
		return nil, false
	}
	outer := len(vs)
	mode := "forall_check"
	if body[0].text == "∃" {
		mode = "forall_exists"
		body, ok = cartBinders(body, "∃", &vs)
		if !ok {
			return nil, false
		}
	}
	conclusion := body
	body, ok = cartGuards(body, vs[outer:], true)
	if !ok {
		return nil, false
	}
	product := 1
	for _, v := range vs {
		if v.length <= 0 || product > cartLimit/v.length {
			return nil, false
		}
		product *= v.length
	}
	expr := cartParse(body, vs, 0)
	if expr == nil {
		return nil, false
	}
	pred := enumPredicate(expr, vs, outer)
	if pred.json == nil {
		return nil, false
	}
	spec := map[string]any{"mode": mode, "vars": vs[:outer], "predicate": pred.json, "max_decisions": cartLimit, "max_bits": 256}
	if outer < len(vs) {
		spec["witness_vars"] = vs[outer:]
	}
	return cartPlan(s, "finite-enum", spec, func(code string) (string, string, bool, error) {
		helpers, k, err := enumCertificate(code, vs, outer, pred)
		if err != nil {
			return "", "", false, err
		}
		if k >= 0 {
			bridge, proof := enumRefuteBridge(vs, outer, k, body)
			return helpers + bridge, proof, true, nil
		}
		bridge, proof := enumBridge(s, vs, outer, conclusion)
		return helpers + bridge, proof, false, nil
	})
}

type enumTerm struct {
	json any
	lean string
}

func enumOp(op, lean string, args ...enumTerm) enumTerm {
	var nodes []any
	for _, arg := range args {
		if arg.json == nil {
			return enumTerm{}
		}
		nodes = append(nodes, arg.json)
	}
	return enumTerm{map[string]any{"op": op, "args": nodes}, lean}
}

func enumDomain(e *cartExpr, vs []cartVar) string {
	switch e.op {
	case "var":
		v := vs[e.slot]
		if v.Size > 0 {
			return v.Kind + strconv.Itoa(v.Size)
		}
		return v.Kind
	case "val":
		return "nat"
	case "true", "false":
		return "bool"
	case "const":
		if e.num != nil && e.num.Sign() < 0 {
			return "icc"
		}
		return ""
	}
	if e.right == nil {
		return "invalid"
	}
	a, b := enumDomain(e.left, vs), enumDomain(e.right, vs)
	if a == "" {
		return b
	}
	if b != "" && a != b {
		return "invalid"
	}
	return a
}

var enumOps = map[string]string{"≤": "<=", "≥": ">=", "≠": "!=", "∣": "dvd", "→": "implies", "∧": "and", "∨": "or", "¬": "not", "%": "mod", "/": "div", "^": "pow"}

func enumPredicate(e *cartExpr, vs []cartVar, outer int) enumTerm {
	op := enumOps[e.op]
	if op == "" {
		op = e.op
	}
	if e.op == "¬" {
		a := enumPredicate(e.left, vs, outer)
		return enumOp(op, "(!"+a.lean+")", a)
	}
	if cartPrec[e.op] >= 1 && cartPrec[e.op] <= 3 {
		a, b := enumPredicate(e.left, vs, outer), enumPredicate(e.right, vs, outer)
		join := " || "
		if op == "and" {
			join = " && "
		}
		lhs := a.lean
		if op == "implies" {
			lhs = "!" + lhs
		}
		return enumOp(op, "("+lhs+join+b.lean+")", a, b)
	}
	dom := enumDomain(e, vs)
	if dom == "invalid" {
		return enumTerm{}
	}
	if cartPrec[e.op] != 5 {
		if dom == "bool" {
			return enumValue(e, vs, outer, dom)
		}
		return enumTerm{}
	}
	if dom == "bool" && op != "=" && op != "!=" {
		return enumTerm{}
	}
	if strings.HasPrefix(dom, "zmod") && op != "=" && op != "!=" {
		return enumTerm{}
	}
	if strings.HasPrefix(dom, "fin") && op == "dvd" {
		return enumTerm{}
	}
	a, b := enumValue(e.left, vs, outer, dom), enumValue(e.right, vs, outer, dom)
	if op == "dvd" {
		return enumOp(op, "(divides "+a.lean+" "+b.lean+")", a, b)
	}
	rel := op
	if op == "!=" {
		rel = "≠"
	}
	return enumOp(op, "(decide ("+a.lean+" "+rel+" "+b.lean+"))", a, b)
}

// The native tool enumerates representatives. Reduce each Fin/ZMod operation
// before comparing values or using them as operands in a later operation.
func enumValue(e *cartExpr, vs []cartVar, outer int, dom string) enumTerm {
	var term enumTerm
	switch e.op {
	case "var", "val":
		side := "_a"
		if e.slot >= outer {
			side = "_b"
		}
		return enumTerm{map[string]string{"var": vs[e.slot].Name}, fmt.Sprintf("(v%d %s)", e.slot, side)}
	case "true", "false":
		return enumTerm{e.op == "true", e.op}
	case "const":
		if dom == "bool" || dom == "nat" && e.num.Sign() < 0 {
			return enumTerm{}
		}
		term = enumTerm{e.num, "(" + e.num.String() + " : Int)"}
	default:
		if cartPrec[e.op] < 6 || dom == "bool" {
			return enumTerm{}
		}
		a := enumValue(e.left, vs, outer, dom)
		rightDom := dom
		if e.op == "^" {
			rightDom = "nat"
		}
		b := enumValue(e.right, vs, outer, rightDom)
		switch e.op {
		case "^":
			term = enumOp("pow", "(intPow "+a.lean+" (Int.toNat "+b.lean+"))", a, b)
		case "/", "%":
			if strings.HasPrefix(dom, "zmod") || e.right.num != nil && e.right.num.Sign() == 0 {
				return enumTerm{}
			}
			op := enumOps[e.op]
			term = enumOp(op, "(Int.e"+op+" "+a.lean+" "+b.lean+")", a, b)
		default:
			lean := "(" + a.lean + " " + e.op + " " + b.lean + ")"
			if e.op == "-" && (dom == "nat" || dom == "") {
				return enumOp("nat_sub", "(max (0 : Int) "+lean+")", a, b)
			}
			term = enumOp(e.op, lean, a, b)
		}
	}
	if strings.HasPrefix(dom, "zmod") || strings.HasPrefix(dom, "fin") {
		n := strings.TrimLeft(dom, "zmodfin")
		size, _ := strconv.Atoi(n)
		return enumOp("mod", "(Int.emod "+term.lean+" ("+n+" : Int))", term, enumTerm{size, "(" + n + " : Int)"})
	}
	return term
}

func cartSize(vs []cartVar) int {
	n := 1
	for _, v := range vs {
		n *= v.length
	}
	return n
}

func enumDomains(b *strings.Builder, vs []cartVar, offset int, side, tuple string) {
	var names []string
	for i, v := range vs {
		digit := fmt.Sprintf("((i.val / %d) %% %d)", cartSize(vs[i+1:]), v.length)
		typ, term := "Int", "(Int.ofNat "+digit+")"
		if v.Kind == "icc" {
			term = fmt.Sprintf("(%d : Int) + %s", *v.Lo, term)
		}
		if v.Kind == "bool" {
			typ, term = "Bool", digit+" == 1"
		}
		fmt.Fprintf(b, "def v%d (i : %s) : %s := %s\n", offset+i, side, typ, term)
		names = append(names, fmt.Sprintf("v%d i", offset+i))
	}
	value := strings.Join(names, ", ")
	if len(names) > 1 {
		value = "(" + value + ")"
	}
	fmt.Fprintf(b, "\ndef %s (i : %s) := %s\n\n", tuple, side, value)
}

var errEnum = errors.New("finite-enum certificate mismatch")

// Return the checked counterexample index, or -1 for a positive certificate.
func enumCertificate(code string, vs []cartVar, outer int, term enumTerm) (string, int, error) {
	k := -1
	pred := term.lean
	var b strings.Builder
	n, m := cartSize(vs[:outer]), cartSize(vs[outer:])
	exists := outer < len(vs)
	b.WriteString("import Init\n\nnamespace FiniteEnum\n\nset_option maxRecDepth 10000\nset_option maxHeartbeats 10000000\n\n")
	fmt.Fprintf(&b, "abbrev A := Fin %d\n", n)
	args := "(_a : A)"
	if exists {
		fmt.Fprintf(&b, "abbrev B := Fin %d\n", m)
		args += " (_b : B)"
	}
	b.WriteString("\n")
	enumDomains(&b, vs[:outer], 0, "A", "tuple")
	if exists {
		enumDomains(&b, vs[outer:], outer, "B", "witnessTuple")
	}
	if strings.Contains(pred, "intPow ") {
		b.WriteString("def intPow (base : Int) (exponent : Nat) : Int :=\n  if exponent == 0 then 1 else if base == 0 then 0 else if base == 1 then 1 else\n    if base == -1 then (if exponent % 2 == 0 then 1 else -1) else base ^ exponent\n\n")
	}
	if strings.Contains(pred, "divides ") {
		b.WriteString("def divides (a b : Int) : Bool :=\n  if a == 0 then b == 0 else b % a == 0\n\n")
	}
	fmt.Fprintf(&b, "def predicate %s : Bool :=\n  %s\n\n", args, pred)
	if rest, ok := strings.CutPrefix(code, b.String()+"def counterexample : A := "); ok {
		entry, _, _ := strings.Cut(rest, "\n")
		var err error
		k, err = strconv.Atoi(entry)
		if err != nil || k < 0 || k >= n {
			return "", -1, errEnum
		}
		// The native enumerator stops at the first failed row. Even a
		// coordinated change to the index and tuple must reproduce it.
		for row := 0; row <= k; row++ {
			found := false
			for j := 0; j < m; j++ {
				result := enumAt(term.json, vs, row*m+j)
				if result == nil {
					return "", -1, errEnum
				}
				if result.Sign() != 0 {
					found = true
					break
				}
			}
			if found != (row < k) {
				return "", -1, errEnum
			}
		}
		enumCounterexample(&b, vs[:outer], k, exists)
	} else if !exists {
		b.WriteString("theorem certificate : ∀ a : A, predicate a = true := by decide +kernel\n")
	} else {
		b.WriteString("def witnessTable : Array B := #[")
		rest, ok := strings.CutPrefix(code, b.String())
		if !ok {
			return "", -1, errEnum
		}
		table, _, ok := strings.Cut(rest, "]")
		if !ok || strings.Count(table, ",")+1 != n {
			return "", -1, errEnum
		}
		for row, entry := range strings.Split(table, ", ") {
			idx, err := strconv.Atoi(entry)
			if err != nil || idx < 0 || idx >= m || strconv.Itoa(idx) != entry || !validWitness(term.json, vs, row*m+idx) {
				return "", -1, errEnum
			}
		}
		b.WriteString(table + "]\n\ndef witness (a : A) : B := witnessTable.getD a.val 0\ndef lookupWitness (a : A) := witnessTuple (witness a)\n\n")
		fmt.Fprintf(&b, "theorem witnessTableComplete : witnessTable.size = %d := by decide +kernel\n", n)
		b.WriteString("theorem witnessCorrect : ∀ a : A, predicate a (witness a) = true := by decide +kernel\n\ntheorem certificate : ∀ a : A, ∃ b : B, predicate a b = true :=\n  fun a => ⟨witness a, witnessCorrect a⟩\n")
	}
	b.WriteString("\nend FiniteEnum\n")
	if code != b.String() {
		return "", -1, errEnum
	}
	return strings.NewReplacer("import Init", "import Mathlib", "\ndef ", "\nprivate def ", "\nabbrev ", "\nprivate abbrev ", "\ntheorem ", "\nprivate theorem ").Replace(code), k, nil
}

func enumCoordinate(vs []cartVar, i, k int) int64 {
	v := vs[i]
	d := int64(k / cartSize(vs[i+1:]) % v.length)
	if v.Lo != nil {
		d += *v.Lo
	}
	return d
}

func enumCounterexample(b *strings.Builder, vs []cartVar, k int, exists bool) {
	var types, values []string
	for i, v := range vs {
		d := enumCoordinate(vs, i, k)
		typ, value := "Int", strconv.FormatInt(d, 10)
		if v.Kind == "bool" {
			typ, value = "Bool", strconv.FormatBool(d == 1)
		}
		types = append(types, typ)
		values = append(values, value)
	}
	tuple := strings.Join(values, ", ")
	if len(values) > 1 {
		tuple = "(" + tuple + ")"
	}
	fmt.Fprintf(b, "def counterexample : A := %d\ndef counterexampleTuple : %s := %s\n\n", k, strings.Join(types, " × "), tuple)
	b.WriteString("theorem counterexampleDecoded : tuple counterexample = counterexampleTuple := by decide +kernel\n\n")
	if exists {
		b.WriteString(`theorem failure : ∀ b : B, predicate counterexample b = false := by decide +kernel

theorem certificate : ¬ (∀ a : A, ∃ b : B, predicate a b = true) := by
  intro h
  obtain ⟨b, bad⟩ := h counterexample
  rw [failure b] at bad
  cases bad
`)
	} else {
		b.WriteString(`theorem failure : predicate counterexample = false := by decide +kernel

theorem certificate : ¬ (∀ a : A, predicate a = true) := by
  intro h
  have bad := h counterexample
  rw [failure] at bad
  cases bad
`)
	}
}

func enumDigit(v cartVar, d string) string {
	switch v.Kind {
	case "icc":
		return fmt.Sprintf("((%d : Int) + Int.ofNat %s)", *v.Lo, d)
	case "zmod":
		return fmt.Sprintf("((%s : Nat) : ZMod %d)", d, v.length)
	case "bool":
		return "(" + d + " == 1)"
	default:
		return fmt.Sprintf("(⟨%s, Nat.mod_lt _ (by decide)⟩ : Fin %d)", d, v.length)
	}
}

// Pack the quantified variables for a proof, or the proposed witnesses
// for a refutation. Integer guards justify the conversion to Fin.
func enumPack(vs []cartVar, values map[string]string, proof *strings.Builder) (idx, indexCall string, binders, args, rewrites []string) {
	if len(vs) == 0 {
		return
	}
	var digits, params []string
	hasZMod := false
	for i, v := range vs {
		x := v.source
		y := fmt.Sprintf("_t0v%d", i)
		typ := fmt.Sprintf("Fin %d", v.length)
		arg, digit := x, y+".val"
		values[x] = y
		switch v.Kind {
		case "bool":
			typ = "Bool"
			digit = y + ".toNat"
		case "zmod":
			arg = "⟨" + x + ".val, ZMod.val_lt _⟩"
			values[x] = enumDigit(v, digit)
			if !hasZMod {
				rewrites = append(rewrites, "ZMod.natCast_zmod_val")
				hasZMod = true
			}
		case "icc":
			switch v.guard {
			case "finset":
				fmt.Fprintf(proof, "  simp only [Finset.mem_Icc] at _t0h%d\n", i)
			case "set":
				fmt.Fprintf(proof, "  simp only [Set.mem_Icc] at _t0h%d\n", i)
			}
			fmt.Fprintf(proof, "  let %s : %s := ⟨(%s - (%d : Int)).toNat, by omega⟩\n", y, typ, x, *v.Lo)
			fmt.Fprintf(proof, "  have _t0eq%d : %s = %s := by dsimp only [%s]; rw [Int.ofNat_eq_natCast]; omega\n", i, enumDigit(v, digit), x, y)
			rewrites = append(rewrites, fmt.Sprintf("_t0eq%d", i))
			arg = y
			values[x] = enumDigit(v, digit)
		}
		binders = append(binders, "("+y+" : "+typ+")")
		digits = append(digits, fmt.Sprintf("%s * %d", digit, cartSize(vs[i+1:])))
		args = append(args, arg)
		params = append(params, y)
	}
	n := cartSize(vs)
	index := fmt.Sprintf("(⟨(%s) %% %d, Nat.mod_lt _ (by decide)⟩ : Fin %d)", strings.Join(digits, " + "), n, n)
	idx = fmt.Sprintf("\nprivate def _t0index %s := %s\n", strings.Join(binders, " "), index)
	indexCall = "(_t0index " + strings.Join(params, " ") + ")"
	return
}

func enumEquivalence(body []lexTok, values map[string]string, binders []string, pred string) string {
	words := tokTexts(body)
	for i, w := range words {
		name, _, val := strings.Cut(w, ".")
		if x, ok := values[name]; ok {
			words[i] = x
			if val {
				words[i] += ".val"
			}
		}
	}
	quant := ""
	if len(binders) > 0 {
		quant = "∀ " + strings.Join(binders, " ") + ", "
	}
	return fmt.Sprintf("\nset_option maxRecDepth 10000\nset_option maxHeartbeats 10000000\nprivate theorem _t0bridge : %s(%s = true ↔ (%s)) := by decide +kernel\n", quant, pred, strings.Join(words, " "))
}

// Specialize the equivalence to the failed row. Only the witness product
// remains quantified, so the kernel can check the bridge even for Int ranges.
func enumRefuteBridge(vs []cartVar, outer, k int, body []lexTok) (string, string) {
	values := map[string]string{}
	var actual, witnesses []string
	for i, v := range vs[:outer] {
		d := enumCoordinate(vs[:outer], i, k)
		var x string
		switch v.Kind {
		case "bool":
			x = strconv.FormatBool(d == 1)
		case "icc":
			x = fmt.Sprintf("(%d : Int)", d)
		case "fin":
			x = fmt.Sprintf("(%d : Fin %d)", d, v.length)
		case "zmod":
			x = fmt.Sprintf("(%d : ZMod %d)", d, v.length)
		}
		values[v.source] = x
		actual = append(actual, x)
	}
	for _, v := range vs[:outer] {
		if v.Kind == "icc" {
			actual = append(actual, "(by decide +kernel)")
		}
	}
	var proof strings.Builder
	proof.WriteString("  intro _t0h\n")
	inner := vs[outer:]
	for _, v := range inner {
		witnesses = append(witnesses, v.source)
	}
	for i, v := range inner {
		if v.Kind == "icc" {
			if v.splitGuard {
				witnesses = append(witnesses, fmt.Sprintf("_t0lo%d", i), fmt.Sprintf("_t0hi%d", i))
			} else {
				witnesses = append(witnesses, fmt.Sprintf("_t0h%d", i))
			}
		}
	}
	if len(inner) > 0 {
		fmt.Fprintf(&proof, "  obtain ⟨%s, _t0p⟩ := _t0h %s\n", strings.Join(witnesses, ", "), strings.Join(actual, " "))
	} else {
		fmt.Fprintf(&proof, "  have _t0p := _t0h %s\n", strings.Join(actual, " "))
	}
	idx, indexCall, binders, args, rewrites := enumPack(inner, values, &proof)
	pred, failure := "FiniteEnum.predicate FiniteEnum.counterexample", "FiniteEnum.failure"
	if len(inner) > 0 {
		pred += " " + indexCall
		failure += " (_t0index " + strings.Join(args, " ") + ")"
	}
	fmt.Fprintf(&proof, "  have _t0transport := %s\n", strings.Join(append([]string{"_t0bridge"}, args...), " "))
	if len(rewrites) > 0 {
		fmt.Fprintf(&proof, "  try simp only [%s] at _t0transport\n", strings.Join(rewrites, ", "))
	}
	fmt.Fprintf(&proof, "  have _t0ok := _t0transport.mpr _t0p\n  rw [%s] at _t0ok\n  cases _t0ok", failure)
	return idx + enumEquivalence(body, values, binders, pred), proof.String()
}

// Prove the translation on the full finite product in Lean. The forward
// direction then transports the native certificate (and any witness) to
// the original proposition, including interval membership obligations.
func enumBridge(s *parsedStmt, vs []cartVar, outer int, body []lexTok) (string, string) {
	var witnesses []string
	values := map[string]string{}
	var proof strings.Builder
	header := 0
	for _, b := range s.binders {
		header += len(b.names)
	}
	var intros []string
	for _, v := range vs[header:outer] {
		intros = append(intros, v.source)
	}
	for i, v := range vs[:outer] {
		if v.Kind == "icc" {
			intros = append(intros, fmt.Sprintf("_t0h%d", i))
		}
	}
	if len(intros) > 0 {
		fmt.Fprintf(&proof, "  intro %s\n", strings.Join(intros, " "))
	}
	idx, indexCall, binders, args, rewrites := enumPack(vs[:outer], values, &proof)
	pred := "FiniteEnum.predicate " + indexCall
	if outer < len(vs) {
		binders = append(binders, "(_t0b : FiniteEnum.B)")
		pred += " _t0b"
		for j, v := range vs[outer:] {
			d := fmt.Sprintf("((_t0b.val / %d) %% %d)", cartSize(vs[outer+j+1:]), v.length)
			values[v.source] = enumDigit(v, d)
			witnesses = append(witnesses, values[v.source])
		}
	}
	bridge := enumEquivalence(body, values, binders, pred)
	fmt.Fprintf(&proof, "  have _t0transport := _t0bridge %s\n", strings.Join(args, " "))
	if len(witnesses) > 0 {
		fmt.Fprintf(&proof, "  obtain ⟨_t0b, _t0ok⟩ := FiniteEnum.certificate (_t0index %s)\n", strings.Join(args, " "))
		fmt.Fprintf(&proof, "  refine ⟨%s, ?_⟩\n", strings.Join(witnesses, ", "))
		proof.WriteString("  have _t0res := (_t0transport _t0b).mp _t0ok\n")
	} else {
		proof.WriteString("  have _t0res := _t0transport.mp (FiniteEnum.certificate _)\n")
	}
	if len(rewrites) > 0 {
		fmt.Fprintf(&proof, "  try simp only [%s] at _t0res\n", strings.Join(rewrites, ", "))
	}
	proof.WriteString("  exact _t0res")
	return idx + bridge, proof.String()
}

// Check the untrusted table entries before binding, even when an altered
// index is still in range. Booleans here use 0/1 after static type checking.
func validWitness(predicate any, vs []cartVar, index int) bool {
	result := enumAt(predicate, vs, index)
	return result != nil && result.Sign() != 0
}

func enumAt(predicate any, vs []cartVar, index int) *big.Int {
	env := map[string]*big.Int{}
	for i := len(vs) - 1; i >= 0; i-- {
		v := vs[i]
		digit := int64(index % v.length)
		index /= v.length
		if v.Lo != nil {
			digit += *v.Lo
		}
		env[v.Name] = big.NewInt(digit)
	}
	return enumEval(predicate, env)
}

func enumBool(b bool) *big.Int {
	if b {
		return big.NewInt(1)
	}
	return new(big.Int)
}

func enumEval(node any, env map[string]*big.Int) *big.Int {
	switch x := node.(type) {
	case *big.Int:
		return x
	case int:
		return big.NewInt(int64(x))
	case bool:
		return enumBool(x)
	case map[string]string:
		return env[x["var"]]
	}
	obj := node.(map[string]any)
	op, args := obj["op"].(string), obj["args"].([]any)
	a := enumEval(args[0], env)
	if a == nil {
		return nil
	}
	switch op {
	case "not":
		return enumBool(a.Sign() == 0)
	case "and":
		if a.Sign() == 0 {
			return a
		}
	case "or":
		if a.Sign() != 0 {
			return a
		}
	case "implies":
		if a.Sign() == 0 {
			return enumBool(true)
		}
	}
	b := enumEval(args[1], env)
	if b == nil {
		return nil
	}
	z := new(big.Int)
	switch op {
	case "and", "or", "implies":
		return b
	case "=":
		return enumBool(a.Cmp(b) == 0)
	case "!=":
		return enumBool(a.Cmp(b) != 0)
	case "<":
		return enumBool(a.Cmp(b) < 0)
	case "<=":
		return enumBool(a.Cmp(b) <= 0)
	case ">":
		return enumBool(a.Cmp(b) > 0)
	case ">=":
		return enumBool(a.Cmp(b) >= 0)
	case "dvd":
		if a.Sign() == 0 {
			return enumBool(b.Sign() == 0)
		}
		return enumBool(z.Mod(b, a).Sign() == 0)
	case "+":
		z.Add(a, b)
	case "-":
		z.Sub(a, b)
	case "nat_sub":
		if a.Sign() < 0 || b.Sign() < 0 {
			return nil
		}
		if a.Cmp(b) > 0 {
			z.Sub(a, b)
		}
	case "*":
		z.Mul(a, b)
	case "pow":
		if a.BitLen() > 1 && (!b.IsUint64() || b.Uint64() > 256) {
			return nil
		}
		z.Exp(a, b, nil)
	case "mod", "div":
		if b.Sign() == 0 {
			return nil
		}
		if op == "div" {
			z.Div(a, b)
		} else {
			z.Mod(a, b)
		}
	default:
		return nil
	}
	if z.BitLen() > 256 {
		return nil
	}
	return z
}
