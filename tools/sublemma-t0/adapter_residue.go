package main

import (
	"errors"
	"fmt"
	"math/big"
	"regexp"
	"strconv"
	"strings"

	"github.com/1-13rm0d/sublemma/tools/internal/leanlex"
)

type residueExpr struct {
	Op    string         `json:"op"`
	Name  string         `json:"name,omitempty"`
	Value *big.Int       `json:"value,omitempty"`
	Args  []*residueExpr `json:"args,omitempty"`
}

func polynomial(e *cartExpr, vs []cartVar, nodes *int) *residueExpr {
	*nodes++
	if e == nil || *nodes > 256 {
		return nil
	}
	r := &residueExpr{Op: e.op}
	switch e.op {
	case "var":
		r.Name = vs[e.slot].Name
	case "const":
		r.Value = e.num
	case "+", "-", "*", "^":
		if e.op == "^" {
			r.Op = "pow"
		}
		a, b := polynomial(e.left, vs, nodes), polynomial(e.right, vs, nodes)
		if a == nil || b == nil {
			return nil
		}
		r.Args = []*residueExpr{a, b}
	default:
		return nil
	}
	return r
}

func (e *cartExpr) residueLean(integer bool) string {
	switch e.op {
	case "var":
		x := fmt.Sprintf("x%d", e.slot+1)
		if integer {
			return x
		}
		return "Int.ofNat (ZMod.val " + x + ")"
	case "const":
		return fmt.Sprintf("(%s : Int)", e.num)
	case "^":
		exp := e.right.residueLean(integer)
		if !integer {
			exp = "(" + exp + ")"
		}
		return "(" + e.left.residueLean(integer) + " ^ " + exp + ".toNat)"
	}
	return "(" + e.left.residueLean(integer) + " " + e.op + " " + e.right.residueLean(integer) + ")"
}

func adaptResidueCert(s *parsedStmt) (*adaptedPlan, bool) {
	ts, ok := cartGoal(s)
	if !ok || len(ts) == 0 {
		return nil, false
	}
	if ts[0].text == "orderOf" {
		return residueOrder(s, ts)
	}
	quant, rel := "∀", "≠"
	if ts[0].text == "¬" {
		quant, rel = "∃", "="
		ts = stripOuterParens(ts[1:])
	}
	var vs []cartVar
	body, ok := cartBinders(ts, quant, &vs)
	if !ok {
		return nil, false
	}
	m := vs[0].Size
	integer := vs[0].Kind == "icc"
	if !integer && (quant != "∀" || vs[0].Kind != "zmod" || m < 2) {
		return nil, false
	}
	var names []map[string]string
	product := 1
	for _, v := range vs {
		if v.Kind != vs[0].Kind || v.Size != m || (!integer && product > cartLimit/m) {
			return nil, false
		}
		product *= m
		names = append(names, map[string]string{"name": v.Name})
	}
	e := cartParse(body, vs, 0)
	if e == nil || e.op != rel || e.right.num == nil {
		return nil, false
	}
	poly := polynomial(e.left, vs, new(int))
	if poly == nil {
		return nil, false
	}
	target := e.right.num
	spec := map[string]any{"mode": "obstruction", "modulus": m, "max_modulus": m, "max_assignments": cartLimit, "variables": names, "expression": poly, "targets": []*big.Int{target}}
	if integer {
		delete(spec, "modulus")
		spec["mode"] = "search_obstruction"
		spec["min_modulus"] = 2
		spec["max_modulus"] = 64
	}
	return cartPlan(s, "residue-cert", spec, func(code string) (string, string, bool, error) {
		mod := m
		if integer {
			match := searchMod.FindStringSubmatch(code)
			if match == nil {
				return "", "", false, errResidue
			}
			mod, _ = strconv.Atoi(match[1])
			if mod < 2 || mod > 64 {
				return "", "", false, errResidue
			}
			n := 1
			for range vs {
				if n > cartLimit/mod {
					return "", "", false, errResidue
				}
				n *= mod
			}
		}
		reduced := new(big.Int).Mod(target, big.NewInt(int64(mod)))
		var args, binders []string
		for i := range vs {
			args = append(args, fmt.Sprintf("_t0x%d", i))
			binders = append(binders, fmt.Sprintf("(x%d : ZMod %d)", i+1, mod))
		}
		signature := func(ints bool) string {
			return fmt.Sprintf("∀ %s, ¬ ((%s %% (%d : Int)) ∈ ([%s] : List Int))", strings.Join(binders, " "), e.left.residueLean(ints), mod, reduced)
		}
		want := map[string]string{"ResidueCert.obstructed": signature(false)}
		name := "ResidueCert.obstructed"
		if integer {
			name = "ResidueCert.intObstructed"
			for i := range vs {
				binders[i] = fmt.Sprintf("(x%d : Int)", i+1)
			}
			want[name] = signature(true)
		}
		helpers, err := privateResidue(code, want)
		if err != nil {
			return "", "", false, err
		}
		header := 0
		for _, b := range s.binders {
			for _, x := range b.names {
				args[header] = x
				header++
			}
		}
		intro := "  intro " + strings.Join(append(args[header:], "_t0h"), " ") + "\n"
		if quant == "∃" {
			intro = "  rintro ⟨" + strings.Join(args, ", ") + ", _t0h⟩\n"
		}
		proof := intro + "  apply " + name + " " + strings.Join(args, " ") + "\n  rw [_root_.List.mem_singleton]\n"
		if integer {
			proof += fmt.Sprintf("  change (%s %% (%d : Int)) = %s\n", replaceResidueVars(e.left, args, false), mod, reduced)
			proof += "  rw [_t0h]; decide +kernel"
		} else {
			proof += fmt.Sprintf("  apply _root_.Eq.trans (b := (%s : Int) %% %d)\n  · have _t0cast : ((%s : Int) : ZMod %d) = ((%s : Int) : ZMod %d) := by\n      simpa [Int.ofNat_eq_natCast, ZMod.natCast_zmod_val] using _t0h\n    have _t0val := _root_.congrArg (fun z : ZMod %d => (ZMod.val z : Int)) _t0cast\n    simpa only [ZMod.val_intCast, Nat.cast_ofNat] using _t0val\n  · decide +kernel", target, mod, replaceZModVars(e.left, args), mod, target, mod, mod)
		}
		return helpers, proof, false, nil
	})
}

func replaceResidueVars(e *cartExpr, args []string, matchZModExp bool) string {
	if e.op == "var" {
		return args[e.slot]
	}
	if e.num != nil {
		return e.residueLean(true)
	}
	if e.op == "^" {
		exp := fmt.Sprintf("(%s : Nat)", e.right.num)
		if matchZModExp {
			exp = "(" + e.right.residueLean(false) + ").toNat"
		}
		return fmt.Sprintf("(%s ^ %s)", replaceResidueVars(e.left, args, matchZModExp), exp)
	}
	return "(" + replaceResidueVars(e.left, args, matchZModExp) + " " + e.op + " " + replaceResidueVars(e.right, args, matchZModExp) + ")"
}
func replaceZModVars(e *cartExpr, args []string) string {
	vals := make([]string, len(args))
	for i, x := range args {
		vals[i] = "(Int.ofNat (ZMod.val " + x + "))"
	}
	return replaceResidueVars(e, vals, true)
}

func residueOrder(s *parsedStmt, ts []lexTok) (*adaptedPlan, bool) {
	parts := splitTopLevelOp(ts, "=", "=")
	if len(parts) != 2 || len(parts[0]) < 6 || parts[0][1].text != "(" {
		return nil, false
	}
	k, ok := parseIntLiteralToks(parts[1])
	if !ok || k.Sign() <= 0 || !k.IsUint64() {
		return nil, false
	}
	cast := splitTopLevelOp(stripOuterParens(parts[0][1:]), ":", ":")
	if len(cast) != 2 || len(cast[0]) == 0 || len(cast[1]) != 2 || cast[1][0].text != "ZMod" {
		return nil, false
	}
	base := cast[0]
	if base[0].text == "↑" {
		base = base[1:]
	}
	a, ok := parseIntLiteralToks(base)
	m, err := strconv.ParseInt(cast[1][1].text, 10, 64)
	if !ok || err != nil || m < 2 || m > 1_000_000_000_000 || new(big.Int).GCD(nil, nil, a, big.NewInt(m)).Cmp(big.NewInt(1)) != 0 {
		return nil, false
	}
	spec := map[string]any{"mode": "order", "base": a, "modulus": m, "expected_order": k}
	return cartPlan(s, "residue-cert", spec, func(code string) (string, string, bool, error) {
		typ := fmt.Sprintf("orderOf (((%s : ℤ) : ZMod %d)) = %s", a, m, k)
		helpers, err := privateResidue(code, map[string]string{"ResidueCert.order": typ})
		return helpers, "  simpa using ResidueCert.order", false, err
	})
}

var (
	searchMod  = regexp.MustCompile(`theorem ResidueCert\.obstructed : ∀ \(x1 : ZMod ([0-9]+)\)`)
	recOption  = regexp.MustCompile(`(?m)^set_option maxRecDepth [0-9]{1,6}$`)
	errResidue = errors.New("unexpected residue certificate")
)

// Check all public signatures, including the companion modular statement.
// Private proof terms remain subject to kernel checking.
func privateResidue(code string, want map[string]string) (string, error) {
	if leanlex.LintArtifact(recOption.ReplaceAllString(code, ""), leanlex.LintOptions{AllowImports: true}) != nil {
		return "", errResidue
	}
	ts, err := lexLeanTokens(code)
	if err != nil {
		return "", err
	}
	var b strings.Builder
	last := 0
	b.WriteString("import Mathlib\n")
	for i, t := range ts {
		private := i > 0 && ts[i-1].text == "private"
		switch t.text {
		case "import":
			if i+1 >= len(ts) || !strings.HasPrefix(ts[i+1].text, "Mathlib.") || !identifier.MatchString(ts[i+1].text) {
				return "", errResidue
			}
		case "namespace", "section", "end", "lemma", "alias":
			return "", errResidue
		case "def":
			if !private || i+1 >= len(ts) || (ts[i+1].text != "powerStep" && ts[i+1].text != "modPower") {
				return "", errResidue
			}
		case "theorem":
			if i+2 >= len(ts) {
				return "", errResidue
			}
			name := ts[i+1].text
			if private {
				if name != "finiteObstruction" && name != "emod_eq_of_zmod_eq" && name != "zmodReduce" && name != "modPower_eq" && !strings.HasPrefix(name, "orderPow") {
					return "", errResidue
				}
				continue
			}
			typ, ok := want[name]
			if !ok {
				return "", errResidue
			}
			expected, err := lexLeanTokens(": " + typ + " := by")
			if err != nil || len(expected) == 0 || i+2+len(expected) >= len(ts) {
				return "", errResidue
			}
			for j, tok := range expected {
				if ts[i+2+j].text != tok.text {
					return "", errResidue
				}
			}
			delete(want, name)
			b.WriteString(code[last:t.start] + "private ")
			last = t.start
		}
	}
	if len(want) != 0 {
		return "", errResidue
	}
	b.WriteString(code[last:])
	return b.String(), nil
}
