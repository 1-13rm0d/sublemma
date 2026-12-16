package main

import (
	"fmt"
	"slices"
	"strings"
)

func (s *spec) numeral(value string) string {
	return fmt.Sprintf("(%s : %s)", value, s.leanType())
}

func (s *spec) leanType() string {
	if s.domain == "int" {
		return "Int"
	}
	return "Nat"
}

func (s *spec) leanExpr(e *expression) string {
	args := make([]string, len(e.args))
	for i, child := range e.args {
		args[i] = s.leanExpr(child)
	}
	asNat := func(a string) string {
		if s.domain == "int" {
			return "(Int.toNat " + a + ")"
		}
		return a
	}
	magnitude := func(a string) string {
		if s.domain == "int" {
			return "(Int.natAbs " + a + ")"
		}
		return a
	}
	fromNat := func(a string) string {
		if s.domain == "int" {
			return "(Int.ofNat " + a + ")"
		}
		return a
	}
	binary := func(op string) string { return "(" + args[0] + " " + op + " " + args[1] + ")" }
	decide := func(prop string) string { return "(decide " + prop + ")" }
	switch e.op {
	case "state":
		if len(s.initial) == 0 {
			return "x"
		}
		return fmt.Sprintf("(x[%d]!)", e.lag)
	case "literal":
		return s.numeral(e.num.String())
	case "true", "false":
		return e.op
	case "if":
		return fmt.Sprintf("(if %s then %s else %s)", args[0], args[1], args[2])
	case "+", "*":
		return binary(e.op)
	case "int_sub", "-":
		return binary("-")
	case "nat_sub":
		diff := binary("-")
		if s.domain == "int" {
			return "(max 0 " + diff + ")"
		}
		return diff
	case "div":
		return binary("/")
	case "mod":
		return binary("%")
	case "pow":
		return "(" + args[0] + " ^ " + asNat(args[1]) + ")"
	case "gcd":
		return fromNat("(Nat.gcd " + magnitude(args[0]) + " " + magnitude(args[1]) + ")")
	case "isqrt":
		return fromNat("(Nat.sqrt " + asNat(args[0]) + ")")
	case "is_square":
		root := fromNat("(Nat.sqrt " + asNat(args[0]) + ")")
		return decide("(" + root + " ^ (2 : Nat) = " + args[0] + ")")
	case "digit_sum", "digit_prod", "digit_len", "reverse_digits":
		b := asNat(args[1])
		digits := "(Nat.digits (if " + b + " < 2 then 0 else " + b + ") " + magnitude(args[0]) + ")"
		switch e.op {
		case "digit_sum":
			return fromNat("(" + digits + ".sum)")
		case "digit_prod":
			return fromNat("(" + digits + ".prod)")
		case "digit_len":
			return fromNat("(" + digits + ".length)")
		default:
			return fromNat("(Nat.ofDigits " + b + " " + digits + ".reverse)")
		}
	case "smallest_prime_factor":
		a := magnitude(args[0])
		return fromNat("(if " + a + " < 2 then 0 else Nat.minFac " + a + ")")
	case "largest_prime_factor", "omega_distinct", "big_omega", "phi", "sigma1":
		a := magnitude(args[0])
		factors := "(Nat.primeFactorsList " + a + ")"
		switch e.op {
		case "largest_prime_factor":
			return fromNat("(" + factors + ".getLastD 0)")
		case "omega_distinct":
			return fromNat("(" + factors + ".eraseDups.length)")
		case "big_omega":
			return fromNat("(" + factors + ".length)")
		case "phi":
			return fromNat("(" + factors + ".eraseDups.foldl (fun acc p => acc / p * (p - 1)) " + a + ")")
		default:
			return fromNat("(if " + a + " = 0 then 0 else orbitSigma " + factors + ")")
		}
	case "prime":
		return decide("(Nat.Prime " + asNat(args[0]) + ")")
	case "composite":
		a := asNat(args[0])
		return "(" + decide("(2 ≤ "+a+")") + " && !" + decide("(Nat.Prime "+a+")") + ")"
	case "=", "<", ">":
		return decide(binary(e.op))
	case "!=":
		return decide(binary("≠"))
	case "<=":
		return decide(binary("≤"))
	case ">=":
		return decide(binary("≥"))
	case "dvd":
		return decide("(" + args[1] + " % " + args[0] + " = 0)")
	case "and":
		return binary("&&")
	case "or":
		return binary("||")
	case "not":
		return "(!" + args[0] + ")"
	default:
		panic("unvalidated expression")
	}
}

const sigmaLean = `private def orbitSigma (factors : List Nat) : Nat :=
  let (product, _, _, sum) := factors.foldl (fun (product, last, power, sum) p =>
    if p = last then (product, p, power * p, sum + power * p)
    else (product * sum, p, p, 1 + p)) (1, 0, 1, 1)
  product * sum

`

const avoidLean = `private theorem orbitAvoidEmpty {α : Type} (f : α → α) (t : α → Bool) (s : α) :
    ∀ k < 0, t (f^[k] s) = false := by omega

private theorem orbitAvoidExtend {α : Type} (f : α → α) (t : α → Bool) (s : α)
    (n : Nat) (earlier : ∀ k < n, t (f^[k] s) = false)
    (here : t (f^[n] s) = false) : ∀ k < n + 1, t (f^[k] s) = false := by
  intro k hk
  by_cases h : k < n
  · exact earlier k h
  · have heq : k = n := by omega
    simpa only [heq] using here

`

const cycleLean = `private theorem orbitModIndex {α : Type} (f : α → α) (s : α) (p d : Nat)
    (closed : f^[p + d] s = f^[p] s) (k : Nat) (hk : p ≤ k) :
    f^[k] s = f^[p + (k - p) % d] s := by
  have shift (r : Nat) : f^[p + r + d] s = f^[p + r] s := by
    calc
      f^[p + r + d] s = f^[r] (f^[p + d] s) := by
        rw [show p + r + d = r + (p + d) by omega, Function.iterate_add_apply]
      _ = f^[r] (f^[p] s) := by rw [closed]
      _ = f^[p + r] s := by rw [show p + r = r + p by omega, Function.iterate_add_apply]
  have strip (r q : Nat) : f^[p + r + d * q] s = f^[p + r] s := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc (p + r), Nat.add_assoc p r, shift, ← Nat.add_assoc p r, ih]
  have decompose := Nat.mod_add_div (k - p) d
  calc
    f^[k] s = f^[p + (k - p) % d + d * ((k - p) / d)] s :=
      congrArg (fun n => f^[n] s) (by omega)
    _ = f^[p + (k - p) % d] s := strip _ _

`

func hasOperator(e *expression, names ...string) bool {
	if e == nil {
		return false
	}
	if slices.Contains(names, e.op) {
		return true
	}
	for _, arg := range e.args {
		if hasOperator(arg, names...) {
			return true
		}
	}
	return false
}

func renderLean(s *spec, r report, wrapper string) string {
	if s.mode == modeModularSieve {
		cert, _ := renderModularSieveLeanBounded(s, r)
		return cert
	}
	var out strings.Builder
	uses := func(names ...string) bool {
		return hasOperator(s.step, names...) || hasOperator(s.target, names...)
	}
	out.WriteString("import Mathlib.Logic.Function.Iterate\n")
	if uses("digit_sum", "digit_prod", "digit_len", "reverse_digits") {
		out.WriteString("import Mathlib.Data.Nat.Digits.Defs\n")
	}
	if uses("smallest_prime_factor", "largest_prime_factor", "omega_distinct", "big_omega", "phi", "sigma1") {
		out.WriteString("import Mathlib.Data.Nat.Factors\n")
	} else if uses("prime", "composite") {
		out.WriteString("import Mathlib.Data.Nat.Prime.Defs\n")
	}
	if uses("isqrt", "is_square") {
		out.WriteString("import Mathlib.Data.Nat.Sqrt\n")
	}
	fmt.Fprintf(&out, "\n-- Orbit certificate for %s\n-- Spec SHA-256 %s\n\nopen Function\n\n", s.id, r.SpecSHA256)
	if uses("sigma1") {
		out.WriteString(sigmaLean)
	}
	stateType, seed := s.leanType(), "seed"
	if len(s.initial) != 0 {
		stateType = "List " + stateType
		for i := len(s.initial) - 1; i >= 0; i-- {
			seed += ", " + s.numeral(s.initial[i].String())
		}
		seed = "[" + seed + "]"
	}
	fmt.Fprintf(&out, "def orbitSeed (seed : %s) : %s := %s\n\n", s.leanType(), stateType, seed)
	step := s.leanExpr(s.step)
	if len(s.initial) != 0 {
		step += fmt.Sprintf(" :: x.take %d", len(s.initial))
	}
	fmt.Fprintf(&out, "def orbitStep (x : %s) : %s := %s\n\n", stateType, stateType, step)
	if s.target != nil {
		fmt.Fprintf(&out, "def orbitTarget (x : %s) : Bool := %s\n\n", stateType, s.leanExpr(s.target))
		out.WriteString(avoidLean)
	}
	if r.Status == cycle {
		out.WriteString(cycleLean)
	}

	names := map[string]int{}
	for i, item := range r.Results {
		if item.Status == unresolved || (s.mode == "cycle_avoid" && r.Status == cycle && item.Status != cycle) {
			continue
		}
		name := "orbit_certificate"
		if wrapper == "oma" {
			name = "OMA.solution"
			if item.Status == cycle {
				name = "OMA.disproof"
			}
		}
		names[name]++
		if names[name] > 1 {
			name = fmt.Sprintf("%s_%d", name, names[name])
		}
		emitProof(&out, s, item, i, name, wrapper)
	}
	return out.String()
}

func leanState(s *spec, x state) string {
	if len(x) == 1 {
		return s.numeral(x[0].String())
	}
	values := make([]string, len(x))
	for i, v := range x {
		values[i] = s.numeral(v.String())
	}
	return "[" + strings.Join(values, ", ") + "]"
}

func emitProof(out *strings.Builder, s *spec, item outcome, index int, name, wrapper string) {
	prefix := fmt.Sprintf("orbit%d", index)
	seed := "(orbitSeed " + s.numeral(item.Seed) + ")"
	last := *item.Step
	chunk := 16
	if item.Status != fixed {
		// Search evidence checks the target at every state, so retain each
		// single-edge checkpoint. Fixed replay can check longer chunks.
		chunk = 1
	}
	trace := func(k int) string { return fmt.Sprintf("%s_trace_%d", prefix, k) }
	avoid := func(k int) string { return fmt.Sprintf("%s_avoid_%d", prefix, k) }
	n := item.start
	fmt.Fprintf(out, "private theorem %s : orbitStep^[0] %s = %s := by rfl\n", trace(0), seed, leanState(s, n.value))
	for k := 0; k < last; {
		size := min(chunk, last-k)
		a := leanState(s, n.value)
		for range size {
			n = n.next
		}
		b := leanState(s, n.value)
		fmt.Fprintf(out, "private theorem %s : orbitStep^[%d] %s = %s := by\n", trace(k+size), k+size, seed, b)
		fmt.Fprintf(out, "  rw [show %d = %d + %d by decide, Function.iterate_add_apply, %s]\n", k+size, size, k, trace(k))
		fmt.Fprintf(out, "  exact (show orbitStep^[%d] %s = %s by decide +kernel)\n", size, a, b)
		k += size
	}
	if item.Status == fixed {
		fmt.Fprintf(out, "\ntheorem %s : orbitStep^[%d] %s = %s := %s\n\n", name, last, seed, leanState(s, n.value), trace(last))
		return
	}

	fmt.Fprintf(out, "\nprivate theorem %s : ∀ k < 0, orbitTarget (orbitStep^[k] %s) = false :=\n", avoid(0), seed)
	fmt.Fprintf(out, "  orbitAvoidEmpty orbitStep orbitTarget %s\n", seed)
	for k := 0; k < last; k++ {
		fmt.Fprintf(out, "private theorem %s : ∀ k < %d, orbitTarget (orbitStep^[k] %s) = false := by\n", avoid(k+1), k+1, seed)
		fmt.Fprintf(out, "  apply orbitAvoidExtend orbitStep orbitTarget %s %d %s\n", seed, k, avoid(k))
		fmt.Fprintf(out, "  rw [%s]\n  decide +kernel\n", trace(k))
	}

	switch item.Status {
	case hit:
		fmt.Fprintf(out, "\nprivate theorem %s_hit : orbitTarget (orbitStep^[%d] %s) = true := by\n", prefix, last, seed)
		fmt.Fprintf(out, "  rw [%s]\n  decide +kernel\n\n", trace(last))
		if wrapper == "oma" {
			fmt.Fprintf(out, "theorem %s : ∃ k : Nat, orbitTarget (orbitStep^[k] %s) = true :=\n  ⟨%d, %s_hit⟩\n\n", name, seed, last, prefix)
		} else {
			fmt.Fprintf(out, "theorem %s : orbitTarget (orbitStep^[%d] %s) = true ∧\n", name, last, seed)
			fmt.Fprintf(out, "    (∀ k < %d, orbitTarget (orbitStep^[k] %s) = false) :=\n  ⟨%s_hit, %s⟩\n\n", last, seed, prefix, avoid(last))
		}
	case cycle:
		emitCycle(out, s, item, prefix, name, seed, trace, avoid(last))
	}
}

func emitCycle(out *strings.Builder, s *spec, item outcome, prefix, name, seed string, trace func(int) string, avoid string) {
	p, d, end := *item.Prefix, item.Period, *item.Step
	fmt.Fprintf(out, "\nprivate theorem %s_closed : orbitStep^[%d + %d] %s = orbitStep^[%d] %s := by\n", prefix, p, d, seed, p, seed)
	fmt.Fprintf(out, "  change orbitStep^[%d] %s = orbitStep^[%d] %s\n  rw [%s, %s]\n", end, seed, p, seed, trace(end), trace(p))
	fmt.Fprintf(out, "\nprivate theorem %s_never : ∀ k, orbitTarget (orbitStep^[k] %s) = false := by\n", prefix, seed)
	fmt.Fprintf(out, "  intro k\n  by_cases h : k < %d\n  · exact %s k (by omega)\n", p, avoid)
	fmt.Fprintf(out, "  · have period_pos : 0 < (%d : Nat) := by decide\n", d)
	fmt.Fprintf(out, "    rw [orbitModIndex orbitStep %s %d %d %s_closed k (by omega)]\n", seed, p, d, prefix)
	fmt.Fprintf(out, "    exact %s _ (by have := Nat.mod_lt (k - %d) period_pos; omega)\n", avoid, p)
	fmt.Fprintf(out, "\ntheorem %s : ¬ (∀ seed : %s, ∃ k : Nat, orbitTarget (orbitStep^[k] (orbitSeed seed)) = true) := by\n", name, s.leanType())
	fmt.Fprintf(out, "  intro h\n  obtain ⟨k, hk⟩ := h %s\n  rw [%s_never k] at hk\n  cases hk\n\n", s.numeral(item.Seed), prefix)
}
