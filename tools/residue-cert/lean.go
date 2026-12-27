package main

import (
	"fmt"
	"math/big"
	"slices"
	"strconv"
	"strings"
)

const modPowerLean = `
private def powerStep (b m : Int) (bit : Bool) (a : Int) : Int :=
  ((if bit then b else 1) * (a * a)) % m

private def modPower (b m : Int) (e : Nat) : Int :=
  Nat.binaryRec (1 % m) (fun bit _ a => powerStep b m bit a) e

private theorem modPower_eq (b m : Int) (e : Nat) : modPower b m e = (b ^ e) % m := by
  have hzero : powerStep b m false (1 % m) = 1 % m := by
    simp [powerStep, ← Int.mul_emod]
  induction e using Nat.binaryRec with
  | zero => simp [modPower]
  | bit bit n ih =>
    have step : modPower b m (n.bit bit) = powerStep b m bit (modPower b m n) :=
      Nat.binaryRec_eq bit n (Or.inl hzero)
    rw [step, ih]
    cases bit with
    | false =>
      simp only [powerStep, Bool.false_eq_true, if_false, one_mul, Nat.bit_val,
        Bool.toNat_false, Nat.add_zero, two_mul, pow_add]
      exact (Int.mul_emod (b ^ n) (b ^ n) m).symm
    | true =>
      simp only [powerStep, if_true, Nat.bit_val, Bool.toNat_true, two_mul, pow_add, pow_one]
      rw [Int.mul_comm b, Int.mul_emod, ← Int.mul_emod (b ^ n) (b ^ n)]
      exact (Int.mul_emod (b ^ n * b ^ n) b m).symm

`

func renderLean(result report) (string, error) {
	var out strings.Builder
	name := "ResidueCert." + result.Status
	out.WriteString("import Mathlib.Data.Int.ModEq\nimport Mathlib.Data.Fintype.Basic\n")
	switch {
	case result.Covering != nil:
		out.WriteString("\n")
		if err := renderCovering(&out, result.Covering, name); err != nil {
			return "", err
		}
	case result.Obstruction != nil:
		out.WriteString("import Mathlib.Data.ZMod.Basic\n")
		if usesPowmod(result.Obstruction.expr) {
			out.WriteString("import Mathlib.Data.Nat.BinaryRec\n")
			out.WriteString(modPowerLean)
		}
		// Elaborating an explicit domain list traverses its nested cons cells.
		// Scale Lean's recursion budget with the largest domain or target list so that
		// otherwise valid large-domain fallback certificates can be checked.
		largestList := len(result.Obstruction.targets)
		for _, domain := range result.Obstruction.domains {
			if len(domain) > largestList {
				largestList = len(domain)
			}
		}
		if largestList > 0 {
			fmt.Fprintf(&out, "\nset_option maxRecDepth %d\n", 1024+4*largestList)
		}
		out.WriteString("\n")
		renderObstruction(&out, result.Obstruction, name)
	case result.Order != nil:
		out.WriteString("import Mathlib.Data.ZMod.Basic\nimport Mathlib.GroupTheory.OrderOfElement\nimport Mathlib.Data.Nat.BinaryRec\nimport Mathlib.Tactic.NormNum.Prime\n")
		out.WriteString(modPowerLean)
		renderOrder(&out, result.Order, name)
	case result.PowerLift != nil:
		out.WriteString("import Mathlib.Data.Nat.BinaryRec\n")
		if result.PowerLift.Filter == "primes" {
			out.WriteString("import Mathlib.Data.Nat.Prime.Defs\n")
		}
		out.WriteString(modPowerLean)
		renderPower(&out, result.PowerLift, name)
	default:
		return "", fmt.Errorf("no completed result to certify")
	}
	return out.String(), nil
}

func renderCovering(out *strings.Builder, r *coveringResult, name string) error {
	count := len(r.Classes)
	fmt.Fprintf(out, "private abbrev Class := Fin %d\n\n", count)
	fmt.Fprintf(out, "private def residue (i : Class) : Int := (#[%s] : Array Int)[i.val]!\n",
		classColumn(r.Classes, func(c coverClass) int { return c.Residue }))
	fmt.Fprintf(out, "private def modulus (i : Class) : Int := (#[%s] : Array Int)[i.val]!\n\n",
		classColumn(r.Classes, func(c coverClass) int { return c.Modulus }))
	if r.Uncovered != nil {
		out.WriteString("private def Covers (n : Int) : Prop := ∃ i : Class, n ≡ residue i [ZMOD modulus i]\n\n")
		fmt.Fprintf(out, "private theorem missing : ¬ Covers %d := by\n  unfold Covers\n  decide +kernel\n\n", *r.Uncovered)
		fmt.Fprintf(out, "theorem %s : ∃ n : Int, ∀ i : Class, ¬ n ≡ residue i [ZMOD modulus i] :=\n  ⟨%d, fun i hi => missing ⟨i, hi⟩⟩\n", name, *r.Uncovered)
		return nil
	}
	if r.LCM <= 0 || len(r.Cover) != r.LCM {
		return fmt.Errorf("covering witness table length %d does not match positive LCM %d", len(r.Cover), r.LCM)
	}
	period, used := coveringWitnessPeriod(r)
	quotients := make([]int, len(r.Classes))
	for i, class := range r.Classes {
		if used == nil {
			quotients[i] = class.Quotient
		} else if used[i] {
			quotients[i] = period / class.Modulus
		}
	}
	fmt.Fprintf(out, "private abbrev Period := Fin %d\n", period)
	fmt.Fprintf(out, "private def quotient (i : Class) : Int := (#[%s] : Array Int)[i.val]!\n", intList(quotients))
	fmt.Fprintf(out, "private def pick (j : Period) : Class := (#[%s] : Array Class)[j.val]!\n\n", intList(r.Cover[:period]))
	fmt.Fprintf(out, `private theorem quotient_checked : ∀ j : Period, (%d : Int) = modulus (pick j) * quotient (pick j) := by
  decide +kernel

private theorem divides (j : Period) : modulus (pick j) ∣ (%d : Int) :=
  ⟨quotient (pick j), quotient_checked j⟩

private theorem finiteCover : ∀ j : Period, (j.val : Int) ≡ residue (pick j) [ZMOD modulus (pick j)] := by
  decide +kernel

theorem %s : ∀ n : Int, ∃ i : Class, n ≡ residue i [ZMOD modulus i] := by
  intro n
  let j : Period := ⟨(n %% %d).toNat, by omega⟩
  have hj : (j.val : Int) = n %% %d := by dsimp [j]; omega
  refine ⟨pick j, ?_⟩
  have h := finiteCover j
  change (j.val : Int) %% modulus (pick j) = residue (pick j) %% modulus (pick j) at h
  rw [hj, Int.emod_emod_of_dvd n (divides j)] at h
  exact h
`, period, period, name, period, period)
	return nil
}

func coveringWitnessPeriod(r *coveringResult) (int, []bool) {
	used := make([]bool, len(r.Classes))
	for _, idx := range r.Cover {
		if idx < 0 || idx >= len(r.Classes) || r.Classes[idx].Modulus <= 0 {
			return r.LCM, nil
		}
		used[idx] = true
	}
	period := 1
	for i, isUsed := range used {
		if !isUsed {
			continue
		}
		period = lcmInt(period, r.Classes[i].Modulus)
	}
	if period <= 0 || period > len(r.Cover) || r.LCM%period != 0 {
		return r.LCM, nil
	}
	for i := period; i < len(r.Cover); i++ {
		if r.Cover[i] != r.Cover[i%period] {
			return r.LCM, nil
		}
	}
	return period, used
}

func gcdInt(a, b int) int {
	for b != 0 {
		a, b = b, a%b
	}
	return a
}

func lcmInt(a, b int) int {
	if a == 0 || b == 0 {
		return 0
	}
	return (a / gcdInt(a, b)) * b
}

func classColumn(classes []coverClass, field func(coverClass) int) string {
	values := make([]int, len(classes))
	for i, class := range classes {
		values[i] = field(class)
	}
	return intList(values)
}

func intList(values []int) string {
	parts := make([]string, len(values))
	for i, n := range values {
		parts[i] = strconv.Itoa(n)
	}
	return strings.Join(parts, ", ")
}

func renderObstruction(out *strings.Builder, r *obstructionResult, name string) {
	var finBinders, zmodBinders, finValues, zmodValues, activeToFin []string
	emptyHypothesis := ""
	hasInert := len(r.InertVariables) > 0 && len(r.inertSlots) == len(r.Variables)
	for i := range r.Variables {
		x := fmt.Sprintf("x%d", i+1)
		zmodBinders = append(zmodBinders, fmt.Sprintf("(%s : ZMod %d)", x, r.Modulus))
		zmodValues = append(zmodValues, "(ZMod.val "+x+")")
		isInert := hasInert && r.inertSlots[i]
		if domain := r.domains[i]; domain != nil {
			hyp := fmt.Sprintf("h%d", i+1)
			if len(domain) == 0 {
				emptyHypothesis = hyp
			}
			if isInert {
				finValues = append(finValues, "0")
			} else {
				finBinders = append(finBinders, fmt.Sprintf("∀ %s ∈ ([%s] : List Nat), ", x, intList(domain)))
				finValues = append(finValues, x)
				activeToFin = append(activeToFin, "(ZMod.val "+x+")", hyp)
			}
		} else if isInert {
			finValues = append(finValues, "0")
		} else {
			finBinders = append(finBinders, fmt.Sprintf("∀ (%s : Fin %d), ", x, r.Modulus))
			finValues = append(finValues, x+".val")
			activeToFin = append(activeToFin, "⟨ZMod.val "+x+", ZMod.val_lt "+x+"⟩")
		}
	}
	zmod := strings.Join(zmodBinders, " ")
	rewrite := ""
	if usesPowmod(r.expr) {
		rewrite = "modPower_eq"
	}
	if r.Witness != nil {
		var reps, witnesses []string
		for _, v := range r.Witness.Tuple {
			reps = append(reps, fmt.Sprintf("(%d : Nat)", v))
			witnesses = append(witnesses, fmt.Sprintf("(%d : ZMod %d)", v, r.Modulus))
		}
		fmt.Fprintf(out, "private theorem witnessChecked : %s := by\n  decide +kernel\n\n", r.leanProperty(reps, true, true, true))
		fmt.Fprintf(out, "theorem %s : ∃ %s, %s := by\n", name, zmod, r.leanProperty(zmodValues, false, true, true))
		fmt.Fprintf(out, "  refine ⟨%s, ?_⟩\n", strings.Join(witnesses, ", "))
		fmt.Fprintf(out, "  change %s\n", r.leanProperty(reps, false, true, true))
		leanExact(out, rewrite, "witnessChecked")
		return
	}
	needZModReduce := hasInert && exprUsesAny(r.expr, r.inertSlots)
	if r.intBridgeEligible || needZModReduce {
		out.WriteString(emodEqOfZModEqLean)
	}
	if emptyHypothesis == "" {
		if needZModReduce {
			renderZModReduce(out, r)
		}
		fmt.Fprintf(out, "private theorem finiteObstruction : %s%s := by\n  decide +kernel\n\n",
			strings.Join(finBinders, ""), r.leanProperty(finValues, true, false, false))
	}
	fmt.Fprintf(out, "theorem %s : ∀ %s, %s := by\n  intro", name, zmod, r.leanProperty(zmodValues, false, false, true))
	for i := range r.Variables {
		fmt.Fprintf(out, " x%d", i+1)
	}
	for i, domain := range r.domains {
		if domain != nil {
			fmt.Fprintf(out, " h%d", i+1)
		}
	}
	out.WriteByte('\n')
	if emptyHypothesis != "" {
		fmt.Fprintf(out, "  simp at %s\n", emptyHypothesis)
	} else if needZModReduce {
		var reducedValues, zmodVars []string
		for i := range r.Variables {
			x := fmt.Sprintf("x%d", i+1)
			zmodVars = append(zmodVars, x)
			if r.inertSlots[i] {
				reducedValues = append(reducedValues, "0")
			} else {
				reducedValues = append(reducedValues, "(ZMod.val "+x+")")
			}
		}
		lhsExpr := leanExpression(r.expr, zmodValues, false)
		rhsExpr := leanExpression(r.expr, reducedValues, false)
		fmt.Fprintf(out, "  have hmod : (%s %% (%d : Int)) = (%s %% (%d : Int)) := by\n", lhsExpr, r.Modulus, rhsExpr, r.Modulus)
		fmt.Fprintf(out, "    apply emod_eq_of_zmod_eq (m := %d)\n", r.Modulus)
		if simpArgs := zmodCastSimpArgs(r.expr, true); len(simpArgs) > 0 {
			fmt.Fprintf(out, "    simp only [%s]\n", strings.Join(simpArgs, ", "))
		}
		fmt.Fprintf(out, "    exact zmodReduce %s\n", strings.Join(zmodVars, " "))
		out.WriteString("  rw [hmod]\n")
		term := "finiteObstruction"
		if len(activeToFin) > 0 {
			term += " " + strings.Join(activeToFin, " ")
		}
		leanExact(out, rewrite, term)
	} else {
		term := "finiteObstruction"
		if len(activeToFin) > 0 {
			term += " " + strings.Join(activeToFin, " ")
		}
		leanExact(out, rewrite, term)
	}
	if r.intBridgeEligible {
		out.WriteString("\n")
		renderIntObstructed(out, r, emptyHypothesis != "", needZModReduce)
	}
}

func exprUsesAny(e expression, mask []bool) bool {
	if e.Op == "var" {
		return e.slot < len(mask) && mask[e.slot]
	}
	for _, arg := range e.Args {
		if exprUsesAny(arg, mask) {
			return true
		}
	}
	return false
}

const emodEqOfZModEqLean = `private theorem emod_eq_of_zmod_eq {m : Nat} [NeZero m] {a b : Int}
    (h : (a : ZMod m) = (b : ZMod m)) : a % (m : Int) = b % (m : Int) := by
  have hv := congrArg (fun z : ZMod m => (ZMod.val z : Int)) h
  simpa only [ZMod.val_intCast] using hv

`

const dvdZModValLean = `private theorem dvd_zmod_val {d m g : Nat} (hg : g ∣ d) (hgm : g ∣ m) [NeZero m]
    {x : Int} (hx : (d : Int) ∣ x) : (ZMod.val (x : ZMod m)) % g = 0 := by
  have h1 : (g : Int) ∣ x := dvd_trans (Int.ofNat_dvd.mpr hg) hx
  have h2 : (g : Int) ∣ (m : Int) := Int.ofNat_dvd.mpr hgm
  have h3 : (g : Int) ∣ x % (m : Int) := by
    have hmul : (g : Int) ∣ (m : Int) * (x / (m : Int)) := dvd_mul_of_dvd_left h2 _
    have hsum : (m : Int) * (x / (m : Int)) + x % (m : Int) = x := Int.mul_ediv_add_emod x (m : Int)
    exact (Int.dvd_add_right hmul).mp (hsum.symm ▸ h1)
  have hval : ((ZMod.val (x : ZMod m) : Nat) : Int) = x % (m : Int) := ZMod.val_intCast x
  rw [← hval] at h3
  exact Nat.mod_eq_zero_of_dvd (Int.ofNat_dvd.mp h3)

`

const notDvdZModValLean = `private theorem not_dvd_zmod_val {d m : Nat} (hdm : d ∣ m) [NeZero m]
    {x : Int} (hx : ¬ ((d : Int) ∣ x)) : (ZMod.val (x : ZMod m)) % d ≠ 0 := by
  intro h0
  apply hx
  have h2 : (d : Int) ∣ (m : Int) := Int.ofNat_dvd.mpr hdm
  have hval : ((ZMod.val (x : ZMod m) : Nat) : Int) = x % (m : Int) := ZMod.val_intCast x
  have h3 : (d : Int) ∣ x % (m : Int) := by
    rw [← hval]
    exact Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero h0)
  have hsum : (m : Int) * (x / (m : Int)) + x % (m : Int) = x := Int.mul_ediv_add_emod x (m : Int)
  rw [← hsum]
  exact dvd_add (dvd_mul_of_dvd_left h2 _) h3

`

func renderZModReduce(out *strings.Builder, r *obstructionResult) {
	var binders, lhsVals, rhsVals []string
	for i := range r.Variables {
		x := fmt.Sprintf("x%d", i+1)
		binders = append(binders, fmt.Sprintf("(%s : ZMod %d)", x, r.Modulus))
		lhsVals = append(lhsVals, x)
		if r.inertSlots[i] {
			rhsVals = append(rhsVals, fmt.Sprintf("(0 : ZMod %d)", r.Modulus))
		} else {
			rhsVals = append(rhsVals, x)
		}
	}
	lhs := leanZModExpression(r.expr, lhsVals, int64(r.Modulus))
	rhs := leanZModExpression(r.expr, rhsVals, int64(r.Modulus))
	proof := leanZModReduceProof(r.expr, lhsVals, rhsVals, int64(r.Modulus))
	fmt.Fprintf(out, "private theorem zmodReduce %s :\n    %s = %s :=\n  %s\n\n",
		strings.Join(binders, " "), lhs, rhs, proof)
}

func leanZModExpression(e expression, vals []string, modulus int64) string {
	switch e.Op {
	case "const":
		return fmt.Sprintf("((%s : Int) : ZMod %d)", e.Value.String(), modulus)
	case "var":
		return vals[e.slot]
	case "pow":
		return fmt.Sprintf("(%s ^ (%s : Int).toNat)", leanZModExpression(e.Args[0], vals, modulus), e.Args[1].Value.String())
	default:
		return fmt.Sprintf("(%s %s %s)",
			leanZModExpression(e.Args[0], vals, modulus), e.Op,
			leanZModExpression(e.Args[1], vals, modulus))
	}
}

func leanZModZeroProof(e expression, vals []string, modulus int64) string {
	bigM := big.NewInt(modulus)
	switch e.Op {
	case "const":
		return fmt.Sprintf("(by decide : ((%s : Int) : ZMod %d) = 0)", e.Value.String(), modulus)
	case "+":
		p0 := leanZModZeroProof(e.Args[0], vals, modulus)
		p1 := leanZModZeroProof(e.Args[1], vals, modulus)
		return fmt.Sprintf("((congrArg₂ (· + ·) %s %s).trans (add_zero 0))", p0, p1)
	case "-":
		p0 := leanZModZeroProof(e.Args[0], vals, modulus)
		p1 := leanZModZeroProof(e.Args[1], vals, modulus)
		return fmt.Sprintf("((congrArg₂ (· - ·) %s %s).trans (sub_zero 0))", p0, p1)
	case "*":
		if zmodVanishes(e.Args[0], modulus) {
			rhs := leanZModExpression(e.Args[1], vals, modulus)
			p0 := leanZModZeroProof(e.Args[0], vals, modulus)
			return fmt.Sprintf("((congrArg (· * %s) %s).trans (zero_mul %s))", rhs, p0, rhs)
		}
		lhs := leanZModExpression(e.Args[0], vals, modulus)
		p1 := leanZModZeroProof(e.Args[1], vals, modulus)
		return fmt.Sprintf("((congrArg (%s * ·) %s).trans (mul_zero %s))", lhs, p1, lhs)
	case "pow":
		exp := e.Args[1].Value
		if zmodVanishes(e.Args[0], modulus) {
			p0 := leanZModZeroProof(e.Args[0], vals, modulus)
			return fmt.Sprintf("((congrArg (· ^ (%s : Int).toNat) %s).trans (zero_pow (by decide : (%s : Int).toNat ≠ 0)))",
				exp.String(), p0, exp.String())
		}
		if e.Args[0].Op == "*" {
			aExpr := leanZModExpression(e.Args[0].Args[0], vals, modulus)
			bExpr := leanZModExpression(e.Args[0].Args[1], vals, modulus)
			if e.Args[0].Args[0].Op == "const" && new(big.Int).Exp(e.Args[0].Args[0].Value, exp, bigM).Sign() == 0 {
				return fmt.Sprintf("((mul_pow %s %s (%s : Int).toNat).trans ((congrArg (· * (%s ^ (%s : Int).toNat)) (by decide : (%s ^ (%s : Int).toNat) = 0)).trans (zero_mul _)))",
					aExpr, bExpr, exp.String(), bExpr, exp.String(), aExpr, exp.String())
			}
			return fmt.Sprintf("((mul_pow %s %s (%s : Int).toNat).trans ((congrArg ((%s ^ (%s : Int).toNat) * ·) (by decide : (%s ^ (%s : Int).toNat) = 0)).trans (mul_zero _)))",
				aExpr, bExpr, exp.String(), aExpr, exp.String(), bExpr, exp.String())
		}
	}
	return "rfl"
}

func leanZModReduceProof(e expression, lhsVals, rhsVals []string, modulus int64) string {
	if zmodVanishes(e, modulus) {
		return fmt.Sprintf("((%s).trans (%s).symm)",
			leanZModZeroProof(e, lhsVals, modulus),
			leanZModZeroProof(e, rhsVals, modulus))
	}
	switch e.Op {
	case "const", "var":
		return "rfl"
	case "+":
		return fmt.Sprintf("congrArg₂ (· + ·) (%s) (%s)",
			leanZModReduceProof(e.Args[0], lhsVals, rhsVals, modulus),
			leanZModReduceProof(e.Args[1], lhsVals, rhsVals, modulus))
	case "-":
		return fmt.Sprintf("congrArg₂ (· - ·) (%s) (%s)",
			leanZModReduceProof(e.Args[0], lhsVals, rhsVals, modulus),
			leanZModReduceProof(e.Args[1], lhsVals, rhsVals, modulus))
	case "*":
		return fmt.Sprintf("congrArg₂ (· * ·) (%s) (%s)",
			leanZModReduceProof(e.Args[0], lhsVals, rhsVals, modulus),
			leanZModReduceProof(e.Args[1], lhsVals, rhsVals, modulus))
	case "pow":
		return fmt.Sprintf("congrArg (· ^ (%s : Int).toNat) (%s)",
			e.Args[1].Value.String(),
			leanZModReduceProof(e.Args[0], lhsVals, rhsVals, modulus))
	default:
		return "rfl"
	}
}

func renderIntObstructed(out *strings.Builder, r *obstructionResult, hasEmpty, needZModReduce bool) {
	bigM := big.NewInt(int64(r.Modulus))
	hasInert := len(r.InertVariables) > 0 && len(r.inertSlots) == len(r.Variables)
	emptySlot := -1
	if hasEmpty {
		for i, domain := range r.domains {
			if domain != nil && len(domain) == 0 {
				emptySlot = i
				break
			}
		}
	}
	needsDomainCheck := func(i int) bool {
		if r.domains[i] == nil {
			return false
		}
		if hasEmpty {
			return i == emptySlot
		}
		return !(hasInert && r.inertSlots[i])
	}

	needDvd := false
	needNotDvd := false
	for i := range r.Variables {
		if !needsDomainCheck(i) {
			continue
		}
		for _, d := range r.divisibleBy[i] {
			if new(big.Int).GCD(nil, nil, d, bigM).Int64() > 1 {
				needDvd = true
			}
		}
		for _, d := range r.notDivisibleBy[i] {
			if d.Cmp(bigM) <= 0 && int64(r.Modulus)%d.Int64() == 0 {
				needNotDvd = true
			}
		}
	}
	if needDvd {
		out.WriteString(dvdZModValLean)
	}
	if needNotDvd {
		out.WriteString(notDvdZModValLean)
	}

	var intBinders, intVars, zmodCasts, reducedValExprs, hypDecls, hypNames, activeFinArgs []string
	for i := range r.Variables {
		x := fmt.Sprintf("x%d", i+1)
		intBinders = append(intBinders, fmt.Sprintf("(%s : Int)", x))
		intVars = append(intVars, x)
		cast := fmt.Sprintf("(%s : ZMod %d)", x, r.Modulus)
		zmodCasts = append(zmodCasts, cast)
		isInert := hasInert && r.inertSlots[i]
		if isInert {
			reducedValExprs = append(reducedValExprs, "0")
		} else {
			reducedValExprs = append(reducedValExprs, fmt.Sprintf("(ZMod.val %s)", cast))
		}
		for j, d := range r.divisibleBy[i] {
			hn := fmt.Sprintf("hd%d_%d", i+1, j+1)
			hypDecls = append(hypDecls, fmt.Sprintf("((%s : Nat) : Int) ∣ %s", d.String(), x))
			hypNames = append(hypNames, hn)
		}
		for j, d := range r.notDivisibleBy[i] {
			hn := fmt.Sprintf("hnd%d_%d", i+1, j+1)
			hypDecls = append(hypDecls, fmt.Sprintf("¬ (((%s : Nat) : Int) ∣ %s)", d.String(), x))
			hypNames = append(hypNames, hn)
		}
	}

	// Emit one compact Fin m domain-membership helper per active (or empty-domain) constrained variable.
	var domainBuilders []string
	for i := range r.Variables {
		isInert := hasInert && r.inertSlots[i]
		if !needsDomainCheck(i) {
			if !hasEmpty && !isInert {
				cast := zmodCasts[i]
				activeFinArgs = append(activeFinArgs, fmt.Sprintf("⟨ZMod.val %s, ZMod.val_lt _⟩", cast))
			}
			continue
		}
		domain := r.domains[i]
		x := fmt.Sprintf("x%d", i+1)
		var conds, proofs []string
		for j, d := range r.divisibleBy[i] {
			g := new(big.Int).GCD(nil, nil, d, bigM).Int64()
			if g > 1 {
				qD := new(big.Int).Quo(d, big.NewInt(g))
				qM := int64(r.Modulus) / g
				conds = append(conds, fmt.Sprintf("r.val %% %d = 0", g))
				proofs = append(proofs, fmt.Sprintf(
					"dvd_zmod_val (d := %s) (m := %d) (g := %d) ⟨%s, rfl⟩ ⟨%d, rfl⟩ hd%d_%d",
					d.String(), r.Modulus, g, qD.String(), qM, i+1, j+1))
			}
		}
		for j, d := range r.notDivisibleBy[i] {
			if d.Cmp(bigM) <= 0 && int64(r.Modulus)%d.Int64() == 0 {
				dv := d.Int64()
				qM := int64(r.Modulus) / dv
				conds = append(conds, fmt.Sprintf("r.val %% %d ≠ 0", dv))
				proofs = append(proofs, fmt.Sprintf(
					"not_dvd_zmod_val (d := %d) (m := %d) ⟨%d, rfl⟩ hnd%d_%d",
					dv, r.Modulus, qM, i+1, j+1))
			}
		}
		helperName := fmt.Sprintf("domainCheck_%d", i+1)
		fmt.Fprintf(out, "private theorem %s : ∀ r : Fin %d, %s → r.val ∈ ([%s] : List Nat) := by\n  decide +kernel\n\n",
			helperName, r.Modulus, strings.Join(conds, " → "), intList(domain))
		argName := fmt.Sprintf("hdom%d", i+1)
		domainBuilders = append(domainBuilders, fmt.Sprintf(
			"  have %s : ZMod.val (%s : ZMod %d) ∈ ([%s] : List Nat) :=\n    %s ⟨ZMod.val (%s : ZMod %d), ZMod.val_lt _⟩ (%s)\n",
			argName, x, r.Modulus, intList(domain), helperName, x, r.Modulus, strings.Join(proofs, ") (")))
		if !hasEmpty {
			activeFinArgs = append(activeFinArgs, fmt.Sprintf("(ZMod.val %s)", zmodCasts[i]), argName)
		}
	}

	intExpr := leanIntExpression(r.expr, intVars)
	value := fmt.Sprintf("(%s %% (%d : Int))", intExpr, r.Modulus)
	var test string
	switch r.predicate {
	case "=":
		test = fmt.Sprintf("%s = %d", value, r.targets[0])
	case "!=":
		test = fmt.Sprintf("%s ≠ %d", value, r.targets[0])
	default:
		test = fmt.Sprintf("%s ∈ ([%s] : List Int)", value, intList(r.targets))
	}
	conclusion := "¬ (" + test + ")"
	prop := conclusion
	if len(hypDecls) > 0 {
		prop = strings.Join(append(hypDecls, conclusion), " → ")
	}
	fmt.Fprintf(out, "theorem ResidueCert.intObstructed : ∀ %s, %s := by\n", strings.Join(intBinders, " "), prop)
	fmt.Fprintf(out, "  intro %s", strings.Join(intVars, " "))
	if len(hypNames) > 0 {
		fmt.Fprintf(out, " %s", strings.Join(hypNames, " "))
	}
	out.WriteByte('\n')
	for _, b := range domainBuilders {
		out.WriteString(b)
	}
	if hasEmpty {
		fmt.Fprintf(out, "  simp at hdom%d\n", emptySlot+1)
		return
	}
	reducedExpr := leanExpression(r.expr, reducedValExprs, false)
	if intExpr != reducedExpr {
		fmt.Fprintf(out, "  have hmod : (%s %% (%d : Int)) = (%s %% (%d : Int)) := by\n", intExpr, r.Modulus, reducedExpr, r.Modulus)
		fmt.Fprintf(out, "    apply emod_eq_of_zmod_eq (m := %d)\n", r.Modulus)
		if simpArgs := zmodCastSimpArgs(r.expr, needZModReduce); len(simpArgs) > 0 {
			fmt.Fprintf(out, "    simp only [%s]\n", strings.Join(simpArgs, ", "))
		}
		if needZModReduce {
			fmt.Fprintf(out, "    exact zmodReduce %s\n", strings.Join(zmodCasts, " "))
		} else if len(zmodCastSimpArgs(r.expr, false)) == 0 {
			out.WriteString("    rfl\n")
		}
		out.WriteString("  rw [hmod]\n")
	}
	term := "finiteObstruction"
	if len(activeFinArgs) > 0 {
		term += " " + strings.Join(activeFinArgs, " ")
	}
	fmt.Fprintf(out, "  exact %s\n", term)
}

func zmodCastSimpArgs(e expression, includeZero bool) []string {
	var hasAdd, hasSub, hasMul, hasPow, hasVar bool
	var walk func(node expression)
	walk = func(node expression) {
		switch node.Op {
		case "+":
			hasAdd = true
		case "-":
			hasSub = true
		case "*":
			hasMul = true
		case "pow":
			hasPow = true
		case "var":
			hasVar = true
		}
		for _, arg := range node.Args {
			walk(arg)
		}
	}
	walk(e)
	var args []string
	if hasAdd {
		args = append(args, "Int.cast_add")
	}
	if hasSub {
		args = append(args, "Int.cast_sub")
	}
	if hasMul {
		args = append(args, "Int.cast_mul")
	}
	if hasPow {
		args = append(args, "Int.cast_pow")
	}
	if hasVar || includeZero {
		args = append(args, "Int.ofNat_eq_natCast", "Int.cast_natCast")
	}
	if includeZero {
		args = append(args, "Nat.cast_zero")
	}
	if hasVar {
		args = append(args, "ZMod.natCast_zmod_val")
	}
	return args
}

func leanIntExpression(e expression, vars []string) string {
	switch e.Op {
	case "const":
		return fmt.Sprintf("(%s : Int)", e.Value)
	case "var":
		return vars[e.slot]
	case "pow":
		return fmt.Sprintf("(%s ^ (%s : Int).toNat)", leanIntExpression(e.Args[0], vars), e.Args[1].Value.String())
	default:
		return fmt.Sprintf("(%s %s %s)",
			leanIntExpression(e.Args[0], vars), e.Op,
			leanIntExpression(e.Args[1], vars))
	}
}

func leanExact(out *strings.Builder, rewrite, term string) {
	if rewrite == "" {
		fmt.Fprintf(out, "  exact %s\n", term)
	} else {
		fmt.Fprintf(out, "  simpa only [%s] using %s\n", rewrite, term)
	}
}

func (r *obstructionResult) leanProperty(values []string, fast, witness, includeDomains bool) string {
	value := fmt.Sprintf("(%s %% (%d : Int))", leanExpression(r.expr, values, fast), r.Modulus)
	var test string
	switch r.predicate {
	case "=":
		test = fmt.Sprintf("%s = %d", value, r.targets[0])
	case "!=":
		test = fmt.Sprintf("%s ≠ %d", value, r.targets[0])
	default:
		test = fmt.Sprintf("%s ∈ ([%s] : List Int)", value, intList(r.targets))
	}
	if !includeDomains {
		return "¬ (" + test + ")"
	}
	var conditions []string
	for i, domain := range r.domains {
		if domain != nil {
			conditions = append(conditions, fmt.Sprintf("%s ∈ ([%s] : List Nat)", values[i], intList(domain)))
		}
	}
	if witness {
		return strings.Join(append(conditions, test), " ∧ ")
	}
	return strings.Join(append(conditions, "¬ ("+test+")"), " → ")
}

func usesPowmod(e expression) bool {
	if e.Op == "powmod" {
		return true
	}
	for _, arg := range e.Args {
		if usesPowmod(arg) {
			return true
		}
	}
	return false
}

func leanExpression(e expression, values []string, fast bool) string {
	switch e.Op {
	case "const":
		return fmt.Sprintf("(%s : Int)", e.Value)
	case "var":
		return "Int.ofNat " + values[e.slot]
	}
	a := leanExpression(e.Args[0], values, fast)
	b := leanExpression(e.Args[1], values, fast)
	switch e.Op {
	case "mod":
		return fmt.Sprintf("(%s %% %s)", a, b)
	case "pow":
		return fmt.Sprintf("(%s ^ (%s).toNat)", a, b)
	case "powmod":
		m := leanExpression(e.Args[2], values, fast)
		if fast {
			return fmt.Sprintf("(modPower (%s) (%s) (%s).toNat)", a, m, b)
		}
		return fmt.Sprintf("((%s ^ (%s).toNat) %% %s)", a, b, m)
	default:
		return fmt.Sprintf("(%s %s %s)", a, e.Op, b)
	}
}

func renderPower(out *strings.Builder, r *powerResult, name string) {
	fmt.Fprintf(out, `private abbrev base : Int := %s

private structure Row where
  candidate : Nat
  exponent : Nat
  modulus : Int
  residue : Int
  target : Int
  factor : Nat

`, r.Base)
	const groupSize = 128
	var groups []string
	for group := range slices.Chunk(r.Checked, groupSize) {
		groupName := fmt.Sprintf("group%d", len(groups))
		groups = append(groups, groupName)
		fmt.Fprintf(out, "private def %s : List Row := [\n", groupName)
		for i, check := range group {
			if i != 0 {
				out.WriteString(",\n")
			}
			fmt.Fprintf(out, "  ⟨%s, %s, %s, %s, %s, %d⟩", check.Candidate, check.Exponent, check.Modulus, check.Residue, check.Target, check.Factor)
		}
		out.WriteString("\n]\n\n")
	}
	fmt.Fprintf(out, "private def groups : List (List Row) := [%s]\n", strings.Join(groups, ", "))
	out.WriteString(`
private def rows : List Row := groups.flatten

private theorem fromGroups {p : Row → Prop}
    (checked : ∀ group ∈ groups, ∀ r ∈ group, p r) :
    ∀ r ∈ rows, p r := by
  intro r hr
  obtain ⟨group, hg, hm⟩ := List.mem_flatten.mp hr
  exact checked group hg r hm

private theorem computed : ∀ r ∈ rows,
    modPower base r.modulus r.exponent = r.residue ∧
    r.residue % r.modulus = r.residue ∧ r.target % r.modulus = r.target := by
  apply fromGroups
  unfold groups
  decide +kernel

theorem ResidueCert.powerResidues (r : Row) (hr : r ∈ rows) :
    base ^ r.exponent ≡ r.residue [ZMOD r.modulus] := by
  change base ^ r.exponent % r.modulus = r.residue % r.modulus
  rw [← modPower_eq, (computed r hr).1, (computed r hr).2.1]

private def Hit (r : Row) : Prop := base ^ r.exponent ≡ r.target [ZMOD r.modulus]

private theorem hit_iff (r : Row) (hr : r ∈ rows) : Hit r ↔ r.residue = r.target := by
  change (base ^ r.exponent % r.modulus = r.target % r.modulus) ↔ _
  rw [← modPower_eq, (computed r hr).1, (computed r hr).2.2]

`)
	fmt.Fprintf(out, "theorem ResidueCert.candidateLift : ∀ r ∈ rows, (Int.ofNat r.candidate) ^ (%d : Nat) = r.modulus := by\n  apply fromGroups\n  unfold groups\n  decide +kernel\n\n", r.Lift)
	switch r.Filter {
	case "primes":
		out.WriteString(`private theorem primeScreen : ∀ r ∈ rows,
    2 ≤ r.candidate ∧
    ∀ d : Fin (r.candidate.sqrt + 1), 2 ≤ d.val → r.candidate % d.val ≠ 0 := by
  apply fromGroups
  unfold groups
  decide +kernel

theorem ResidueCert.candidatePrimes : ∀ r ∈ rows, Nat.Prime r.candidate := by
  intro r hr
  obtain ⟨h, test⟩ := primeScreen r hr
  refine Nat.prime_def_le_sqrt.mpr ⟨h, fun d hd hle divides => ?_⟩
  exact test ⟨d, Nat.lt_succ_of_le hle⟩ hd (Nat.mod_eq_zero_of_dvd divides)

`)
	case "composites":
		out.WriteString(`theorem ResidueCert.candidateFactors : ∀ r ∈ rows,
    1 < r.factor ∧ r.factor < r.candidate ∧ r.factor ∣ r.candidate := by
  apply fromGroups
  unfold groups
  decide +kernel

`)
	}
	if len(r.Hits) > 0 {
		fmt.Fprintf(out, `theorem %s : ∃ r ∈ rows, Hit r := by
  let i : Fin rows.length := ⟨%d, by decide +kernel⟩
  have hm := List.get_mem rows i
  exact ⟨rows.get i, hm, (hit_iff _ hm).2 (by decide +kernel)⟩
`, name, r.Hits[0])
	} else {
		fmt.Fprintf(out, `theorem %s : ¬ (∃ r ∈ rows, Hit r) := by
  rintro ⟨r, hm, hh⟩
  have noHits : ∀ q ∈ rows, q.residue ≠ q.target := by
    apply fromGroups
    unfold groups
    decide +kernel
  exact noHits r hm ((hit_iff r hm).1 hh)
`, name)
	}
}
