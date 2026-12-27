package main

import (
	"fmt"
	"math/big"
	"strings"
)

func leanRat(r *big.Rat) string {
	if r.IsInt() {
		if r.Sign() < 0 {
			return fmt.Sprintf("(%s : ℚ)", r.Num().String())
		}
		return fmt.Sprintf("(%s : ℚ)", r.Num().String())
	}
	if r.Sign() < 0 {
		return fmt.Sprintf("((%s : ℚ) / (%s : ℚ))", r.Num().String(), r.Denom().String())
	}
	return fmt.Sprintf("((%s : ℚ) / (%s : ℚ))", r.Num().String(), r.Denom().String())
}

func leanLinComb(coeffs []*big.Rat) string {
	var parts []string
	for j, c := range coeffs {
		if c.Sign() == 0 {
			continue
		}
		parts = append(parts, fmt.Sprintf("%s * x %d", leanRat(c), j))
	}
	if len(parts) == 0 {
		return "(0 : ℚ)"
	}
	return strings.Join(parts, " + ")
}

// EmitLean renders an Init optimality proof or a Mathlib Farkas proof.
// An empty result signals rejection by the optimality emitter.
// It uses only standard axioms ([propext, Classical.choice, Quot.sound]), zero sorry,
// and zero native_decide.
func (vc *VerifiedCert) EmitLean() string {
	if vc.Primal != nil {
		return vc.optimalLean()
	}
	var b strings.Builder
	b.WriteString("import Mathlib\n\n")
	fmt.Fprintf(&b, "namespace %s\n\n", vc.Spec.Namespace)
	fmt.Fprintf(&b, "theorem %s (x : Fin %d → ℚ)\n", vc.Spec.Theorem, vc.Spec.NumVars)
	if vc.Spec.NonnegVars {
		b.WriteString("    (hx : ∀ j, (0 : ℚ) ≤ x j)\n")
	}
	for i, c := range vc.Spec.Constraints {
		origCoeffs := make([]*big.Rat, vc.Spec.NumVars)
		for j, s := range c.Coeffs {
			r, _ := parseStrictRat(s)
			origCoeffs[j] = r
		}
		origRHS, _ := parseStrictRat(c.RHS)
		op := "≤"
		switch c.Kind {
		case "ge":
			op = "≥"
		case "eq":
			op = "="
		}
		fmt.Fprintf(&b, "    (h%d : %s %s %s)\n", i, leanLinComb(origCoeffs), op, leanRat(origRHS))
	}
	if vc.Spec.Mode == "infeasible" {
		b.WriteString("    : False := by\n")
	} else {
		op := "≤"
		if vc.Spec.Sense == "lb" {
			op = "≥"
		}
		fmt.Fprintf(&b, "    : %s %s %s := by\n", leanLinComb(vc.Objective), op, leanRat(vc.BoundRat))
	}

	// Emit normalized non-negative scaled inequalities for active rows.
	first := true
	for i, row := range vc.Rows {
		if row.Y.Sign() == 0 {
			continue
		}
		lhs := leanLinComb(row.Coeffs)
		rhs := leanRat(row.RHS)
		fmt.Fprintf(&b, "  have hs%d : %s * (%s) ≤ %s * %s := by\n",
			i, leanRat(row.Y), lhs, leanRat(row.Y), rhs)
		fmt.Fprintf(&b, "    have hy%d : (0 : ℚ) ≤ %s := by norm_num\n", i, leanRat(row.Y))
		fmt.Fprintf(&b, "    have hr%d : %s ≤ %s := by linarith [h%d]\n", i, lhs, rhs, i)
		fmt.Fprintf(&b, "    exact mul_le_mul_of_nonneg_left hr%d hy%d\n", i, i)
		if first {
			fmt.Fprintf(&b, "  have hsum : %s * (%s) ≤ %s * %s := hs%d\n",
				leanRat(row.Y), lhs, leanRat(row.Y), rhs, i)
			first = false
		} else {
			fmt.Fprintf(&b, "  have hsum := add_le_add hsum hs%d\n", i)
		}
	}

	// Collect per-variable non-negativity witnesses if needed.
	if vc.Spec.NonnegVars {
		for j := 0; j < vc.Spec.NumVars; j++ {
			if vc.Spec.Mode == "infeasible" {
				if vc.CombCoeff[j].Sign() > 0 {
					fmt.Fprintf(&b, "  have hx%d : (0 : ℚ) ≤ x %d := hx %d\n", j, j, j)
				}
			} else if vc.Spec.Sense == "ub" {
				if vc.CombCoeff[j].Cmp(vc.Objective[j]) > 0 {
					fmt.Fprintf(&b, "  have hx%d : (0 : ℚ) ≤ x %d := hx %d\n", j, j, j)
				}
			} else {
				negC := negRat(vc.CombCoeff[j])
				if negC.Cmp(vc.Objective[j]) < 0 {
					fmt.Fprintf(&b, "  have hx%d : (0 : ℚ) ≤ x %d := hx %d\n", j, j, j)
				}
			}
		}
	}

	// Close using exact rational arithmetic; linarith handles the combined linear inequality cleanly.
	b.WriteString("  have hcomb : ")
	b.WriteString(leanLinComb(vc.CombCoeff))
	fmt.Fprintf(&b, " ≤ %s := by\n", leanRat(vc.CombRHS))
	b.WriteString("    linarith [hsum]\n")

	if vc.Spec.Mode == "infeasible" {
		if vc.Spec.NonnegVars {
			var extras []string
			for j := 0; j < vc.Spec.NumVars; j++ {
				if vc.CombCoeff[j].Sign() > 0 {
					extras = append(extras, fmt.Sprintf("mul_nonneg (show (0 : ℚ) ≤ %s by norm_num) hx%d", leanRat(vc.CombCoeff[j]), j))
				}
			}
			if len(extras) > 0 {
				fmt.Fprintf(&b, "  linarith [hcomb, %s]\n", strings.Join(extras, ", "))
			} else {
				b.WriteString("  linarith [hcomb]\n")
			}
		} else {
			b.WriteString("  linarith [hcomb]\n")
		}
	} else if vc.Spec.Sense == "ub" {
		if vc.Spec.NonnegVars {
			var extras []string
			for j := 0; j < vc.Spec.NumVars; j++ {
				diff := new(big.Rat).Sub(vc.CombCoeff[j], vc.Objective[j])
				if diff.Sign() > 0 {
					extras = append(extras, fmt.Sprintf("mul_nonneg (show (0 : ℚ) ≤ %s by norm_num) hx%d", leanRat(diff), j))
				}
			}
			if len(extras) > 0 {
				fmt.Fprintf(&b, "  linarith [hcomb, %s]\n", strings.Join(extras, ", "))
			} else {
				b.WriteString("  linarith [hcomb]\n")
			}
		} else {
			b.WriteString("  linarith [hcomb]\n")
		}
	} else {
		if vc.Spec.NonnegVars {
			var extras []string
			for j := 0; j < vc.Spec.NumVars; j++ {
				diff := new(big.Rat).Sub(vc.Objective[j], negRat(vc.CombCoeff[j]))
				if diff.Sign() > 0 {
					extras = append(extras, fmt.Sprintf("mul_nonneg (show (0 : ℚ) ≤ %s by norm_num) hx%d", leanRat(diff), j))
				}
			}
			if len(extras) > 0 {
				fmt.Fprintf(&b, "  linarith [hcomb, %s]\n", strings.Join(extras, ", "))
			} else {
				b.WriteString("  linarith [hcomb]\n")
			}
		} else {
			b.WriteString("  linarith [hcomb]\n")
		}
	}

	fmt.Fprintf(&b, "\nend %s\n", vc.Spec.Namespace)
	return b.String()
}
