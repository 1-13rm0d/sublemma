package main

import (
	"fmt"
	"math/big"
	"strconv"
	"strings"
)

type leanEmitter struct {
	out  strings.Builder
	next int
	b    *budget
}

func (l *leanEmitter) write(format string, args ...any) {
	fmt.Fprintf(&l.out, format, args...)
	if l.out.Len() > 8<<20 {
		budgetExceeded("Lean output exceeds 8 MiB")
	}
}

func (l *leanEmitter) fresh() string {
	l.next++
	return fmt.Sprintf("ea%d", l.next)
}

func leanRat(q *big.Rat) string {
	return leanRational(q.RatString())
}

func leanRational(text string) string {
	return "(" + text + " : ℚ)"
}

func matrixType(rows, cols int) string {
	return fmt.Sprintf("Matrix (Fin %d) (Fin %d) ℚ", rows, cols)
}

func matrixLiteral(a matrix) string {
	rows := make([]string, len(a))
	for i, row := range a {
		cells := make([]string, len(row))
		for j, x := range row {
			cells[j] = leanRat(x)
		}
		rows[i] = strings.Join(cells, ", ")
	}
	return "!![" + strings.Join(rows, "; ") + "]"
}

func (l *leanEmitter) matrixDef(a matrix) string {
	name := l.fresh()
	l.write("private def %s : %s :=\n  %s\n", name, matrixType(len(a), a.cols()), matrixLiteral(a))
	return name
}

func finVector(items []string) string { return "![" + strings.Join(items, ", ") + "]" }

const matrixSimp = "Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, " +
	"Matrix.transpose_apply, Matrix.one_apply, Matrix.zero_apply, Matrix.submatrix_apply, " +
	"Matrix.trace, Matrix.diag, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, smul_eq_mul"

func (l *leanEmitter) matrixProof() {
	l.write("  ext i j\n  fin_cases i <;> fin_cases j <;> decide +kernel\n")
}

// The vector theorem states the actual witness properties and is also used to
// derive the determinant equation for singular square matrices.
func (l *leanEmitter) kernel(name, a string, v []*big.Rat) string {
	vector := l.fresh()
	items := make([]string, len(v))
	nonzero := 0
	for i, x := range v {
		items[i] = leanRat(x)
		if x.Sign() != 0 {
			nonzero = i
		}
	}
	l.write("private def %s : Fin %d → ℚ := %s\n", vector, len(v), finVector(items))
	l.write("theorem %s : %s ≠ 0 ∧ Matrix.mulVec %s %s = 0 := by\n", name, vector, a, vector)
	l.write("  constructor\n  · intro h\n    let i : Fin %d := %d\n", len(v), nonzero)
	l.write("    have hn : %s i ≠ (0 : Fin %d → ℚ) i := by decide +kernel\n    exact hn (congrFun h i)\n", vector, len(v))
	l.write("  · funext i\n    fin_cases i <;> norm_num [%s, %s, %s]\n",
		a, vector, matrixSimp)
	return vector
}

func (l *leanEmitter) singularDet(name, a string, kernel []*big.Rat) {
	witness := l.fresh()
	vector := l.kernel(witness, a, kernel)
	l.write("theorem %s : Matrix.det %s = 0 :=\n", name, a)
	l.write("  Matrix.exists_mulVec_eq_zero_iff.mp ⟨%s, %s.1, %s.2⟩\n", vector, witness, witness)
}

func (l *leanEmitter) detProof(name, a string, entries matrix, det string) {
	n := len(entries)
	if det == "0" {
		l.singularDet(name, a, eliminate(entries, nil, l.b).kernel(n, l.b))
		return
	}
	if n <= 3 {
		lemma := []string{"Matrix.det_fin_one", "Matrix.det_fin_two", "Matrix.det_fin_three"}[n-1]
		l.write("theorem %s : Matrix.det %s = %s := by\n  norm_num [%s, %s]\n", name, a, leanRational(det), a, lemma)
		return
	}
	l.pluProof(name, a, entries, det)
}

// Lean checks P A = L U pointwise, then uses determinant multiplicativity and
// triangular diagonal products. Permutation signs come from the actual swaps.
func (l *leanEmitter) pluProof(name, a string, entries matrix, det string) {
	n := len(entries)
	e := gaussian(entries, nil, true, l.b)
	if len(e.pivots) != n {
		executionError("determinant and PLU rank disagree")
	}
	lower, upper := l.matrixDef(e.lower), l.matrixDef(e.a)
	perm := l.fresh()
	swaps := []string{"1"}
	for i, p := range e.pivots {
		if p.SwapWith != i {
			swaps = append(swaps, fmt.Sprintf("Equiv.swap %d %d", i, p.SwapWith))
		}
	}
	l.write("private def %s : Equiv.Perm (Fin %d) := %s\n", perm, n, strings.Join(swaps, " * "))
	l.write("theorem %s : Matrix.det %s = %s := by\n", name, a, leanRational(det))
	l.write("  have hl : %s.IsLowerTriangular := by\n", lower)
	l.write("    intro i j\n    fin_cases i <;> fin_cases j <;> decide +kernel\n")
	l.write("  have hu : %s.IsUpperTriangular := by\n", upper)
	l.write("    intro i j\n    fin_cases i <;> fin_cases j <;> decide +kernel\n")
	l.write("  have he : %s.submatrix %s id = %s * %s := by\n", a, perm, lower, upper)
	l.write("    ext i j\n    fin_cases i <;> fin_cases j <;> decide +kernel\n")
	l.write("  have hd := congrArg Matrix.det he\n")
	l.write("  rw [Matrix.det_permute, Matrix.det_mul, Matrix.det_of_isLowerTriangular _ hl, Matrix.det_of_isUpperTriangular hu] at hd\n")
	l.write("  norm_num [%s, %s, %s, Equiv.Perm.sign_swap', Fin.ext_iff, Fin.prod_univ_succ] at hd\n", perm, lower, upper)
	l.write("  linarith only [hd]\n")
}

func (l *leanEmitter) expr(e *expr, named map[string]string) (source, literal, proof string) {
	switch e.op {
	case "matrix":
		return named[e.name], named[e.name], ""
	case "scalar":
		lit := leanRat(e.value.scalar)
		return lit, lit, ""
	}
	sub := make([]string, len(e.args))
	values := make([]string, len(e.args))
	var proofs []string
	for i, child := range e.args {
		var h string
		sub[i], values[i], h = l.expr(child, named)
		if h != "" {
			proofs = append(proofs, h)
		}
	}
	source, proof = l.fresh(), l.fresh()
	typ := "ℚ"
	if e.shape.rows != 0 {
		typ = matrixType(e.shape.rows, e.shape.cols)
	}
	l.write("private noncomputable def %s : %s := %s\n", source, typ, leanOperation(e, sub))
	if e.value.scalar != nil {
		literal = leanRat(e.value.scalar)
	} else {
		literal = l.matrixDef(e.value.matrix)
	}
	var detLemma, powLemma string
	if e.op == "det" {
		detLemma = l.fresh()
		l.detProof(detLemma, values[0], e.args[0].value.matrix, e.value.scalar.RatString())
	}
	if e.op == "pow" && e.shape.rows != 0 {
		powLemma = l.matrixPower(values[0], e.args[0].value.matrix, e.exponent, literal)
	}
	l.write("private theorem %s : %s = %s := by\n  unfold %s\n", proof, source, literal, source)
	if len(proofs) != 0 {
		l.write("  rewrite [%s]\n", strings.Join(proofs, ", "))
	}
	switch {
	case detLemma != "":
		l.write("  exact %s\n", detLemma)
	case powLemma != "":
		l.write("  exact %s\n", powLemma)
	case e.op == "inv":
		l.write("  apply Matrix.inv_eq_right_inv\n")
		l.matrixProof()
	case e.shape.rows != 0:
		l.matrixProof()
	case e.op == "trace":
		l.write("  norm_num [%s, %s]\n", values[0], matrixSimp)
	default:
		l.write("  norm_num\n")
	}
	return source, literal, proof
}

func leanOperation(e *expr, args []string) string {
	x := args[0]
	switch e.op {
	case "+", "-", "*":
		return fmt.Sprintf("(%s %s %s)", x, e.op, args[1])
	case "scale":
		return fmt.Sprintf("(%s • %s)", x, args[1])
	case "pow":
		return fmt.Sprintf("(%s ^ %d)", x, e.exponent)
	case "inv":
		return "(" + x + "⁻¹)"
	default:
		return "(Matrix." + e.op + " " + x + ")"
	}
}

func (l *leanEmitter) matrixPower(name string, a matrix, exponent int, target string) string {
	if exponent == 0 {
		h := l.fresh()
		l.write("private theorem %s : %s ^ 0 = %s := by\n  rw [pow_zero]\n", h, name, target)
		l.matrixProof()
		return h
	}
	if exponent == 1 {
		h := l.fresh()
		l.write("private theorem %s : %s ^ 1 = %s := by\n  rw [pow_one]\n", h, name, target)
		l.matrixProof()
		return h
	}
	k := exponent / 2
	if exponent%2 != 0 {
		k = exponent - 1
	}
	half := power(a, identity(len(a)), k, func(x, y matrix) matrix { return multiply(x, y, l.b) })
	value := l.matrixDef(half)
	h := l.matrixPower(name, a, k, value)
	out := l.fresh()
	l.write("private theorem %s : %s ^ %d = %s := by\n", out, name, exponent, target)
	if exponent%2 == 0 {
		l.write("  change %s ^ (%d + %d) = %s\n  rw [pow_add, %s]\n", name, k, k, target, h)
		l.matrixProof()
	} else {
		l.write("  rw [pow_succ, %s]\n", h)
		l.matrixProof()
	}
	return out
}

func (l *leanEmitter) matrixIdentity(s *spec, r *result, name string) {
	named := map[string]string{}
	for _, key := range keys(s.matrices) {
		named[key] = l.matrixDef(s.matrices[key])
	}
	left, lv, lp := l.expr(s.lhs, named)
	right, rv, rp := l.expr(s.rhs, named)
	symbol := s.relation
	if symbol == "!=" {
		symbol = "≠"
	} else if symbol == "<=" {
		symbol = "≤"
	}
	claim := fmt.Sprintf("(%s %s %s)", left, symbol, right)
	if r.Status == "refuted" {
		claim = "¬ " + claim
	}
	l.write("theorem %s : %s := by\n", name, claim)
	var rewrites []string
	for _, h := range []string{lp, rp} {
		if h != "" {
			rewrites = append(rewrites, h)
		}
	}
	if len(rewrites) != 0 {
		l.write("  rewrite [%s]\n", strings.Join(rewrites, ", "))
	}
	if s.lhs.shape.rows == 0 {
		l.write("  norm_num\n")
	} else if r.DifferenceAt == nil {
		if symbol == "≠" {
			l.write("  intro h\n  apply h\n")
		}
		l.matrixProof()
	} else {
		i, j := r.DifferenceAt[0], r.DifferenceAt[1]
		l.write("  intro h\n  let i : Fin %d := %d\n  let j : Fin %d := %d\n",
			s.lhs.shape.rows, i, s.lhs.shape.cols, j)
		l.write("  have hn : %s i j ≠ %s i j := by decide +kernel\n  exact hn (congrFun (congrFun h i) j)\n", lv, rv)
	}
}

func leanPolynomial(terms []term, vars []string) string {
	items := make([]string, 0, len(terms)+1)
	for _, t := range terms {
		item := leanRat(t.coeff)
		for j, p := range t.powers {
			if p != 0 {
				item += fmt.Sprintf(" * %s ^ %d", vars[j], p)
			}
		}
		items = append(items, "("+item+")")
	}
	if len(items) == 0 {
		return "(0 : ℚ)"
	}
	return strings.Join(items, " + ")
}

func (l *leanEmitter) polyIdentity(s *spec, r *result, name string) {
	var vars []string
	for i := range s.vars {
		vars = append(vars, fmt.Sprintf("x%d", i))
	}
	claim := leanPolynomial(s.p, vars) + " = " + leanPolynomial(s.q, vars)
	if r.Status == "equal" {
		binders := ""
		if len(vars) != 0 {
			binders = " (" + strings.Join(vars, " ") + " : ℚ)"
		}
		l.write("theorem %s%s : %s := by\n  ring\n", name, binders, claim)
		return
	}
	if len(vars) != 0 {
		claim = "∀ (" + strings.Join(vars, " ") + " : ℚ), " + claim
	}
	l.write("theorem %s : ¬ (%s) := by\n  intro h\n", name, claim)
	if len(vars) != 0 {
		l.write("  have hw := h")
		for _, x := range *r.Point {
			l.write(" %s", leanRational(strconv.Itoa(x)))
		}
		l.write("\n  norm_num at hw\n")
	} else {
		l.write("  norm_num at h\n")
	}
}

func renderLean(s *spec, r *result) string {
	l := leanEmitter{b: &s.b}
	name := "exact_algebra"
	l.write("-- exact-algebra %s, spec SHA-256 %s\n", s.mode, r.SpecSHA256)
	l.write("import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv\nimport Mathlib.LinearAlgebra.Matrix.Block\n")
	l.write("import Mathlib.LinearAlgebra.Matrix.Notation\nimport Mathlib.LinearAlgebra.Matrix.Trace\n")
	l.write("import Mathlib.Tactic.FinCases\nimport Mathlib.Tactic.NormNum\nimport Mathlib.Tactic.Ring\nimport Mathlib.Tactic.Linarith\n\n")
	l.write("set_option maxHeartbeats 4000000\nset_option maxRecDepth 4096\nset_option autoImplicit false\n\n")
	switch s.mode {
	case "det":
		a := l.matrixDef(s.a)
		if r.kernel != nil {
			l.singularDet(name, a, r.kernel)
		} else {
			l.detProof(name, a, s.a, r.Determinant)
		}
	case "nullvec":
		a := l.matrixDef(s.a)
		if r.kernel != nil {
			l.kernel(name, a, r.kernel)
		} else {
			rows := l.fresh()
			items := make([]string, len(r.Minor.Rows))
			for i, row := range r.Minor.Rows {
				items[i] = strconv.Itoa(row)
			}
			l.write("private def %s : Fin %d → Fin %d := %s\n", rows, len(items), len(s.a), finVector(items))
			minor := l.matrixDef(r.minor)
			det := l.fresh()
			l.detProof(det, minor, r.minor, r.Minor.Determinant)
			l.write("theorem %s : (%s.submatrix %s id).det ≠ 0 := by\n", name, a, rows)
			l.write("  have h : %s.submatrix %s id = %s := by\n", a, rows, minor)
			l.write("    ext i j\n    fin_cases i <;> fin_cases j <;> decide +kernel\n")
			l.write("  rw [h, %s]\n  norm_num\n", det)
		}
	case "matrix_identity":
		l.matrixIdentity(s, r, name)
	case "poly_identity":
		l.polyIdentity(s, r, name)
	default:
		invalid("Lean output is unsupported for mode %q", s.mode)
	}
	return l.out.String()
}
