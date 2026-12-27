package main

import (
	"fmt"
	"math/big"
	"strings"

	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
)

func resolveTheoremName(s *Spec) string {
	if s.TheoremName != "" {
		return s.TheoremName
	}
	switch s.Mode {
	case "parseval":
		return "fourier_parseval_certificate"
	case "convolution":
		return "fourier_convolution_certificate"
	case "cap_bound":
		return "fourier_cap_bound_certificate"
	default:
		return "fourier_certificate"
	}
}

func renderLean(s *Spec, r Report) (string, error) {
	if r.Status != statusVerified {
		return "", fmt.Errorf("refusing to emit Lean certificate for non-verified status %q", r.Status)
	}
	thmName := resolveTheoremName(s)
	var out strings.Builder
	fmt.Fprintf(&out, "-- Fourier certificate for %s\n", safefile.SanitizeField(s.ID))
	fmt.Fprintf(&out, "-- Mode: %s | Group: %s (order %d, exponent %d) | Spec SHA-256: %s\n",
		s.Mode, s.Group.Kind, s.Group.Order, s.Group.Exponent, r.SpecSHA256)
	out.WriteString("-- Standalone Lean 4 core proof (standard axioms only; no native_decide, no #eval, no sorry, no axiom).\n\n")

	switch s.Mode {
	case "parseval":
		if err := renderLeanParseval(&out, s, r, thmName); err != nil {
			return "", err
		}
	case "convolution":
		if err := renderLeanConvolution(&out, s, r, thmName); err != nil {
			return "", err
		}
	case "cap_bound":
		if err := renderLeanCapBound(&out, s, r, thmName); err != nil {
			return "", err
		}
	default:
		return "", fmt.Errorf("unsupported mode %q for Lean emission", s.Mode)
	}
	return out.String(), nil
}

func formatBigIntList(vals []*big.Int) string {
	parts := make([]string, len(vals))
	for i, v := range vals {
		parts[i] = v.String()
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func renderCycloKernel(out *strings.Builder, cf *CycloField) {
	d := cf.Phi
	phiCoeffs := make([]*big.Int, d)
	for i := 0; i < d; i++ {
		phiCoeffs[i] = cf.Poly[i]
	}

	// Precompute exact conjugate basis [conj(1), conj(zeta_m), ..., conj(zeta_m^{d-1})] in Z[zeta_m].
	conjBasis := make([]string, d)
	one := big.NewInt(1)
	for k := 0; k < d; k++ {
		invK := (cf.Order - k) % cf.Order
		ints, _ := clearDenomInt(cf.Powers[invK], one)
		conjBasis[k] = formatBigIntList(ints)
	}

	fmt.Fprintf(out, "private def cycloDegree : Nat := %d\n", d)
	fmt.Fprintf(out, "private def cycloPolyTail : List Int := %s\n", formatBigIntList(phiCoeffs))
	fmt.Fprintf(out, "private def cycloConjBasis : List (List Int) := [%s]\n\n", strings.Join(conjBasis, ", "))

	out.WriteString(`private def cZero : List Int := List.replicate cycloDegree 0

private def cFromInt (k : Int) : List Int :=
  match cycloDegree with
  | 0 => []
  | d + 1 => k :: List.replicate d 0

private def cAdd : List Int → List Int → List Int
  | x :: xs, y :: ys => (x + y) :: cAdd xs ys
  | _, _ => []

private def cSub : List Int → List Int → List Int
  | x :: xs, y :: ys => (x - y) :: cSub xs ys
  | _, _ => []

private def cScale (k : Int) (a : List Int) : List Int :=
  a.map (fun x => k * x)

private def cMulX (a : List Int) : List Int :=
  let lead := a.getLastD 0
  let shifted := 0 :: a.dropLast
  cSub shifted (cScale lead cycloPolyTail)

private def cMulAux : List Int → List Int → List Int → List Int
  | [], _, acc => acc
  | c :: rest, powB, acc => cMulAux rest (cMulX powB) (cAdd acc (cScale c powB))

private def cMul (a b : List Int) : List Int :=
  cMulAux a b cZero

private def cConjAux : List Int → List (List Int) → List Int → List Int
  | c :: cs, b :: bs, acc => cConjAux cs bs (cAdd acc (cScale c b))
  | _, _, acc => acc

private def cConj (a : List Int) : List Int :=
  cConjAux a cycloConjBasis cZero

private def cNormSq (a : List Int) : List Int :=
  cMul a (cConj a)

private def sumFin (n : Nat) (f : Fin n → List Int) : List Int :=
  (List.finRange n).foldl (fun acc i => cAdd acc (f i)) cZero

`)
}

func renderMatrixAndVectors(out *strings.Builder, cf *CycloField, mat [][]Cyclo, dMat *big.Int) error {
	n := len(mat)
	rowStrs := make([]string, n)
	for i := 0; i < n; i++ {
		colStrs := make([]string, n)
		for j := 0; j < n; j++ {
			ints, err := clearDenomInt(mat[i][j], dMat)
			if err != nil {
				return err
			}
			colStrs[j] = formatBigIntList(ints)
		}
		rowStrs[i] = "#[" + strings.Join(colStrs, ", ") + "]"
	}
	fmt.Fprintf(out, "private def groupOrder : Nat := %d\n", n)
	fmt.Fprintf(out, "private def matScale : Int := %s\n", dMat.String())
	fmt.Fprintf(out, "private def charMatrixData : Array (Array (List Int)) :=\n  #[%s]\n\n", strings.Join(rowStrs, ",\n    "))
	out.WriteString(`private def charMat (i j : Fin groupOrder) : List Int :=
  (charMatrixData.getD i.val #[]).getD j.val cZero

private theorem char_row_orthogonality :
    ∀ i j : Fin groupOrder,
      sumFin groupOrder (fun g => cMul (charMat i g) (cConj (charMat j g))) =
        if i = j then cFromInt ((groupOrder : Int) * matScale * matScale) else cZero := by
  decide

private theorem char_col_orthogonality :
    ∀ g h : Fin groupOrder,
      sumFin groupOrder (fun chi => cMul (charMat chi g) (cConj (charMat chi h))) =
        if g = h then cFromInt ((groupOrder : Int) * matScale * matScale) else cZero := by
  decide

`)
	return nil
}

func renderVectorDef(out *strings.Builder, name string, vals []Cyclo, scale *big.Int) error {
	items := make([]string, len(vals))
	for i, v := range vals {
		ints, err := clearDenomInt(v, scale)
		if err != nil {
			return err
		}
		items[i] = formatBigIntList(ints)
	}
	fmt.Fprintf(out, "private def %sData : Array (List Int) := #[%s]\n", name, strings.Join(items, ", "))
	fmt.Fprintf(out, "private def %s (i : Fin groupOrder) : List Int := %sData.getD i.val cZero\n\n", name, name)
	return nil
}

func renderCosetLean(out *strings.Builder, s *Spec, r Report, dFn *big.Int) error {
	if len(s.CosetCharacter) == 0 {
		return nil
	}
	m := s.Group.Exponent
	fibers := make([]string, m)
	for t := 0; t < m; t++ {
		ints, err := clearDenomInt(r.cosetFibers[t], dFn)
		if err != nil {
			return err
		}
		fibers[t] = formatBigIntList(ints)
	}
	pows := make([]string, m)
	one := big.NewInt(1)
	for t := 0; t < m; t++ {
		ints, err := clearDenomInt(s.Field.Powers[t], one)
		if err != nil {
			return err
		}
		pows[t] = formatBigIntList(ints)
	}
	fmt.Fprintf(out, "private def cosetExponent : Nat := %d\n", m)
	fmt.Fprintf(out, "private def cosetFiberData : Array (List Int) := #[%s]\n", strings.Join(fibers, ", "))
	fmt.Fprintf(out, "private def cosetFiber (t : Fin cosetExponent) : List Int := cosetFiberData.getD t.val cZero\n")
	fmt.Fprintf(out, "private def zetaPowData : Array (List Int) := #[%s]\n", strings.Join(pows, ", "))
	fmt.Fprintf(out, "private def zetaPow (t : Fin cosetExponent) : List Int := zetaPowData.getD t.val cZero\n\n")
	fmt.Fprintf(out, `private theorem coset_restriction :
    sumFin cosetExponent (fun t => cosetFiber t) = dftVal ⟨0, by decide⟩ ∧
    sumFin cosetExponent (fun t => cMul (cosetFiber t) (cConj (zetaPow t))) = dftVal ⟨%d, by decide⟩ := by
  decide

`, r.cosetIdx)
	return nil
}

func renderLeanParseval(out *strings.Builder, s *Spec, r Report, thmName string) error {
	renderCycloKernel(out, s.Field)
	dMat := lcmDenomMatrix(r.charMat)
	dFn := lcmDenomSlice(s.Function)
	dHat := new(big.Int).Mul(dMat, dFn)

	if err := renderMatrixAndVectors(out, s.Field, r.charMat, dMat); err != nil {
		return err
	}
	fmt.Fprintf(out, "private def fnScale : Int := %s\n", dFn.String())
	if err := renderVectorDef(out, "fnVal", s.Function, dFn); err != nil {
		return err
	}
	if err := renderVectorDef(out, "expectedFHat", r.fHat, dHat); err != nil {
		return err
	}

	out.WriteString(`private def dftVal (chi : Fin groupOrder) : List Int :=
  sumFin groupOrder (fun g => cMul (fnVal g) (cConj (charMat chi g)))

private theorem scale_pos : 0 < matScale ∧ 0 < fnScale := by decide

private theorem dft_verified : ∀ chi : Fin groupOrder, dftVal chi = expectedFHat chi := by
  decide

private theorem parseval_identity :
    sumFin groupOrder (fun chi => cNormSq (dftVal chi)) =
      cScale ((groupOrder : Int) * matScale * matScale)
        (sumFin groupOrder (fun g => cNormSq (fnVal g))) := by
  decide

private theorem fourier_inversion :
    ∀ g : Fin groupOrder,
      sumFin groupOrder (fun chi => cMul (dftVal chi) (charMat chi g)) =
        cScale ((groupOrder : Int) * matScale * matScale) (fnVal g) := by
  decide

`)

	if err := renderCosetLean(out, s, r, dFn); err != nil {
		return err
	}

	if len(s.CosetCharacter) > 0 {
		fmt.Fprintf(out, `theorem %s :
    (0 < matScale ∧ 0 < fnScale) ∧
    (∀ i j : Fin groupOrder,
      sumFin groupOrder (fun g => cMul (charMat i g) (cConj (charMat j g))) =
        if i = j then cFromInt ((groupOrder : Int) * matScale * matScale) else cZero) ∧
    (∀ g h : Fin groupOrder,
      sumFin groupOrder (fun chi => cMul (charMat chi g) (cConj (charMat chi h))) =
        if g = h then cFromInt ((groupOrder : Int) * matScale * matScale) else cZero) ∧
    (sumFin groupOrder (fun chi => cNormSq (dftVal chi)) =
      cScale ((groupOrder : Int) * matScale * matScale)
        (sumFin groupOrder (fun g => cNormSq (fnVal g)))) ∧
    (∀ g : Fin groupOrder,
      sumFin groupOrder (fun chi => cMul (dftVal chi) (charMat chi g)) =
        cScale ((groupOrder : Int) * matScale * matScale) (fnVal g)) ∧
    (sumFin cosetExponent (fun t => cosetFiber t) = dftVal ⟨0, by decide⟩ ∧
      sumFin cosetExponent (fun t => cMul (cosetFiber t) (cConj (zetaPow t))) = dftVal ⟨%d, by decide⟩) :=
  ⟨scale_pos, char_row_orthogonality, char_col_orthogonality, parseval_identity, fourier_inversion, coset_restriction⟩
`, thmName, r.cosetIdx)
	} else {
		fmt.Fprintf(out, `theorem %s :
    (0 < matScale ∧ 0 < fnScale) ∧
    (∀ i j : Fin groupOrder,
      sumFin groupOrder (fun g => cMul (charMat i g) (cConj (charMat j g))) =
        if i = j then cFromInt ((groupOrder : Int) * matScale * matScale) else cZero) ∧
    (∀ g h : Fin groupOrder,
      sumFin groupOrder (fun chi => cMul (charMat chi g) (cConj (charMat chi h))) =
        if g = h then cFromInt ((groupOrder : Int) * matScale * matScale) else cZero) ∧
    (sumFin groupOrder (fun chi => cNormSq (dftVal chi)) =
      cScale ((groupOrder : Int) * matScale * matScale)
        (sumFin groupOrder (fun g => cNormSq (fnVal g)))) ∧
    (∀ g : Fin groupOrder,
      sumFin groupOrder (fun chi => cMul (dftVal chi) (charMat chi g)) =
        cScale ((groupOrder : Int) * matScale * matScale) (fnVal g)) :=
  ⟨scale_pos, char_row_orthogonality, char_col_orthogonality, parseval_identity, fourier_inversion⟩
`, thmName)
	}
	return nil
}

func renderLeanConvolution(out *strings.Builder, s *Spec, r Report, thmName string) error {
	renderCycloKernel(out, s.Field)
	dMat := lcmDenomMatrix(r.charMat)
	dF := lcmDenomSlice(s.Function)
	dG := lcmDenomSlice(s.FunctionG)
	dConv := new(big.Int).Mul(dF, dG)

	if err := renderMatrixAndVectors(out, s.Field, r.charMat, dMat); err != nil {
		return err
	}
	fmt.Fprintf(out, "private def fnScale : Int := %s\n", dF.String())
	fmt.Fprintf(out, "private def fnGScale : Int := %s\n", dG.String())
	if err := renderVectorDef(out, "fnVal", s.Function, dF); err != nil {
		return err
	}
	if err := renderVectorDef(out, "fnGVal", s.FunctionG, dG); err != nil {
		return err
	}
	if err := renderVectorDef(out, "convExpected", r.conv, dConv); err != nil {
		return err
	}

	// Emit group subtraction index table for exact convolution definition in Lean.
	n := s.Group.Order
	subRows := make([]string, n)
	for g := 0; g < n; g++ {
		cols := make([]string, n)
		for x := 0; x < n; x++ {
			cols[x] = fmt.Sprintf("%d", s.Group.SubIdx(g, x))
		}
		subRows[g] = "#[" + strings.Join(cols, ", ") + "]"
	}
	fmt.Fprintf(out, "private def groupSubTable : Array (Array Nat) :=\n  #[%s]\n\n", strings.Join(subRows, ",\n    "))
	out.WriteString(`private def groupSub (g x : Fin groupOrder) : Fin groupOrder :=
  let idx := (groupSubTable.getD g.val #[]).getD x.val 0
  if h : idx < groupOrder then ⟨idx, h⟩ else ⟨0, by decide⟩

private def convVal (g : Fin groupOrder) : List Int :=
  sumFin groupOrder (fun x => cMul (fnVal x) (fnGVal (groupSub g x)))

private def dftVal (chi : Fin groupOrder) : List Int :=
  sumFin groupOrder (fun g => cMul (fnVal g) (cConj (charMat chi g)))

private def dftGVal (chi : Fin groupOrder) : List Int :=
  sumFin groupOrder (fun g => cMul (fnGVal g) (cConj (charMat chi g)))

private def dftConvVal (chi : Fin groupOrder) : List Int :=
  sumFin groupOrder (fun g => cMul (convVal g) (cConj (charMat chi g)))

private theorem scale_pos : 0 < matScale ∧ 0 < fnScale ∧ 0 < fnGScale := by decide

private theorem conv_verified : ∀ g : Fin groupOrder, convVal g = convExpected g := by
  decide

private theorem convolution_theorem :
    ∀ chi : Fin groupOrder, dftConvVal chi = cMul (dftVal chi) (dftGVal chi) := by
  decide

private theorem parseval_conv :
    sumFin groupOrder (fun chi => cNormSq (dftConvVal chi)) =
      cScale ((groupOrder : Int) * matScale * matScale)
        (sumFin groupOrder (fun g => cNormSq (convVal g))) := by
  decide

private theorem fourier_inversion_conv :
    ∀ g : Fin groupOrder,
      sumFin groupOrder (fun chi => cMul (dftConvVal chi) (charMat chi g)) =
        cScale ((groupOrder : Int) * matScale * matScale) (convVal g) := by
  decide

`)

	if err := renderCosetLean(out, s, r, dF); err != nil {
		return err
	}

	if len(s.CosetCharacter) > 0 {
		fmt.Fprintf(out, `theorem %s :
    (0 < matScale ∧ 0 < fnScale ∧ 0 < fnGScale) ∧
    (∀ chi : Fin groupOrder, dftConvVal chi = cMul (dftVal chi) (dftGVal chi)) ∧
    (sumFin groupOrder (fun chi => cNormSq (dftConvVal chi)) =
      cScale ((groupOrder : Int) * matScale * matScale)
        (sumFin groupOrder (fun g => cNormSq (convVal g)))) ∧
    (∀ g : Fin groupOrder,
      sumFin groupOrder (fun chi => cMul (dftConvVal chi) (charMat chi g)) =
        cScale ((groupOrder : Int) * matScale * matScale) (convVal g)) ∧
    (sumFin cosetExponent (fun t => cosetFiber t) = dftVal ⟨0, by decide⟩ ∧
      sumFin cosetExponent (fun t => cMul (cosetFiber t) (cConj (zetaPow t))) = dftVal ⟨%d, by decide⟩) :=
  ⟨scale_pos, convolution_theorem, parseval_conv, fourier_inversion_conv, coset_restriction⟩
`, thmName, r.cosetIdx)
	} else {
		fmt.Fprintf(out, `theorem %s :
    (0 < matScale ∧ 0 < fnScale ∧ 0 < fnGScale) ∧
    (∀ chi : Fin groupOrder, dftConvVal chi = cMul (dftVal chi) (dftGVal chi)) ∧
    (sumFin groupOrder (fun chi => cNormSq (dftConvVal chi)) =
      cScale ((groupOrder : Int) * matScale * matScale)
        (sumFin groupOrder (fun g => cNormSq (convVal g)))) ∧
    (∀ g : Fin groupOrder,
      sumFin groupOrder (fun chi => cMul (dftConvVal chi) (charMat chi g)) =
        cScale ((groupOrder : Int) * matScale * matScale) (convVal g)) :=
  ⟨scale_pos, convolution_theorem, parseval_conv, fourier_inversion_conv⟩
`, thmName)
	}
	return nil
}

func renderLeanCapBound(out *strings.Builder, s *Spec, r Report, thmName string) error {
	if s.Group.Dim == 1 {
		fmt.Fprintf(out, `private def IsCapSetF3_1 (A : Fin 3 → Bool) : Prop :=
  ¬ (A ⟨0, by decide⟩ = true ∧ A ⟨1, by decide⟩ = true ∧ A ⟨2, by decide⟩ = true)

private def capSizeF3_1 (A : Fin 3 → Bool) : Nat :=
  (if A ⟨0, by decide⟩ then 1 else 0) +
  (if A ⟨1, by decide⟩ then 1 else 0) +
  (if A ⟨2, by decide⟩ then 1 else 0)

theorem %s : ∀ (A : Fin 3 → Bool), IsCapSetF3_1 A → capSizeF3_1 A ≤ %d := by
  intro A h
  unfold IsCapSetF3_1 at h
  unfold capSizeF3_1
  cases hA0 : A ⟨0, by decide⟩ <;> cases hA1 : A ⟨1, by decide⟩ <;> cases hA2 : A ⟨2, by decide⟩ <;>
    simp_all <;> omega
`, thmName, s.ClaimedBound)
		return nil
	}

	// Dim == 2: Full unconditional Z[zeta_3] Meshulam Parseval / fiber-count proof in F_3^2.
	out.WriteString(`-- Exact cyclotomic ring Z[zeta_3] = Z[w] / (w^2 + w + 1)
structure Z3 where
  a : Int
  b : Int
deriving DecidableEq, Repr

namespace Z3

def zero : Z3 := ⟨0, 0⟩
def one : Z3 := ⟨1, 0⟩

def add (x y : Z3) : Z3 := ⟨x.a + y.a, x.b + y.b⟩

def mul (x y : Z3) : Z3 :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩

def conj (x : Z3) : Z3 := ⟨x.a - x.b, -x.b⟩

def scale (k : Int) (x : Z3) : Z3 := ⟨k * x.a, k * x.b⟩

def normSq (x : Z3) : Int := x.a * x.a - x.a * x.b + x.b * x.b

theorem add_zero (x : Z3) : add x zero = x := by
  cases x; simp [add, zero]

theorem zero_add (x : Z3) : add zero x = x := by
  cases x; simp [add, zero]

theorem add_comm (x y : Z3) : add x y = add y x := by
  cases x; cases y; simp [add]; constructor <;> omega

theorem add_assoc (x y z : Z3) : add (add x y) z = add x (add y z) := by
  cases x; cases y; cases z; simp [add]; constructor <;> omega

theorem conj_add (x y : Z3) : conj (add x y) = add (conj x) (conj y) := by
  cases x; cases y; simp [conj, add]; constructor <;> omega

theorem conj_scale (k : Int) (x : Z3) : conj (scale k x) = scale k (conj x) := by
  cases x; simp [conj, scale, Int.mul_sub, Int.mul_neg]

theorem mul_zero (x : Z3) : mul x zero = zero := by
  cases x; simp [mul, zero]

theorem zero_mul (x : Z3) : mul zero x = zero := by
  cases x; simp [mul, zero]

theorem mul_add (x y z : Z3) : mul x (add y z) = add (mul x y) (mul x z) := by
  cases x; cases y; cases z
  simp only [mul, add, Int.mul_add]
  congr 1 <;> omega

theorem add_mul (x y z : Z3) : mul (add x y) z = add (mul x z) (mul y z) := by
  cases x; cases y; cases z
  simp only [mul, add, Int.add_mul]
  congr 1 <;> omega

theorem scale_add (k : Int) (x y : Z3) : scale k (add x y) = add (scale k x) (scale k y) := by
  cases x; cases y; simp [scale, add, Int.mul_add]

theorem scale_zero (k : Int) : scale k zero = zero := by
  simp [scale, zero]

theorem mul_scale_left (k : Int) (x y : Z3) : mul (scale k x) y = scale k (mul x y) := by
  cases x; cases y
  simp only [mul, scale, Int.mul_sub, Int.mul_add, Int.mul_assoc]

theorem mul_scale_right (k : Int) (x y : Z3) : mul x (scale k y) = scale k (mul x y) := by
  cases x; cases y
  simp only [mul, scale, Int.mul_sub, Int.mul_add]
  congr 1
  · rw [Int.mul_left_comm, Int.mul_left_comm _ k]
  · rw [Int.mul_left_comm, Int.mul_left_comm _ k, Int.mul_left_comm _ k]

theorem mul_conj_eq (x : Z3) : mul x (conj x) = ⟨normSq x, 0⟩ := by
  cases x with
  | mk a b =>
    simp only [mul, conj, normSq, Int.mul_sub, Int.mul_neg]
    congr 1
    · omega
    · rw [Int.mul_comm b a]; omega

end Z3

private def sumN (n : Nat) (f : Nat → Z3) : Z3 :=
  match n with
  | 0 => Z3.zero
  | k + 1 => Z3.add (sumN k f) (f k)

private def sumNInt (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | k + 1 => sumNInt k f + f k

private theorem sumN_congr (n : Nat) (u v : Nat → Z3) (h : ∀ i, i < n → u i = v i) :
    sumN n u = sumN n v := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumN]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private theorem sumN_add (n : Nat) (u v : Nat → Z3) :
    sumN n (fun i => Z3.add (u i) (v i)) = Z3.add (sumN n u) (sumN n v) := by
  induction n with
  | zero => simp [sumN, Z3.zero_add]
  | succ k ih =>
    simp only [sumN, ih]
    rw [Z3.add_assoc, Z3.add_assoc]
    congr 1
    rw [← Z3.add_assoc, Z3.add_comm (sumN k v) (u k), Z3.add_assoc]

private theorem sumN_swap (m n : Nat) (M : Nat → Nat → Z3) :
    sumN m (fun i => sumN n (fun j => M i j)) = sumN n (fun j => sumN m (fun i => M i j)) := by
  induction m with
  | zero =>
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [sumN] at ih ⊢
      rw [← ih, Z3.add_zero]
  | succ k ih =>
    simp only [sumN, ih]
    rw [← sumN_add]

private theorem sumN_mul_left (n : Nat) (x : Z3) (f : Nat → Z3) :
    Z3.mul x (sumN n f) = sumN n (fun i => Z3.mul x (f i)) := by
  induction n with
  | zero => simp [sumN, Z3.mul_zero]
  | succ k ih => simp [sumN, Z3.mul_add, ih]

private theorem sumN_mul_right (n : Nat) (f : Nat → Z3) (y : Z3) :
    Z3.mul (sumN n f) y = sumN n (fun i => Z3.mul (f i) y) := by
  induction n with
  | zero => simp [sumN, Z3.zero_mul]
  | succ k ih => simp [sumN, Z3.add_mul, ih]

private theorem sumN_conj (n : Nat) (f : Nat → Z3) :
    Z3.conj (sumN n f) = sumN n (fun i => Z3.conj (f i)) := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumN, Z3.conj_add, ih]

private theorem sumN_scale (n : Nat) (s : Int) (f : Nat → Z3) :
    Z3.scale s (sumN n f) = sumN n (fun i => Z3.scale s (f i)) := by
  induction n with
  | zero => simp [sumN, Z3.scale_zero]
  | succ k ih => simp [sumN, Z3.scale_add, ih]

private theorem sumN_ite_eq (n i : Nat) (hi : i < n) (v : Z3) :
    sumN n (fun j => if i = j then v else Z3.zero) = v := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumN]
    by_cases h : i = k
    · subst h
      have hzero : sumN i (fun j => if i = j then v else Z3.zero) = Z3.zero := by
        clear hi
        suffices ∀ m, m ≤ i → sumN m (fun j => if i = j then v else Z3.zero) = Z3.zero from this i (Nat.le_refl _)
        intro m hm
        induction m with
        | zero => rfl
        | succ r ihr =>
          have hne : i ≠ r := by omega
          simp [sumN, hne, ihr (by omega), Z3.zero_add]
      simp [hzero, Z3.zero_add]
    · simp [h, ih (by omega), Z3.add_zero]

private theorem sumN_normSq_a (n : Nat) (v : Nat → Z3) :
    (sumN n (fun i => Z3.mul (v i) (Z3.conj (v i)))).a = sumNInt n (fun i => Z3.normSq (v i)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumN, sumNInt, Z3.add]
    rw [ih, Z3.mul_conj_eq]

private theorem sumN_scale_one_a (n : Nat) (f : Nat → Int) :
    (sumN n (fun g => Z3.scale (f g) (Z3.scale (f g) ⟨9, 0⟩))).a = 9 * sumNInt n (fun g => f g * f g) := by
  induction n with
  | zero => simp [sumN, sumNInt, Z3.zero]
  | succ k ih =>
    simp only [sumN, sumNInt, Z3.add]
    rw [ih, Int.mul_add]
    simp only [Z3.scale]
    have hmul : f k * (f k * 9) = 9 * (f k * f k) := by
      rw [Int.mul_comm (f k) 9, ← Int.mul_assoc, Int.mul_comm (f k) 9, Int.mul_assoc]
    omega

-- Characters of F_3^2 (index i encodes (i / 3, i % 3))
private def chiF3_2 (c g : Nat) : Z3 :=
  match ((c / 3) * (g / 3) + (c % 3) * (g % 3)) % 3 with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | _ => ⟨-1, -1⟩

private theorem char_row_orthogonality_f3_2 :
    ∀ c1 c2 : Fin 9,
      sumN 9 (fun g => Z3.mul (chiF3_2 c1.val g) (Z3.conj (chiF3_2 c2.val g))) =
        if c1 = c2 then ⟨9, 0⟩ else Z3.zero := by
  decide

private theorem char_col_orthogonality_f3_2 :
    ∀ g h : Fin 9,
      sumN 9 (fun c => Z3.mul (Z3.conj (chiF3_2 c g.val)) (chiF3_2 c h.val)) =
        if g.val = h.val then ⟨9, 0⟩ else Z3.zero := by
  decide

private def fHatF3_2 (f : Nat → Int) (c : Nat) : Z3 :=
  sumN 9 (fun g => Z3.scale (f g) (Z3.conj (chiF3_2 c g)))

private theorem parseval_f3_2 (f : Nat → Int) :
    sumNInt 9 (fun c => Z3.normSq (fHatF3_2 f c)) = 9 * sumNInt 9 (fun g => f g * f g) := by
  have hmain :
      sumN 9 (fun c => Z3.mul (fHatF3_2 f c) (Z3.conj (fHatF3_2 f c))) =
        sumN 9 (fun g => Z3.scale (f g) (Z3.scale (f g) ⟨9, 0⟩)) := by
    have h1 :
        sumN 9 (fun c => Z3.mul (fHatF3_2 f c) (Z3.conj (fHatF3_2 f c))) =
          sumN 9 (fun c => sumN 9 (fun g => sumN 9 (fun h =>
            Z3.scale (f g) (Z3.scale (f h) (Z3.mul (Z3.conj (chiF3_2 c g)) (chiF3_2 c h)))))) := by
      congr 1; funext c
      simp only [fHatF3_2, sumN_conj, sumN_mul_right]
      congr 1; funext g
      rw [sumN_mul_left]
      congr 1; funext h
      rw [Z3.conj_scale, Z3.mul_scale_left, Z3.mul_scale_right]
      have hcc : Z3.conj (Z3.conj (chiF3_2 c h)) = chiF3_2 c h := by
        cases chiF3_2 c h; simp only [Z3.conj]; congr 1 <;> omega
      rw [hcc]
    rw [h1, sumN_swap]
    apply sumN_congr
    intro g hg
    rw [sumN_swap]
    have h2 :
        sumN 9 (fun h => sumN 9 (fun c =>
          Z3.scale (f g) (Z3.scale (f h) (Z3.mul (Z3.conj (chiF3_2 c g)) (chiF3_2 c h))))) =
        sumN 9 (fun h =>
          Z3.scale (f g) (Z3.scale (f h) (sumN 9 (fun c => Z3.mul (Z3.conj (chiF3_2 c g)) (chiF3_2 c h))))) := by
      apply sumN_congr
      intro h _
      rw [← sumN_scale, ← sumN_scale]
    rw [h2]
    have hrew :
        sumN 9 (fun h =>
          Z3.scale (f g) (Z3.scale (f h) (sumN 9 (fun c => Z3.mul (Z3.conj (chiF3_2 c g)) (chiF3_2 c h))))) =
        sumN 9 (fun h => if g = h then Z3.scale (f g) (Z3.scale (f g) ⟨9, 0⟩) else Z3.zero) := by
      apply sumN_congr
      intro h hh
      have hcol := char_col_orthogonality_f3_2 ⟨g, hg⟩ ⟨h, hh⟩
      dsimp only at hcol
      rw [hcol]
      by_cases hgh : g = h
      · subst hgh; simp
      · simp [hgh, Z3.scale_zero]
    rw [hrew, sumN_ite_eq 9 g hg]
  have ha := congrArg Z3.a hmain
  rw [sumN_normSq_a, sumN_scale_one_a] at ha
  exact ha

-- Cap set definition in F_3^2: no affine line of 3 points is contained in A
private def indBool (A : Fin 9 → Bool) (i : Nat) : Int :=
  if h : i < 9 then (if A ⟨i, h⟩ then 1 else 0) else 0

private def bNat (b : Bool) : Nat := if b then 1 else 0

private def lineSum (A : Fin 9 → Bool) (p q r : Fin 9) : Nat :=
  bNat (A p) + bNat (A q) + bNat (A r)

private def noLine (A : Fin 9 → Bool) (p q r : Fin 9) : Prop :=
  ¬ (A p = true ∧ A q = true ∧ A r = true)

def IsCapSetF3_2 (A : Fin 9 → Bool) : Prop :=
  -- Direction (0,1)
  noLine A ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨6, by decide⟩ ∧
  noLine A ⟨1, by decide⟩ ⟨4, by decide⟩ ⟨7, by decide⟩ ∧
  noLine A ⟨2, by decide⟩ ⟨5, by decide⟩ ⟨8, by decide⟩ ∧
  -- Direction (1,0)
  noLine A ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ∧
  noLine A ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩ ∧
  noLine A ⟨6, by decide⟩ ⟨7, by decide⟩ ⟨8, by decide⟩ ∧
  -- Direction (1,1)
  noLine A ⟨0, by decide⟩ ⟨5, by decide⟩ ⟨7, by decide⟩ ∧
  noLine A ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨8, by decide⟩ ∧
  noLine A ⟨2, by decide⟩ ⟨4, by decide⟩ ⟨6, by decide⟩ ∧
  -- Direction (1,2)
  noLine A ⟨0, by decide⟩ ⟨4, by decide⟩ ⟨8, by decide⟩ ∧
  noLine A ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨7, by decide⟩ ∧
  noLine A ⟨1, by decide⟩ ⟨5, by decide⟩ ⟨6, by decide⟩

def capSizeF3_2 (A : Fin 9 → Bool) : Nat :=
  bNat (A ⟨0, by decide⟩) + bNat (A ⟨1, by decide⟩) + bNat (A ⟨2, by decide⟩) +
  bNat (A ⟨3, by decide⟩) + bNat (A ⟨4, by decide⟩) + bNat (A ⟨5, by decide⟩) +
  bNat (A ⟨6, by decide⟩) + bNat (A ⟨7, by decide⟩) + bNat (A ⟨8, by decide⟩)

private theorem line_le_two (A : Fin 9 → Bool) (p q r : Fin 9) (h : noLine A p q r) :
    lineSum A p q r ≤ 2 := by
  unfold noLine at h
  unfold lineSum bNat
  cases hp : A p <;> cases hq : A q <;> cases hr : A r <;> simp_all

private theorem normSq_fiber_five :
    ∀ n0 n1 n2 : Fin 3, n0.val + n1.val + n2.val = 5 →
      Z3.normSq ⟨(n0.val : Int) - n1.val, (n2.val : Int) - n1.val⟩ = 1 := by
  decide

private theorem normSq_fiber_five_neg :
    ∀ n0 n1 n2 : Fin 3, n0.val + n1.val + n2.val = 5 →
      Z3.normSq ⟨(n0.val : Int) - n2.val, (n1.val : Int) - n2.val⟩ = 1 := by
  decide

private theorem normSq_fiber_six :
    ∀ n0 n1 n2 : Fin 3, n0.val + n1.val + n2.val = 6 →
      Z3.normSq ⟨(n0.val : Int) - n1.val, (n2.val : Int) - n1.val⟩ = 0 := by
  decide

private theorem normSq_fiber_six_neg :
    ∀ n0 n1 n2 : Fin 3, n0.val + n1.val + n2.val = 6 →
      Z3.normSq ⟨(n0.val : Int) - n2.val, (n1.val : Int) - n2.val⟩ = 0 := by
  decide

private theorem indBool_eq_bNat (A : Fin 9 → Bool) (i : Nat) (hi : i < 9) :
    indBool A i = (bNat (A ⟨i, hi⟩) : Int) := by
  simp only [indBool, hi, dite_true, bNat]
  cases A ⟨i, hi⟩ <;> rfl

private theorem indBool_sq (A : Fin 9 → Bool) (i : Nat) (hi : i < 9) :
    indBool A i * indBool A i = (bNat (A ⟨i, hi⟩) : Int) := by
  rw [indBool_eq_bNat A i hi]
  cases A ⟨i, hi⟩ <;> rfl

private theorem cap_bound_f3_2_core (A : Fin 9 → Bool) (hcap : IsCapSetF3_2 A) :
    capSizeF3_2 A ≤ 4 := by
  rcases hcap with ⟨h01_0, h01_1, h01_2, h10_0, h10_1, h10_2, h11_0, h11_1, h11_2, h12_0, h12_1, h12_2⟩
  -- Line fiber upper bounds (each line has at most 2 points)
  have d01_0 : lineSum A ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨6, by decide⟩ ≤ 2 := line_le_two A _ _ _ h01_0
  have d01_1 : lineSum A ⟨1, by decide⟩ ⟨4, by decide⟩ ⟨7, by decide⟩ ≤ 2 := line_le_two A _ _ _ h01_1
  have d01_2 : lineSum A ⟨2, by decide⟩ ⟨5, by decide⟩ ⟨8, by decide⟩ ≤ 2 := line_le_two A _ _ _ h01_2
  have d10_0 : lineSum A ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ≤ 2 := line_le_two A _ _ _ h10_0
  have d10_1 : lineSum A ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩ ≤ 2 := line_le_two A _ _ _ h10_1
  have d10_2 : lineSum A ⟨6, by decide⟩ ⟨7, by decide⟩ ⟨8, by decide⟩ ≤ 2 := line_le_two A _ _ _ h10_2
  have d11_0 : lineSum A ⟨0, by decide⟩ ⟨5, by decide⟩ ⟨7, by decide⟩ ≤ 2 := line_le_two A _ _ _ h11_0
  have d11_1 : lineSum A ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨8, by decide⟩ ≤ 2 := line_le_two A _ _ _ h11_1
  have d11_2 : lineSum A ⟨2, by decide⟩ ⟨4, by decide⟩ ⟨6, by decide⟩ ≤ 2 := line_le_two A _ _ _ h11_2
  have d12_0 : lineSum A ⟨0, by decide⟩ ⟨4, by decide⟩ ⟨8, by decide⟩ ≤ 2 := line_le_two A _ _ _ h12_0
  have d12_1 : lineSum A ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨7, by decide⟩ ≤ 2 := line_le_two A _ _ _ h12_1
  have d12_2 : lineSum A ⟨1, by decide⟩ ⟨5, by decide⟩ ⟨6, by decide⟩ ≤ 2 := line_le_two A _ _ _ h12_2

  -- Fiber sums equal capSizeF3_2 A
  have s01 : lineSum A ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨6, by decide⟩ +
             lineSum A ⟨1, by decide⟩ ⟨4, by decide⟩ ⟨7, by decide⟩ +
             lineSum A ⟨2, by decide⟩ ⟨5, by decide⟩ ⟨8, by decide⟩ = capSizeF3_2 A := by
    simp only [lineSum, capSizeF3_2]; omega
  have s10 : lineSum A ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ +
             lineSum A ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩ +
             lineSum A ⟨6, by decide⟩ ⟨7, by decide⟩ ⟨8, by decide⟩ = capSizeF3_2 A := by
    simp only [lineSum, capSizeF3_2]; omega
  have s11 : lineSum A ⟨0, by decide⟩ ⟨5, by decide⟩ ⟨7, by decide⟩ +
             lineSum A ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨8, by decide⟩ +
             lineSum A ⟨2, by decide⟩ ⟨4, by decide⟩ ⟨6, by decide⟩ = capSizeF3_2 A := by
    simp only [lineSum, capSizeF3_2]; omega
  have s12 : lineSum A ⟨0, by decide⟩ ⟨4, by decide⟩ ⟨8, by decide⟩ +
             lineSum A ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨7, by decide⟩ +
             lineSum A ⟨1, by decide⟩ ⟨5, by decide⟩ ⟨6, by decide⟩ = capSizeF3_2 A := by
    simp only [lineSum, capSizeF3_2]; omega

  -- Immediate pigeonhole bound: capSizeF3_2 A <= 6
  have hle6 : capSizeF3_2 A ≤ 6 := by omega

  -- Express each Fourier coefficient fHatF3_2 (indBool A) c in terms of fiber counts
  have hi0 := indBool_eq_bNat A 0 (by decide)
  have hi1 := indBool_eq_bNat A 1 (by decide)
  have hi2 := indBool_eq_bNat A 2 (by decide)
  have hi3 := indBool_eq_bNat A 3 (by decide)
  have hi4 := indBool_eq_bNat A 4 (by decide)
  have hi5 := indBool_eq_bNat A 5 (by decide)
  have hi6 := indBool_eq_bNat A 6 (by decide)
  have hi7 := indBool_eq_bNat A 7 (by decide)
  have hi8 := indBool_eq_bNat A 8 (by decide)
  have hf0 : fHatF3_2 (indBool A) 0 = ⟨(capSizeF3_2 A : Int), 0⟩ := by
    simp [fHatF3_2, sumN, chiF3_2, Z3.add, Z3.scale, Z3.conj, Z3.zero,
      hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, capSizeF3_2]
  have hf1 : fHatF3_2 (indBool A) 1 =
      ⟨(lineSum A ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨6, by decide⟩ : Int) -
        lineSum A ⟨1, by decide⟩ ⟨4, by decide⟩ ⟨7, by decide⟩,
       (lineSum A ⟨2, by decide⟩ ⟨5, by decide⟩ ⟨8, by decide⟩ : Int) -
        lineSum A ⟨1, by decide⟩ ⟨4, by decide⟩ ⟨7, by decide⟩⟩ := by
    simp [fHatF3_2, sumN, chiF3_2, Z3.add, Z3.scale, Z3.conj, Z3.zero,
      hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, lineSum]
    constructor <;> omega
  have hf2 : fHatF3_2 (indBool A) 2 =
      ⟨(lineSum A ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨6, by decide⟩ : Int) -
        lineSum A ⟨2, by decide⟩ ⟨5, by decide⟩ ⟨8, by decide⟩,
       (lineSum A ⟨1, by decide⟩ ⟨4, by decide⟩ ⟨7, by decide⟩ : Int) -
        lineSum A ⟨2, by decide⟩ ⟨5, by decide⟩ ⟨8, by decide⟩⟩ := by
    simp [fHatF3_2, sumN, chiF3_2, Z3.add, Z3.scale, Z3.conj, Z3.zero,
      hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, lineSum]
    constructor <;> omega
  have hf3 : fHatF3_2 (indBool A) 3 =
      ⟨(lineSum A ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ : Int) -
        lineSum A ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩,
       (lineSum A ⟨6, by decide⟩ ⟨7, by decide⟩ ⟨8, by decide⟩ : Int) -
        lineSum A ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩⟩ := by
    simp [fHatF3_2, sumN, chiF3_2, Z3.add, Z3.scale, Z3.conj, Z3.zero,
      hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, lineSum]
    constructor <;> omega
  have hf6 : fHatF3_2 (indBool A) 6 =
      ⟨(lineSum A ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ : Int) -
        lineSum A ⟨6, by decide⟩ ⟨7, by decide⟩ ⟨8, by decide⟩,
       (lineSum A ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩ : Int) -
        lineSum A ⟨6, by decide⟩ ⟨7, by decide⟩ ⟨8, by decide⟩⟩ := by
    simp [fHatF3_2, sumN, chiF3_2, Z3.add, Z3.scale, Z3.conj, Z3.zero,
      hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, lineSum]
    constructor <;> omega
  have hf4 : fHatF3_2 (indBool A) 4 =
      ⟨(lineSum A ⟨0, by decide⟩ ⟨5, by decide⟩ ⟨7, by decide⟩ : Int) -
        lineSum A ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨8, by decide⟩,
       (lineSum A ⟨2, by decide⟩ ⟨4, by decide⟩ ⟨6, by decide⟩ : Int) -
        lineSum A ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨8, by decide⟩⟩ := by
    simp [fHatF3_2, sumN, chiF3_2, Z3.add, Z3.scale, Z3.conj, Z3.zero,
      hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, lineSum]
    constructor <;> omega
  have hf8 : fHatF3_2 (indBool A) 8 =
      ⟨(lineSum A ⟨0, by decide⟩ ⟨5, by decide⟩ ⟨7, by decide⟩ : Int) -
        lineSum A ⟨2, by decide⟩ ⟨4, by decide⟩ ⟨6, by decide⟩,
       (lineSum A ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨8, by decide⟩ : Int) -
        lineSum A ⟨2, by decide⟩ ⟨4, by decide⟩ ⟨6, by decide⟩⟩ := by
    simp [fHatF3_2, sumN, chiF3_2, Z3.add, Z3.scale, Z3.conj, Z3.zero,
      hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, lineSum]
    constructor <;> omega
  have hf5 : fHatF3_2 (indBool A) 5 =
      ⟨(lineSum A ⟨0, by decide⟩ ⟨4, by decide⟩ ⟨8, by decide⟩ : Int) -
        lineSum A ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨7, by decide⟩,
       (lineSum A ⟨1, by decide⟩ ⟨5, by decide⟩ ⟨6, by decide⟩ : Int) -
        lineSum A ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨7, by decide⟩⟩ := by
    simp [fHatF3_2, sumN, chiF3_2, Z3.add, Z3.scale, Z3.conj, Z3.zero,
      hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, lineSum]
    constructor <;> omega
  have hf7 : fHatF3_2 (indBool A) 7 =
      ⟨(lineSum A ⟨0, by decide⟩ ⟨4, by decide⟩ ⟨8, by decide⟩ : Int) -
        lineSum A ⟨1, by decide⟩ ⟨5, by decide⟩ ⟨6, by decide⟩,
       (lineSum A ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨7, by decide⟩ : Int) -
        lineSum A ⟨1, by decide⟩ ⟨5, by decide⟩ ⟨6, by decide⟩⟩ := by
    simp [fHatF3_2, sumN, chiF3_2, Z3.add, Z3.scale, Z3.conj, Z3.zero,
      hi0, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, lineSum]
    constructor <;> omega

  -- Exact Parseval equation for indBool A
  have hparseval := parseval_f3_2 (indBool A)
  have hsq0 := indBool_sq A 0 (by decide)
  have hsq1 := indBool_sq A 1 (by decide)
  have hsq2 := indBool_sq A 2 (by decide)
  have hsq3 := indBool_sq A 3 (by decide)
  have hsq4 := indBool_sq A 4 (by decide)
  have hsq5 := indBool_sq A 5 (by decide)
  have hsq6 := indBool_sq A 6 (by decide)
  have hsq7 := indBool_sq A 7 (by decide)
  have hsq8 := indBool_sq A 8 (by decide)
  have hrhs : sumNInt 9 (fun g => indBool A g * indBool A g) = (capSizeF3_2 A : Int) := by
    simp only [sumNInt, hsq0, hsq1, hsq2, hsq3, hsq4, hsq5, hsq6, hsq7, hsq8, capSizeF3_2]
    omega
  rw [hrhs] at hparseval

  -- Rule out capSizeF3_2 A = 5 (Parseval sum 45 != forced fiber weight 33)
  have hne5 : capSizeF3_2 A ≠ 5 := by
    intro h5
    have n1 : Z3.normSq (fHatF3_2 (indBool A) 1) = 1 := by
      rw [hf1]
      exact normSq_fiber_five
        ⟨lineSum A ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨6, by decide⟩, by omega⟩
        ⟨lineSum A ⟨1, by decide⟩ ⟨4, by decide⟩ ⟨7, by decide⟩, by omega⟩
        ⟨lineSum A ⟨2, by decide⟩ ⟨5, by decide⟩ ⟨8, by decide⟩, by omega⟩
        (by dsimp only; omega)
    have n2 : Z3.normSq (fHatF3_2 (indBool A) 2) = 1 := by
      rw [hf2]
      exact normSq_fiber_five_neg
        ⟨lineSum A ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨6, by decide⟩, by omega⟩
        ⟨lineSum A ⟨1, by decide⟩ ⟨4, by decide⟩ ⟨7, by decide⟩, by omega⟩
        ⟨lineSum A ⟨2, by decide⟩ ⟨5, by decide⟩ ⟨8, by decide⟩, by omega⟩
        (by dsimp only; omega)
    have n3 : Z3.normSq (fHatF3_2 (indBool A) 3) = 1 := by
      rw [hf3]
      exact normSq_fiber_five
        ⟨lineSum A ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩, by omega⟩
        ⟨lineSum A ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩, by omega⟩
        ⟨lineSum A ⟨6, by decide⟩ ⟨7, by decide⟩ ⟨8, by decide⟩, by omega⟩
        (by dsimp only; omega)
    have n6 : Z3.normSq (fHatF3_2 (indBool A) 6) = 1 := by
      rw [hf6]
      exact normSq_fiber_five_neg
        ⟨lineSum A ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩, by omega⟩
        ⟨lineSum A ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩, by omega⟩
        ⟨lineSum A ⟨6, by decide⟩ ⟨7, by decide⟩ ⟨8, by decide⟩, by omega⟩
        (by dsimp only; omega)
    have n4 : Z3.normSq (fHatF3_2 (indBool A) 4) = 1 := by
      rw [hf4]
      exact normSq_fiber_five
        ⟨lineSum A ⟨0, by decide⟩ ⟨5, by decide⟩ ⟨7, by decide⟩, by omega⟩
        ⟨lineSum A ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨8, by decide⟩, by omega⟩
        ⟨lineSum A ⟨2, by decide⟩ ⟨4, by decide⟩ ⟨6, by decide⟩, by omega⟩
        (by dsimp only; omega)
    have n8 : Z3.normSq (fHatF3_2 (indBool A) 8) = 1 := by
      rw [hf8]
      exact normSq_fiber_five_neg
        ⟨lineSum A ⟨0, by decide⟩ ⟨5, by decide⟩ ⟨7, by decide⟩, by omega⟩
        ⟨lineSum A ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨8, by decide⟩, by omega⟩
        ⟨lineSum A ⟨2, by decide⟩ ⟨4, by decide⟩ ⟨6, by decide⟩, by omega⟩
        (by dsimp only; omega)
    have n5 : Z3.normSq (fHatF3_2 (indBool A) 5) = 1 := by
      rw [hf5]
      exact normSq_fiber_five
        ⟨lineSum A ⟨0, by decide⟩ ⟨4, by decide⟩ ⟨8, by decide⟩, by omega⟩
        ⟨lineSum A ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨7, by decide⟩, by omega⟩
        ⟨lineSum A ⟨1, by decide⟩ ⟨5, by decide⟩ ⟨6, by decide⟩, by omega⟩
        (by dsimp only; omega)
    have n7 : Z3.normSq (fHatF3_2 (indBool A) 7) = 1 := by
      rw [hf7]
      exact normSq_fiber_five_neg
        ⟨lineSum A ⟨0, by decide⟩ ⟨4, by decide⟩ ⟨8, by decide⟩, by omega⟩
        ⟨lineSum A ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨7, by decide⟩, by omega⟩
        ⟨lineSum A ⟨1, by decide⟩ ⟨5, by decide⟩ ⟨6, by decide⟩, by omega⟩
        (by dsimp only; omega)
    have n0 : Z3.normSq (fHatF3_2 (indBool A) 0) = 25 := by
      rw [hf0, h5]; decide
    simp only [sumNInt] at hparseval
    rw [n0, n1, n2, n3, n4, n5, n6, n7, n8, h5] at hparseval
    omega

  -- Rule out capSizeF3_2 A = 6 (Parseval sum 54 != forced fiber weight 36)
  have hne6 : capSizeF3_2 A ≠ 6 := by
    intro h6
    have n1 : Z3.normSq (fHatF3_2 (indBool A) 1) = 0 := by
      rw [hf1]
      exact normSq_fiber_six
        ⟨lineSum A ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨6, by decide⟩, by omega⟩
        ⟨lineSum A ⟨1, by decide⟩ ⟨4, by decide⟩ ⟨7, by decide⟩, by omega⟩
        ⟨lineSum A ⟨2, by decide⟩ ⟨5, by decide⟩ ⟨8, by decide⟩, by omega⟩
        (by dsimp only; omega)
    have n2 : Z3.normSq (fHatF3_2 (indBool A) 2) = 0 := by
      rw [hf2]
      exact normSq_fiber_six_neg
        ⟨lineSum A ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨6, by decide⟩, by omega⟩
        ⟨lineSum A ⟨1, by decide⟩ ⟨4, by decide⟩ ⟨7, by decide⟩, by omega⟩
        ⟨lineSum A ⟨2, by decide⟩ ⟨5, by decide⟩ ⟨8, by decide⟩, by omega⟩
        (by dsimp only; omega)
    have n3 : Z3.normSq (fHatF3_2 (indBool A) 3) = 0 := by
      rw [hf3]
      exact normSq_fiber_six
        ⟨lineSum A ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩, by omega⟩
        ⟨lineSum A ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩, by omega⟩
        ⟨lineSum A ⟨6, by decide⟩ ⟨7, by decide⟩ ⟨8, by decide⟩, by omega⟩
        (by dsimp only; omega)
    have n6 : Z3.normSq (fHatF3_2 (indBool A) 6) = 0 := by
      rw [hf6]
      exact normSq_fiber_six_neg
        ⟨lineSum A ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩, by omega⟩
        ⟨lineSum A ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩, by omega⟩
        ⟨lineSum A ⟨6, by decide⟩ ⟨7, by decide⟩ ⟨8, by decide⟩, by omega⟩
        (by dsimp only; omega)
    have n4 : Z3.normSq (fHatF3_2 (indBool A) 4) = 0 := by
      rw [hf4]
      exact normSq_fiber_six
        ⟨lineSum A ⟨0, by decide⟩ ⟨5, by decide⟩ ⟨7, by decide⟩, by omega⟩
        ⟨lineSum A ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨8, by decide⟩, by omega⟩
        ⟨lineSum A ⟨2, by decide⟩ ⟨4, by decide⟩ ⟨6, by decide⟩, by omega⟩
        (by dsimp only; omega)
    have n8 : Z3.normSq (fHatF3_2 (indBool A) 8) = 0 := by
      rw [hf8]
      exact normSq_fiber_six_neg
        ⟨lineSum A ⟨0, by decide⟩ ⟨5, by decide⟩ ⟨7, by decide⟩, by omega⟩
        ⟨lineSum A ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨8, by decide⟩, by omega⟩
        ⟨lineSum A ⟨2, by decide⟩ ⟨4, by decide⟩ ⟨6, by decide⟩, by omega⟩
        (by dsimp only; omega)
    have n5 : Z3.normSq (fHatF3_2 (indBool A) 5) = 0 := by
      rw [hf5]
      exact normSq_fiber_six
        ⟨lineSum A ⟨0, by decide⟩ ⟨4, by decide⟩ ⟨8, by decide⟩, by omega⟩
        ⟨lineSum A ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨7, by decide⟩, by omega⟩
        ⟨lineSum A ⟨1, by decide⟩ ⟨5, by decide⟩ ⟨6, by decide⟩, by omega⟩
        (by dsimp only; omega)
    have n7 : Z3.normSq (fHatF3_2 (indBool A) 7) = 0 := by
      rw [hf7]
      exact normSq_fiber_six_neg
        ⟨lineSum A ⟨0, by decide⟩ ⟨4, by decide⟩ ⟨8, by decide⟩, by omega⟩
        ⟨lineSum A ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨7, by decide⟩, by omega⟩
        ⟨lineSum A ⟨1, by decide⟩ ⟨5, by decide⟩ ⟨6, by decide⟩, by omega⟩
        (by dsimp only; omega)
    have n0 : Z3.normSq (fHatF3_2 (indBool A) 0) = 36 := by
      rw [hf0, h6]; decide
    simp only [sumNInt] at hparseval
    rw [n0, n1, n2, n3, n4, n5, n6, n7, n8, h6] at hparseval
    omega

  omega

`)
	fmt.Fprintf(out, `theorem %s : ∀ (A : Fin 9 → Bool), IsCapSetF3_2 A → capSizeF3_2 A ≤ %d := by
  intro A hcap
  have h4 := cap_bound_f3_2_core A hcap
  omega
`, thmName, s.ClaimedBound)
	return nil
}
