package main

import (
	"fmt"
	"math/big"
	"strings"

	"github.com/1-13rm0d/sublemma/tools/internal/certkit"
)

const (
	leanSOSChunkSize   = 4
	leanIdealChunkSize = 4
)

type intTerm struct {
	Coeff *big.Int
	Word  Word
}

// EmitLean emits a standalone, pure Lean 4.36.0 (Init-only, zero Mathlib,
// pure ASCII) certificate proving the verified noncommutative SOS bound or
// refutation (plus optional finite-dimensional attainment witness).
func EmitLean(vc *VerifiedCert) (string, error) {
	if vc == nil || vc.Report.Status != statusVerified {
		return "", fmt.Errorf("cannot emit Lean for unverified certificate")
	}
	spec := vc.Spec

	// 1. Compute per-relation integer denominators and scaled relation polynomials.
	relDenoms := make([]*big.Int, len(spec.Relations))
	relIntPolys := make([][]intTerm, len(spec.Relations))
	for i, r := range spec.Relations {
		d, terms, err := scalePolyToInt(r.Poly)
		if err != nil {
			return "", fmt.Errorf("scale relations[%d]: %w", i, err)
		}
		relDenoms[i] = d
		relIntPolys[i] = terms
	}

	// 2. Compute per-square integer factors gInt[j] and effective denominators.
	sqFactorDenoms := make([]*big.Int, len(vc.AllSquares))
	sqFactorInts := make([][]intTerm, len(vc.AllSquares))
	sqEffDenoms := make([]*big.Int, len(vc.AllSquares))
	for j, sq := range vc.AllSquares {
		gd, gInt, err := scalePolyToInt(sq.Poly)
		if err != nil {
			return "", fmt.Errorf("scale square[%d]: %w", j, err)
		}
		sqFactorDenoms[j] = gd
		sqFactorInts[j] = gInt
		gdSq := new(big.Int).Mul(gd, gd)
		if gdSq.BitLen() > MaxBitLen {
			return "", fmt.Errorf("square[%d] denominator^2 exceeds bit limit %d", j, MaxBitLen)
		}
		eff := new(big.Int).Mul(sq.Weight.Denom(), gdSq)
		if eff.BitLen() > MaxBitLen {
			return "", fmt.Errorf("square[%d] effective denominator exceeds bit limit %d", j, MaxBitLen)
		}
		sqEffDenoms[j] = eff
	}

	// 3. Compact ideal multipliers sharing the same (RelIdx, Right).
	compactedIdeal, err := compactIdealMultipliers(vc.AllIdeal)
	if err != nil {
		return "", err
	}

	// 4. Compute per-ideal-multiplier integer left/right factors and effective denominators.
	imLeftInts := make([][]intTerm, len(compactedIdeal))
	imRightInts := make([][]intTerm, len(compactedIdeal))
	imEffDenoms := make([]*big.Int, len(compactedIdeal))
	for m, im := range compactedIdeal {
		ld, lInt, err := scalePolyToInt(im.Left)
		if err != nil {
			return "", fmt.Errorf("scale ideal[%d].left: %w", m, err)
		}
		rd, rInt, err := scalePolyToInt(im.Right)
		if err != nil {
			return "", fmt.Errorf("scale ideal[%d].right: %w", m, err)
		}
		imLeftInts[m] = lInt
		imRightInts[m] = rInt
		eff := new(big.Int).Mul(ld, rd)
		eff.Mul(eff, relDenoms[im.RelIdx])
		if eff.BitLen() > MaxBitLen {
			return "", fmt.Errorf("ideal[%d] effective denominator exceeds bit limit %d", m, MaxBitLen)
		}
		imEffDenoms[m] = eff
	}

	// 5. Compute global positive common denominator D.
	commonDenom := big.NewInt(1)
	if spec.Mode == modeBound {
		commonDenom, err = bigLCM(commonDenom, spec.Bound.Denom(), MaxBitLen)
		if err != nil {
			return "", err
		}
		for _, t := range spec.Objective.Terms {
			commonDenom, err = bigLCM(commonDenom, t.Coeff.Denom(), MaxBitLen)
			if err != nil {
				return "", err
			}
		}
	}
	for _, d := range sqEffDenoms {
		commonDenom, err = bigLCM(commonDenom, d, MaxBitLen)
		if err != nil {
			return "", err
		}
	}
	for _, d := range imEffDenoms {
		commonDenom, err = bigLCM(commonDenom, d, MaxBitLen)
		if err != nil {
			return "", err
		}
	}

	// 6. Scale squares, ideal terms, objective, bound, and LHS by commonDenom.
	sqWeights := make([]*big.Int, len(vc.AllSquares))
	for j, sq := range vc.AllSquares {
		comp := new(big.Int).Quo(commonDenom, sqEffDenoms[j])
		w := new(big.Int).Mul(sq.Weight.Num(), comp)
		if w.Sign() < 0 {
			return "", fmt.Errorf("internal error: negative scaled weight at square %d", j)
		}
		if w.BitLen() > MaxBitLen {
			return "", fmt.Errorf("scaled square weight %d exceeds bit limit %d", j, MaxBitLen)
		}
		sqWeights[j] = w
	}

	imScaledLefts := make([][]intTerm, len(compactedIdeal))
	for m := range compactedIdeal {
		comp := new(big.Int).Quo(commonDenom, imEffDenoms[m])
		scaled := make([]intTerm, len(imLeftInts[m]))
		for k, t := range imLeftInts[m] {
			c := new(big.Int).Mul(t.Coeff, comp)
			if c.BitLen() > MaxBitLen {
				return "", fmt.Errorf("scaled ideal left coeff exceeds bit limit %d", MaxBitLen)
			}
			scaled[k] = intTerm{Coeff: c, Word: t.Word}
		}
		imScaledLefts[m] = scaled
	}

	var objIntTerms []intTerm
	var boundNum *big.Int
	if spec.Mode == modeBound {
		boundNum, err = scaledInt(spec.Bound, commonDenom, MaxBitLen)
		if err != nil {
			return "", err
		}
		objIntTerms, err = scalePolyByDenom(spec.Objective, commonDenom)
		if err != nil {
			return "", err
		}
	}
	lhsIntTerms, err := scalePolyByDenom(vc.LHS, commonDenom)
	if err != nil {
		return "", err
	}

	// 7. Group SOS squares and ideal multipliers into compact chunk definitions.
	var sosChunks [][]int
	for start := 0; start < len(vc.AllSquares); start += leanSOSChunkSize {
		end := start + leanSOSChunkSize
		if end > len(vc.AllSquares) {
			end = len(vc.AllSquares)
		}
		idxs := make([]int, 0, end-start)
		for j := start; j < end; j++ {
			idxs = append(idxs, j)
		}
		sosChunks = append(sosChunks, idxs)
	}

	var idealChunks [][]int
	for start := 0; start < len(compactedIdeal); start += leanIdealChunkSize {
		end := start + leanIdealChunkSize
		if end > len(compactedIdeal) {
			end = len(compactedIdeal)
		}
		idxs := make([]int, 0, end-start)
		for m := start; m < end; m++ {
			idxs = append(idxs, m)
		}
		idealChunks = append(idealChunks, idxs)
	}

	// 8. Render pure Lean 4.36.0 (Init-only, pure ASCII) source.
	ns := "NCSOSCert_" + spec.TheoremName
	var b strings.Builder

	fmt.Fprintf(&b, "-- Standalone Noncommutative SOS (NPA hierarchy) certificate\n")
	fmt.Fprintf(&b, "-- Generated by tools/ncsos-cert (mode: %s, input sha256: %s)\n", spec.Mode, vc.Report.InputSHA256)
	fmt.Fprintf(&b, "-- Pure Lean 4 core (Init only, zero Mathlib, standard axioms only).\n\n")
	fmt.Fprintf(&b, "namespace %s\n\n", ns)

	writeLeanPrelude(&b)

	// Generator adjoint map.
	b.WriteString("def adjGen (g : Nat) : Nat :=\n")
	b.WriteString("  match g with\n")
	for i, adj := range spec.AdjMap {
		fmt.Fprintf(&b, "  | %d => %d\n", i, adj)
	}
	b.WriteString("  | n => n\n\n")

	// Declared relations as integer polynomials.
	for i, rTerms := range relIntPolys {
		fmt.Fprintf(&b, "def rel_%d : Poly := %s\n", i, renderIntPoly(rTerms))
	}
	b.WriteString("\ndef relAt (idx : Nat) : Poly :=\n")
	b.WriteString("  match idx with\n")
	for i := range relIntPolys {
		fmt.Fprintf(&b, "  | %d => rel_%d\n", i, i)
	}
	b.WriteString("  | _ => []\n\n")

	// Gram block LDL^T checks (when explicit Gram matrix is provided).
	if hasExplicitGramMatrix(spec.GramBlocks) {
		writeGramHelpers(&b)
		for bi, blk := range spec.GramBlocks {
			if blk.Matrix == nil {
				continue
			}
			if err := writeGramBlockCheck(&b, bi, blk); err != nil {
				return "", err
			}
		}
	}

	// Objective and LHS.
	if spec.Mode == modeBound {
		fmt.Fprintf(&b, "def objPoly : Poly := %s\n", renderIntPoly(objIntTerms))
	}
	fmt.Fprintf(&b, "def lhsPoly : Poly := %s\n\n", renderIntPoly(lhsIntTerms))

	// Chunked SOS definitions (no intermediate accumulator snapshots).
	sosChunkNames := make([]string, len(sosChunks))
	for ci, idxs := range sosChunks {
		sosChunkNames[ci] = fmt.Sprintf("sosChunk_%d", ci)
		fmt.Fprintf(&b, "def sosChunk_%d : List (Prod Nat Poly) := [\n", ci)
		for k, j := range idxs {
			sep := ","
			if k == len(idxs)-1 {
				sep = ""
			}
			fmt.Fprintf(&b, "  (%s, %s)%s\n", sqWeights[j].String(), renderIntPoly(sqFactorInts[j]), sep)
		}
		b.WriteString("]\n\n")
	}
	fmt.Fprintf(&b, "def sosChunks : List (List (Prod Nat Poly)) := [%s]\n\n", strings.Join(sosChunkNames, ", "))

	// Chunked Ideal definitions (no intermediate accumulator snapshots).
	idealChunkNames := make([]string, len(idealChunks))
	for ci, idxs := range idealChunks {
		idealChunkNames[ci] = fmt.Sprintf("idealChunk_%d", ci)
		fmt.Fprintf(&b, "def idealChunk_%d : List (Prod Nat (Prod Poly Poly)) := [\n", ci)
		for k, m := range idxs {
			sep := ","
			if k == len(idxs)-1 {
				sep = ""
			}
			fmt.Fprintf(&b, "  (%d, (%s, %s))%s\n", compactedIdeal[m].RelIdx, renderIntPoly(imScaledLefts[m]), renderIntPoly(imRightInts[m]), sep)
		}
		b.WriteString("]\n\n")
	}
	fmt.Fprintf(&b, "def idealChunks : List (List (Prod Nat (Prod Poly Poly))) := [%s]\n\n", strings.Join(idealChunkNames, ", "))

	b.WriteString("theorem free_algebra_identity :\n")
	b.WriteString("    canonPoly lhsPoly = foldIdealChunks relAt idealChunks (foldSOSChunks adjGen sosChunks []) :=\n")
	b.WriteString("  polyEqB_sound _ _ (by decide +kernel)\n\n")

	// Main theorem directly binding adjoint map and every declared relation!
	writeMainTheorem(&b, spec, commonDenom, boundNum)

	// Optional attaining strategy witness theorem.
	if spec.Attainment != nil {
		if err := writeAttainmentTheorems(&b, spec); err != nil {
			return "", err
		}
	}

	fmt.Fprintf(&b, "end %s\n\n", ns)
	fmt.Fprintf(&b, "#print axioms %s.%s\n", ns, spec.TheoremName)
	if spec.Attainment != nil {
		fmt.Fprintf(&b, "#print axioms %s.%s_attainment\n", ns, spec.TheoremName)
	}

	src := b.String()
	if err := certkit.LintLeanSource(src); err != nil {
		return "", fmt.Errorf("emitted Lean failed lint: %w", err)
	}
	return src, nil
}

// compactIdealMultipliers merges ideal terms with identical (RelIdx, Right) by
// summing their Left polynomials, keeping the free-algebra identity intact
// while reducing the number of emitted terms.
func compactIdealMultipliers(all []IdealMultiplier) ([]IdealMultiplier, error) {
	if len(all) <= 1 {
		return all, nil
	}
	type key struct {
		relIdx   int
		rightKey string
	}
	order := make([]key, 0, len(all))
	byKey := make(map[key]*IdealMultiplier, len(all))
	for _, im := range all {
		if im.Left.IsZero() || im.Right.IsZero() {
			continue
		}
		k := key{relIdx: im.RelIdx, rightKey: polyKey(im.Right)}
		if existing, ok := byKey[k]; ok {
			sumL, err := polyAdd(existing.Left, im.Left, MaxPolyTerms, MaxBitLen)
			if err != nil {
				return nil, err
			}
			existing.Left = sumL
		} else {
			cp := IdealMultiplier{RelIdx: im.RelIdx, Left: im.Left, Right: im.Right}
			byKey[k] = &cp
			order = append(order, k)
		}
	}
	out := make([]IdealMultiplier, 0, len(order))
	for _, k := range order {
		im := byKey[k]
		if !im.Left.IsZero() {
			out = append(out, *im)
		}
	}
	return out, nil
}

func polyKey(p NCPoly) string {
	var b strings.Builder
	for i, t := range p.Terms {
		if i > 0 {
			b.WriteByte(';')
		}
		b.WriteString(t.Coeff.RatString())
		b.WriteByte(':')
		for j, g := range t.Word {
			if j > 0 {
				b.WriteByte(',')
			}
			fmt.Fprintf(&b, "%d", g)
		}
	}
	return b.String()
}

func scalePolyToInt(p NCPoly) (*big.Int, []intTerm, error) {
	d := big.NewInt(1)
	var err error
	for _, t := range p.Terms {
		d, err = bigLCM(d, t.Coeff.Denom(), MaxBitLen)
		if err != nil {
			return nil, nil, err
		}
	}
	terms, err := scalePolyByDenom(p, d)
	if err != nil {
		return nil, nil, err
	}
	return d, terms, nil
}

func scalePolyByDenom(p NCPoly, denom *big.Int) ([]intTerm, error) {
	out := make([]intTerm, len(p.Terms))
	for i, t := range p.Terms {
		c, err := scaledInt(t.Coeff, denom, MaxBitLen)
		if err != nil {
			return nil, err
		}
		out[i] = intTerm{Coeff: c, Word: t.Word}
	}
	return out, nil
}

func renderWord(w Word) string {
	if len(w) == 0 {
		return "[]"
	}
	parts := make([]string, len(w))
	for i, g := range w {
		parts[i] = fmt.Sprintf("%d", g)
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func renderIntLit(z *big.Int) string {
	if z.Sign() < 0 {
		return "(-" + new(big.Int).Abs(z).String() + ")"
	}
	return z.String()
}

func renderIntPoly(terms []intTerm) string {
	if len(terms) == 0 {
		return "[]"
	}
	parts := make([]string, len(terms))
	for i, t := range terms {
		parts[i] = fmt.Sprintf("(%s, %s)", renderIntLit(t.Coeff), renderWord(t.Word))
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func writeLeanPrelude(b *strings.Builder) {
	b.WriteString(`structure StarAlg (A : Type) where
  zero : A
  one : A
  add : A -> A -> A
  mul : A -> A -> A
  star : A -> A
  zsmul : Int -> A -> A
  add_assoc : forall x y z, add (add x y) z = add x (add y z)
  add_comm : forall x y, add x y = add y x
  zero_add : forall x, add zero x = x
  add_zero : forall x, add x zero = x
  mul_assoc : forall x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : forall x, mul one x = x
  mul_one : forall x, mul x one = x
  zero_mul : forall x, mul zero x = zero
  mul_zero : forall x, mul x zero = zero
  mul_add : forall x y z, mul x (add y z) = add (mul x y) (mul x z)
  add_mul : forall x y z, mul (add x y) z = add (mul x z) (mul y z)
  zsmul_zero : forall x, zsmul 0 x = zero
  zsmul_one : forall x, zsmul 1 x = x
  zsmul_add_left : forall a b x, zsmul (a + b) x = add (zsmul a x) (zsmul b x)
  zsmul_add_right : forall a x y, zsmul a (add x y) = add (zsmul a x) (zsmul a y)
  zsmul_mul_left : forall a x y, mul (zsmul a x) y = zsmul a (mul x y)
  zsmul_mul_right : forall a x y, mul x (zsmul a y) = zsmul a (mul x y)
  zsmul_mul_assoc : forall a b x, zsmul a (zsmul b x) = zsmul (a * b) x
  zsmul_zero_right : forall a, zsmul a zero = zero
  star_zero : star zero = zero
  star_one : star one = one
  star_add : forall x y, star (add x y) = add (star x) (star y)
  star_mul : forall x y, star (mul x y) = mul (star y) (star x)
  star_zsmul : forall a x, star (zsmul a x) = zsmul a (star x)

structure PosState (A : Type) (S : StarAlg A) where
  phi : A -> Int
  phi_zero : phi S.zero = 0
  phi_add : forall x y, phi (S.add x y) = phi x + phi y
  phi_zsmul : forall c x, phi (S.zsmul c x) = c * phi x
  phi_star_mul_nonneg : forall x, (0 : Int) <= phi (S.mul (S.star x) x)
  phi_one_pos : (0 : Int) < phi S.one

abbrev Word := List Nat
abbrev Poly := List (Prod Int Word)

def evalWord {A : Type} (S : StarAlg A) (env : Nat -> A) : Word -> A
  | [] => S.one
  | g :: gs => S.mul (env g) (evalWord S env gs)

def evalPoly {A : Type} (S : StarAlg A) (env : Nat -> A) : Poly -> A
  | [] => S.zero
  | (c, w) :: ts => S.add (S.zsmul c (evalWord S env w)) (evalPoly S env ts)

def scalePoly (c : Int) : Poly -> Poly
  | [] => []
  | (a, w) :: ts => (c * a, w) :: scalePoly c ts

def mulTermPoly (c : Int) (w : Word) : Poly -> Poly
  | [] => []
  | (a, u) :: ts => (c * a, w ++ u) :: mulTermPoly c w ts

def mulPoly : Poly -> Poly -> Poly
  | [], _ => []
  | (c, w) :: ts, q => mulTermPoly c w q ++ mulPoly ts q

def starPoly (adj : Nat -> Nat) : Poly -> Poly
  | [] => []
  | (c, w) :: ts => (c, (w.reverse).map adj) :: starPoly adj ts

def wordCmp : Word -> Word -> Ordering
  | [], [] => Ordering.eq
  | [], _ :: _ => Ordering.lt
  | _ :: _, [] => Ordering.gt
  | a :: as, b :: bs =>
    if a < b then Ordering.lt
    else if b < a then Ordering.gt
    else wordCmp as bs

def insertTerm (c : Int) (w : Word) : Poly -> Poly
  | [] => if c == 0 then [] else [(c, w)]
  | (c', w') :: ts =>
    match wordCmp w w' with
    | Ordering.lt => if c == 0 then (c', w') :: ts else (c, w) :: (c', w') :: ts
    | Ordering.eq =>
      let s := c + c'
      if s == 0 then ts else (s, w') :: ts
    | Ordering.gt => (c', w') :: insertTerm c w ts

def canonInsertAll : Poly -> Poly -> Poly
  | [], acc => acc
  | (c, w) :: ts, acc => canonInsertAll ts (insertTerm c w acc)

def canonPoly (p : Poly) : Poly :=
  canonInsertAll p []

def sosTerm (adj : Nat -> Nat) (w : Nat) (g : Poly) : Poly :=
  scalePoly (Int.ofNat w) (mulPoly (starPoly adj g) g)

def idealTerm (l r rt : Poly) : Poly :=
  mulPoly (mulPoly l r) rt

def foldSOS (adj : Nat -> Nat) : List (Prod Nat Poly) -> Poly -> Poly
  | [], acc => acc
  | (w, g) :: rest, acc => foldSOS adj rest (canonInsertAll (sosTerm adj w g) acc)

def foldIdeal (rels : Nat -> Poly) : List (Prod Nat (Prod Poly Poly)) -> Poly -> Poly
  | [], acc => acc
  | (idx, (l, rt)) :: rest, acc => foldIdeal rels rest (canonInsertAll (idealTerm l (rels idx) rt) acc)

def foldSOSChunks (adj : Nat -> Nat) : List (List (Prod Nat Poly)) -> Poly -> Poly
  | [], acc => acc
  | ch :: rest, acc => foldSOSChunks adj rest (foldSOS adj ch acc)

def foldIdealChunks (rels : Nat -> Poly) : List (List (Prod Nat (Prod Poly Poly))) -> Poly -> Poly
  | [], acc => acc
  | ch :: rest, acc => foldIdealChunks rels rest (foldIdeal rels ch acc)

private def wordEqB : Word -> Word -> Bool
  | [], [] => true
  | a :: as, b :: bs => (a == b) && wordEqB as bs
  | _, _ => false

private theorem wordEqB_sound : forall w1 w2, wordEqB w1 w2 = true -> w1 = w2
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: as, b :: bs, h => by
    simp only [wordEqB, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, wordEqB_sound as bs h.2]

private def polyEqB : Poly -> Poly -> Bool
  | [], [] => true
  | (c1, w1) :: p1, (c2, w2) :: p2 => (c1 == c2) && wordEqB w1 w2 && polyEqB p1 p2
  | _, _ => false

private theorem polyEqB_sound : forall p1 p2, polyEqB p1 p2 = true -> p1 = p2
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | (c1, w1) :: p1, (c2, w2) :: p2, h => by
    simp only [polyEqB, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, wordEqB_sound w1 w2 h.1.2, polyEqB_sound p1 p2 h.2]

private theorem wordCmp_eq : forall w1 w2, wordCmp w1 w2 = Ordering.eq -> w1 = w2
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: as, b :: bs, h => by
    simp only [wordCmp] at h
    split at h
    case isTrue => cases h
    case isFalse h1 =>
      split at h
      case isTrue => cases h
      case isFalse h2 =>
        have hab : a = b := Nat.le_antisymm (Nat.not_lt.mp h2) (Nat.not_lt.mp h1)
        have htl : as = bs := wordCmp_eq as bs h
        rw [hab, htl]

private theorem evalWord_append {A : Type} (S : StarAlg A) (env : Nat -> A) :
    forall u v, evalWord S env (u ++ v) = S.mul (evalWord S env u) (evalWord S env v)
  | [], v => by simp [evalWord, S.one_mul]
  | g :: gs, v => by
    simp only [List.cons_append, evalWord]
    rw [evalWord_append S env gs v, S.mul_assoc]

private theorem evalWord_star {A : Type} (S : StarAlg A) (env : Nat -> A) (adj : Nat -> Nat)
    (hadj : forall g, S.star (env g) = env (adj g)) :
    forall w, evalWord S env ((w.reverse).map adj) = S.star (evalWord S env w)
  | [] => by simp [evalWord, S.star_one]
  | g :: gs => by
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    rw [evalWord_append, evalWord_star S env adj hadj gs]
    simp only [evalWord, S.mul_one, <- hadj g, S.star_mul]

private theorem evalPoly_append {A : Type} (S : StarAlg A) (env : Nat -> A) :
    forall p q, evalPoly S env (p ++ q) = S.add (evalPoly S env p) (evalPoly S env q)
  | [], q => by simp [evalPoly, S.zero_add]
  | (c, w) :: ts, q => by
    simp only [List.cons_append, evalPoly]
    rw [evalPoly_append S env ts q, S.add_assoc]

private theorem evalPoly_scale {A : Type} (S : StarAlg A) (env : Nat -> A) (c : Int) :
    forall p, evalPoly S env (scalePoly c p) = S.zsmul c (evalPoly S env p)
  | [] => by simp [scalePoly, evalPoly, S.zsmul_zero_right]
  | (a, w) :: ts => by
    simp only [scalePoly, evalPoly]
    rw [<- S.zsmul_mul_assoc, evalPoly_scale S env c ts, <- S.zsmul_add_right]

private theorem evalPoly_mulTermPoly {A : Type} (S : StarAlg A) (env : Nat -> A) (c : Int) (w : Word) :
    forall q, evalPoly S env (mulTermPoly c w q) = S.mul (S.zsmul c (evalWord S env w)) (evalPoly S env q)
  | [] => by simp [mulTermPoly, evalPoly, S.mul_zero]
  | (a, u) :: ts => by
    simp only [mulTermPoly, evalPoly]
    rw [evalWord_append, <- S.zsmul_mul_assoc, <- S.zsmul_mul_right, <- S.zsmul_mul_left]
    rw [evalPoly_mulTermPoly S env c w ts, <- S.mul_add]

private theorem evalPoly_mul {A : Type} (S : StarAlg A) (env : Nat -> A) :
    forall p q, evalPoly S env (mulPoly p q) = S.mul (evalPoly S env p) (evalPoly S env q)
  | [], q => by simp [mulPoly, evalPoly, S.zero_mul]
  | (c, w) :: ts, q => by
    simp only [mulPoly, evalPoly]
    rw [evalPoly_append, evalPoly_mulTermPoly, evalPoly_mul S env ts q, <- S.add_mul]

private theorem evalPoly_star {A : Type} (S : StarAlg A) (env : Nat -> A) (adj : Nat -> Nat)
    (hadj : forall g, S.star (env g) = env (adj g)) :
    forall p, evalPoly S env (starPoly adj p) = S.star (evalPoly S env p)
  | [] => by simp [starPoly, evalPoly, S.star_zero]
  | (c, w) :: ts => by
    simp only [starPoly, evalPoly]
    rw [evalWord_star S env adj hadj w, evalPoly_star S env adj hadj ts, <- S.star_zsmul, <- S.star_add]

private theorem evalPoly_insertTerm {A : Type} (S : StarAlg A) (env : Nat -> A) (c : Int) (w : Word) :
    forall p, evalPoly S env (insertTerm c w p) = S.add (S.zsmul c (evalWord S env w)) (evalPoly S env p)
  | [] => by
    simp only [insertTerm]
    cases hc : (c == 0) with
    | true =>
      have hc0 : c = 0 := beq_iff_eq.mp hc
      simp [evalPoly, hc0, S.zsmul_zero, S.zero_add]
    | false =>
      simp [evalPoly]
  | (c', w') :: ts => by
    simp only [insertTerm]
    cases hcmp : wordCmp w w' with
    | lt =>
      cases hc : (c == 0) with
      | true =>
        have hc0 : c = 0 := beq_iff_eq.mp hc
        simp [evalPoly, hc0, S.zsmul_zero, S.zero_add]
      | false =>
        simp [evalPoly]
    | eq =>
      have hw : w = w' := wordCmp_eq w w' hcmp
      subst hw
      cases hs : ((c + c') == 0) with
      | true =>
        have hs0 : c + c' = 0 := beq_iff_eq.mp hs
        simp [evalPoly, <- S.add_assoc, <- S.zsmul_add_left, hs0, S.zsmul_zero, S.zero_add]
      | false =>
        simp [evalPoly, <- S.add_assoc, <- S.zsmul_add_left]
    | gt =>
      simp only [evalPoly]
      rw [evalPoly_insertTerm S env c w ts]
      rw [<- S.add_assoc, S.add_comm (S.zsmul c' (evalWord S env w')) (S.zsmul c (evalWord S env w)), S.add_assoc]

private theorem evalPoly_canonInsertAll {A : Type} (S : StarAlg A) (env : Nat -> A) :
    forall p acc, evalPoly S env (canonInsertAll p acc) = S.add (evalPoly S env p) (evalPoly S env acc)
  | [], acc => by simp [canonInsertAll, evalPoly, S.zero_add]
  | (c, w) :: ts, acc => by
    simp only [canonInsertAll, evalPoly]
    rw [evalPoly_canonInsertAll S env ts (insertTerm c w acc), evalPoly_insertTerm]
    rw [<- S.add_assoc, S.add_comm (evalPoly S env ts) (S.zsmul c (evalWord S env w)), S.add_assoc]

private theorem evalPoly_canon {A : Type} (S : StarAlg A) (env : Nat -> A) (p : Poly) :
    evalPoly S env (canonPoly p) = evalPoly S env p := by
  simp only [canonPoly]
  rw [evalPoly_canonInsertAll, evalPoly, S.add_zero]

private theorem phi_foldSOS_nonneg {A : Type} (S : StarAlg A) (P : PosState A S)
    (env : Nat -> A) (adj : Nat -> Nat) (hadj : forall g, S.star (env g) = env (adj g)) :
    forall xs acc, (0 : Int) <= P.phi (evalPoly S env acc) ->
      (0 : Int) <= P.phi (evalPoly S env (foldSOS adj xs acc))
  | [], acc, hacc => hacc
  | (w, g) :: rest, acc, hacc => by
    simp only [foldSOS]
    apply phi_foldSOS_nonneg S P env adj hadj rest (canonInsertAll (sosTerm adj w g) acc)
    rw [evalPoly_canonInsertAll, P.phi_add]
    simp only [sosTerm]
    rw [evalPoly_scale, P.phi_zsmul, evalPoly_mul, evalPoly_star S env adj hadj g]
    have h1 : (0 : Int) <= Int.ofNat w * P.phi (S.mul (S.star (evalPoly S env g)) (evalPoly S env g)) :=
      Int.mul_nonneg (Int.natCast_nonneg w) (P.phi_star_mul_nonneg (evalPoly S env g))
    exact Int.add_nonneg h1 hacc

private theorem evalPoly_foldIdeal_eq {A : Type} (S : StarAlg A) (env : Nat -> A)
    (rels : Nat -> Poly) (hrels : forall idx, evalPoly S env (rels idx) = S.zero) :
    forall ms acc, evalPoly S env (foldIdeal rels ms acc) = evalPoly S env acc
  | [], acc => rfl
  | (idx, (l, rt)) :: rest, acc => by
    simp only [foldIdeal]
    rw [evalPoly_foldIdeal_eq S env rels hrels rest (canonInsertAll (idealTerm l (rels idx) rt) acc)]
    rw [evalPoly_canonInsertAll]
    simp only [idealTerm]
    rw [evalPoly_mul, evalPoly_mul, hrels idx, S.mul_zero, S.zero_mul, S.zero_add]

private theorem phi_foldSOSChunks_nonneg {A : Type} (S : StarAlg A) (P : PosState A S)
    (env : Nat -> A) (adj : Nat -> Nat) (hadj : forall g, S.star (env g) = env (adj g)) :
    forall chunks acc, (0 : Int) <= P.phi (evalPoly S env acc) ->
      (0 : Int) <= P.phi (evalPoly S env (foldSOSChunks adj chunks acc))
  | [], _, hacc => hacc
  | ch :: rest, acc, hacc =>
    phi_foldSOSChunks_nonneg S P env adj hadj rest (foldSOS adj ch acc)
      (phi_foldSOS_nonneg S P env adj hadj ch acc hacc)

private theorem evalPoly_foldIdealChunks_eq {A : Type} (S : StarAlg A) (env : Nat -> A)
    (rels : Nat -> Poly) (hrels : forall idx, evalPoly S env (rels idx) = S.zero) :
    forall chunks acc, evalPoly S env (foldIdealChunks rels chunks acc) = evalPoly S env acc
  | [], _ => rfl
  | ch :: rest, acc => by
    simp only [foldIdealChunks]
    rw [evalPoly_foldIdealChunks_eq S env rels hrels rest (foldIdeal rels ch acc)]
    exact evalPoly_foldIdeal_eq S env rels hrels ch acc

`)
}

func hasExplicitGramMatrix(blocks []GramBlock) bool {
	for _, blk := range blocks {
		if blk.Matrix != nil {
			return true
		}
	}
	return false
}

func writeGramHelpers(b *strings.Builder) {
	b.WriteString(`private def dotWeighted : List Int -> List Nat -> List Int -> Int
  | [], _, _ => 0
  | _, [], _ => 0
  | _, _, [] => 0
  | x :: xs, d :: ds, y :: ys => x * Int.ofNat d * y + dotWeighted xs ds ys

private def mulLDLT (L : List (List Int)) (D : List Nat) : List (List Int) :=
  L.map (fun rowI => L.map (fun rowK => dotWeighted rowI D rowK))

private def transposeMat (M : List (List Int)) : List (List Int) :=
  match M with
  | [] => []
  | row :: _ => (List.range row.length).map (fun j => M.map (fun r => r.getD j 0))

private def intRowEqB : List Int -> List Int -> Bool
  | [], [] => true
  | x :: xs, y :: ys => (x == y) && intRowEqB xs ys
  | _, _ => false

private theorem intRowEqB_sound : forall r1 r2, intRowEqB r1 r2 = true -> r1 = r2
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    simp only [intRowEqB, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, intRowEqB_sound xs ys h.2]

private def intMatEqB : List (List Int) -> List (List Int) -> Bool
  | [], [] => true
  | r1 :: rs1, r2 :: rs2 => intRowEqB r1 r2 && intMatEqB rs1 rs2
  | _, _ => false

private theorem intMatEqB_sound : forall m1 m2, intMatEqB m1 m2 = true -> m1 = m2
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | r1 :: rs1, r2 :: rs2, h => by
    simp only [intMatEqB, Bool.and_eq_true] at h
    rw [intRowEqB_sound r1 r2 h.1, intMatEqB_sound rs1 rs2 h.2]

`)
}

func writeGramBlockCheck(b *strings.Builder, bi int, blk GramBlock) error {
	m := len(blk.Basis)
	r := len(blk.D)
	colDenoms := make([]*big.Int, r)
	termDenoms := make([]*big.Int, r)
	blockDenom := big.NewInt(1)
	var err error
	for i := 0; i < m; i++ {
		for k := 0; k < m; k++ {
			blockDenom, err = bigLCM(blockDenom, blk.Matrix[i][k].Denom(), MaxBitLen)
			if err != nil {
				return err
			}
		}
	}
	for j := 0; j < r; j++ {
		cd := big.NewInt(1)
		for i := 0; i < m; i++ {
			cd, err = bigLCM(cd, blk.L[i][j].Denom(), MaxBitLen)
			if err != nil {
				return err
			}
		}
		colDenoms[j] = cd
		cdSq := new(big.Int).Mul(cd, cd)
		td := new(big.Int).Mul(blk.D[j].Denom(), cdSq)
		if td.BitLen() > MaxBitLen {
			return fmt.Errorf("gram_blocks[%d] denominator exceeds bit limit %d", bi, MaxBitLen)
		}
		termDenoms[j] = td
		blockDenom, err = bigLCM(blockDenom, td, MaxBitLen)
		if err != nil {
			return err
		}
	}

	fmt.Fprintf(b, "def gramMat_%d : List (List Int) := [\n", bi)
	for i := 0; i < m; i++ {
		rowParts := make([]string, m)
		for k := 0; k < m; k++ {
			v, err := scaledInt(blk.Matrix[i][k], blockDenom, MaxBitLen)
			if err != nil {
				return err
			}
			rowParts[k] = renderIntLit(v)
		}
		sep := ","
		if i == m-1 {
			sep = ""
		}
		fmt.Fprintf(b, "  [%s]%s\n", strings.Join(rowParts, ", "), sep)
	}
	b.WriteString("]\n\n")

	fmt.Fprintf(b, "def gramL_%d : List (List Int) := [\n", bi)
	for i := 0; i < m; i++ {
		rowParts := make([]string, r)
		for j := 0; j < r; j++ {
			v, err := scaledInt(blk.L[i][j], colDenoms[j], MaxBitLen)
			if err != nil {
				return err
			}
			rowParts[j] = renderIntLit(v)
		}
		sep := ","
		if i == m-1 {
			sep = ""
		}
		fmt.Fprintf(b, "  [%s]%s\n", strings.Join(rowParts, ", "), sep)
	}
	b.WriteString("]\n\n")

	dParts := make([]string, r)
	for j := 0; j < r; j++ {
		comp := new(big.Int).Quo(blockDenom, termDenoms[j])
		w := new(big.Int).Mul(blk.D[j].Num(), comp)
		if w.Sign() < 0 {
			return fmt.Errorf("gram_blocks[%d].d[%d] negative", bi, j)
		}
		dParts[j] = w.String()
	}
	fmt.Fprintf(b, "def gramD_%d : List Nat := [%s]\n\n", bi, strings.Join(dParts, ", "))
	fmt.Fprintf(b, "theorem gram_symm_%d : gramMat_%d = transposeMat gramMat_%d := intMatEqB_sound _ _ (by decide +kernel)\n", bi, bi, bi)
	fmt.Fprintf(b, "theorem gram_ldlt_%d : gramMat_%d = mulLDLT gramL_%d gramD_%d := intMatEqB_sound _ _ (by decide +kernel)\n\n", bi, bi, bi, bi)
	return nil
}

func writeMainTheorem(b *strings.Builder, spec *Spec, commonDenom, boundNum *big.Int) {
	fmt.Fprintf(b, "theorem %s {A : Type} (S : StarAlg A) (P : PosState A S) (env : Nat -> A)\n", spec.TheoremName)
	b.WriteString("    (h_adj : forall g, S.star (env g) = env (adjGen g))\n")
	for i := range spec.Relations {
		fmt.Fprintf(b, "    (h_rel_%d : evalPoly S env rel_%d = S.zero)\n", i, i)
	}
	if spec.Mode == modeBound {
		if spec.Direction == dirUpper {
			fmt.Fprintf(b, "    : P.phi (evalPoly S env objPoly) <= (%s : Int) * P.phi S.one := by\n", renderIntLit(boundNum))
		} else {
			fmt.Fprintf(b, "    : (%s : Int) * P.phi S.one <= P.phi (evalPoly S env objPoly) := by\n", renderIntLit(boundNum))
		}
	} else {
		b.WriteString("    : False := by\n")
	}

	b.WriteString("  have h_rels : forall idx, evalPoly S env (relAt idx) = S.zero := by\n")
	b.WriteString("    intro idx\n")
	if len(spec.Relations) == 0 {
		b.WriteString("    rfl\n")
	} else {
		for i := range spec.Relations {
			indent := strings.Repeat("  ", i+2)
			varName := "idx"
			if i > 0 {
				varName = fmt.Sprintf("n%d", i)
			}
			nextName := fmt.Sprintf("n%d", i+1)
			fmt.Fprintf(b, "%scases %s with\n", indent, varName)
			fmt.Fprintf(b, "%s| zero => exact h_rel_%d\n", indent, i)
			if i == len(spec.Relations)-1 {
				fmt.Fprintf(b, "%s| succ _ => rfl\n", indent)
			} else {
				fmt.Fprintf(b, "%s| succ %s =>\n", indent, nextName)
			}
		}
	}

	// Prove 0 <= P.phi (evalPoly S env (foldSOSChunks adjGen sosChunks [])) directly.
	b.WriteString("  have h_sos_nonneg : (0 : Int) <= P.phi (evalPoly S env (foldSOSChunks adjGen sosChunks [])) := by\n")
	b.WriteString("    apply phi_foldSOSChunks_nonneg S P env adjGen h_adj sosChunks []\n")
	b.WriteString("    simp only [evalPoly, P.phi_zero]\n")
	b.WriteString("    exact Int.le_refl 0\n")

	// Prove evalPoly S env lhsPoly = evalPoly S env (foldSOSChunks adjGen sosChunks []).
	b.WriteString("  have h_eval : evalPoly S env lhsPoly = evalPoly S env (foldSOSChunks adjGen sosChunks []) := by\n")
	b.WriteString("    rw [<- evalPoly_canon S env lhsPoly, free_algebra_identity]\n")
	b.WriteString("    exact evalPoly_foldIdealChunks_eq S env relAt h_rels idealChunks (foldSOSChunks adjGen sosChunks [])\n")

	b.WriteString("  have h_lhs_nonneg : (0 : Int) <= P.phi (evalPoly S env lhsPoly) := by\n")
	b.WriteString("    rw [h_eval]\n")
	b.WriteString("    exact h_sos_nonneg\n")

	if spec.Mode == modeBound {
		if spec.Direction == dirUpper {
			b.WriteString("  have h_lhs_split : canonPoly (lhsPoly ++ objPoly) = canonPoly [((" + renderIntLit(boundNum) + " : Int), [])] :=\n")
			b.WriteString("    polyEqB_sound _ _ (by decide +kernel)\n")
			b.WriteString("  have h_sum : P.phi (evalPoly S env lhsPoly) + P.phi (evalPoly S env objPoly) = (" + renderIntLit(boundNum) + " : Int) * P.phi S.one := by\n")
			b.WriteString("    have h1 : evalPoly S env (lhsPoly ++ objPoly) = evalPoly S env [((" + renderIntLit(boundNum) + " : Int), [])] := by\n")
			b.WriteString("      rw [<- evalPoly_canon S env (lhsPoly ++ objPoly), h_lhs_split, evalPoly_canon]\n")
			b.WriteString("    have h2 := congrArg P.phi h1\n")
			b.WriteString("    rw [evalPoly_append, P.phi_add] at h2\n")
			b.WriteString("    simp only [evalPoly, evalWord, S.add_zero, P.phi_zsmul] at h2\n")
			b.WriteString("    exact h2\n")
			b.WriteString("  have h_le := Int.add_le_add_right h_lhs_nonneg (P.phi (evalPoly S env objPoly))\n")
			b.WriteString("  rw [Int.zero_add, h_sum] at h_le\n")
			b.WriteString("  exact h_le\n\n")
		} else {
			b.WriteString("  have h_lhs_split : canonPoly (lhsPoly ++ [((" + renderIntLit(boundNum) + " : Int), [])]) = canonPoly objPoly :=\n")
			b.WriteString("    polyEqB_sound _ _ (by decide +kernel)\n")
			b.WriteString("  have h_sum : P.phi (evalPoly S env lhsPoly) + (" + renderIntLit(boundNum) + " : Int) * P.phi S.one = P.phi (evalPoly S env objPoly) := by\n")
			b.WriteString("    have h1 : evalPoly S env (lhsPoly ++ [((" + renderIntLit(boundNum) + " : Int), [])]) = evalPoly S env objPoly := by\n")
			b.WriteString("      rw [<- evalPoly_canon S env (lhsPoly ++ [((" + renderIntLit(boundNum) + " : Int), [])]), h_lhs_split, evalPoly_canon]\n")
			b.WriteString("    have h2 := congrArg P.phi h1\n")
			b.WriteString("    rw [evalPoly_append, P.phi_add] at h2\n")
			b.WriteString("    simp only [evalPoly, evalWord, S.add_zero, P.phi_zsmul] at h2\n")
			b.WriteString("    exact h2\n")
			b.WriteString("  have h_le := Int.add_le_add_right h_lhs_nonneg ((" + renderIntLit(boundNum) + " : Int) * P.phi S.one)\n")
			b.WriteString("  rw [Int.zero_add, h_sum] at h_le\n")
			b.WriteString("  exact h_le\n\n")
		}
	} else {
		fmt.Fprintf(b, "  have h_lhs_val : P.phi (evalPoly S env lhsPoly) = (-%s : Int) * P.phi S.one := by\n", commonDenom.String())
		b.WriteString("    simp only [lhsPoly, evalPoly, evalWord, S.add_zero, P.phi_zsmul]\n")
		b.WriteString("  rw [h_lhs_val] at h_lhs_nonneg\n")
		fmt.Fprintf(b, "  have h_pos : (0 : Int) < (%s : Int) * P.phi S.one := Int.mul_pos (by decide) P.phi_one_pos\n", commonDenom.String())
		fmt.Fprintf(b, "  have h_add : (%s : Int) * P.phi S.one + (-%s : Int) * P.phi S.one = 0 := by\n", commonDenom.String(), commonDenom.String())
		b.WriteString("    rw [<- Int.add_mul]\n")
		fmt.Fprintf(b, "    have hz : (%s : Int) + (-%s : Int) = 0 := by decide\n", commonDenom.String(), commonDenom.String())
		b.WriteString("    rw [hz, Int.zero_mul]\n")
		b.WriteString("  have h_lt : (0 : Int) < 0 := by\n")
		b.WriteString("    have h1 := Int.add_lt_add_of_lt_of_le h_pos h_lhs_nonneg\n")
		b.WriteString("    rw [Int.add_zero, h_add] at h1\n")
		b.WriteString("    exact h1\n")
		b.WriteString("  exact Int.lt_irrefl 0 h_lt\n\n")
	}
}

// writeAttainmentTheorems emits an integer-scaled (zero-gcd, pure Int) exact
// Lean 4 kernel check of the finite-dimensional attaining quantum strategy,
// discharging matrix and scalar equalities via soundness-bridged Boolean
// predicates under `decide +kernel`.
func writeAttainmentTheorems(b *strings.Builder, spec *Spec) error {
	att := spec.Attainment
	d1 := big.NewInt(0)
	d2 := big.NewInt(0)
	if len(att.Radicals) >= 1 {
		d1 = att.Radicals[0]
	}
	if len(att.Radicals) >= 2 {
		d2 = att.Radicals[1]
	}

	opDenom := big.NewInt(1)
	var err error
	for _, m := range att.Operators {
		opDenom, err = quadMatDenom(opDenom, m)
		if err != nil {
			return err
		}
	}
	rhoDenom, err := quadMatDenom(big.NewInt(1), att.DensityMatrix)
	if err != nil {
		return err
	}

	b.WriteString(`-- Exact integer-scaled finite-dimensional attaining strategy over Z[a, b] / (a^2 - d1, b^2 - d2)
structure QuadInt where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  deriving DecidableEq

def qiZero : QuadInt := { c0 := 0, c1 := 0, c2 := 0, c3 := 0 }
def qiFromInt (k : Int) : QuadInt := { c0 := k, c1 := 0, c2 := 0, c3 := 0 }

def qiAdd (x y : QuadInt) : QuadInt :=
  { c0 := x.c0 + y.c0, c1 := x.c1 + y.c1, c2 := x.c2 + y.c2, c3 := x.c3 + y.c3 }

def qiScale (s : Int) (x : QuadInt) : QuadInt :=
  { c0 := s * x.c0, c1 := s * x.c1, c2 := s * x.c2, c3 := s * x.c3 }

def qiMul (d1 d2 : Int) (x y : QuadInt) : QuadInt :=
  let d12 := d1 * d2
  let c0 := x.c0 * y.c0 + d1 * (x.c1 * y.c1) + d2 * (x.c2 * y.c2) + d12 * (x.c3 * y.c3)
  let c1 := x.c0 * y.c1 + x.c1 * y.c0 + d2 * (x.c2 * y.c3 + x.c3 * y.c2)
  let c2 := x.c0 * y.c2 + x.c2 * y.c0 + d1 * (x.c1 * y.c3 + x.c3 * y.c1)
  let c3 := x.c0 * y.c3 + x.c3 * y.c0 + x.c1 * y.c2 + x.c2 * y.c1
  { c0 := c0, c1 := c1, c2 := c2, c3 := c3 }

abbrev QIMat := List (List QuadInt)

def qiMatZero (dim : Nat) : QIMat :=
  List.replicate dim (List.replicate dim qiZero)

def qiMatEye (dim : Nat) (scale : Int) : QIMat :=
  (List.range dim).map (fun i => (List.range dim).map (fun j => if i == j then qiFromInt scale else qiZero))

def qiMatTranspose (M : QIMat) : QIMat :=
  match M with
  | [] => []
  | row :: _ => (List.range row.length).map (fun j => M.map (fun r => r.getD j qiZero))

def qiMatAdd (A B : QIMat) : QIMat :=
  List.zipWith (fun rA rB => List.zipWith qiAdd rA rB) A B

def qiMatScale (s : Int) (A : QIMat) : QIMat :=
  A.map (fun row => row.map (qiScale s))

def qiDot (d1 d2 : Int) : List QuadInt -> List QuadInt -> QuadInt
  | [], _ => qiZero
  | _, [] => qiZero
  | x :: xs, y :: ys => qiAdd (qiMul d1 d2 x y) (qiDot d1 d2 xs ys)

def qiMatMul (d1 d2 : Int) (A B : QIMat) : QIMat :=
  let Bt := qiMatTranspose B
  A.map (fun rowA => Bt.map (fun colB => qiDot d1 d2 rowA colB))

def qiMatTrace (A : QIMat) : QuadInt :=
  (List.range A.length).foldl (fun acc i => qiAdd acc ((A.getD i []).getD i qiZero)) qiZero

def intPow (b : Int) : Nat -> Int
  | 0 => 1
  | n + 1 => b * intPow b n

def qiEvalWord (d1 d2 : Int) (dim : Nat) (ops : Nat -> QIMat) : Word -> QIMat
  | [] => qiMatEye dim 1
  | g :: gs => qiMatMul d1 d2 (ops g) (qiEvalWord d1 d2 dim ops gs)

def qiEvalPolyFrom (d1 d2 opDen : Int) (dim maxDeg : Nat) (ops : Nat -> QIMat) : QIMat -> Poly -> QIMat
  | acc, [] => acc
  | acc, (c, w) :: ts =>
    let pad := intPow opDen (maxDeg - w.length)
    qiEvalPolyFrom d1 d2 opDen dim maxDeg ops (qiMatAdd acc (qiMatScale (c * pad) (qiEvalWord d1 d2 dim ops w))) ts

def qiEvalPolyHom (d1 d2 opDen : Int) (dim maxDeg : Nat) (ops : Nat -> QIMat) (p : Poly) : QIMat :=
  qiEvalPolyFrom d1 d2 opDen dim maxDeg ops (qiMatZero dim) p

private def qiEqB (x y : QuadInt) : Bool :=
  (x.c0 == y.c0) && (x.c1 == y.c1) && (x.c2 == y.c2) && (x.c3 == y.c3)

private theorem qiEqB_sound : forall x y, qiEqB x y = true -> x = y
  | { c0 := a0, c1 := a1, c2 := a2, c3 := a3 }, { c0 := b0, c1 := b1, c2 := b2, c3 := b3 }, h => by
    simp only [qiEqB, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1.1, h.1.1.2, h.1.2, h.2]

private def qiRowEqB : List QuadInt -> List QuadInt -> Bool
  | [], [] => true
  | x :: xs, y :: ys => qiEqB x y && qiRowEqB xs ys
  | _, _ => false

private theorem qiRowEqB_sound : forall r1 r2, qiRowEqB r1 r2 = true -> r1 = r2
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    simp only [qiRowEqB, Bool.and_eq_true] at h
    rw [qiEqB_sound x y h.1, qiRowEqB_sound xs ys h.2]

private def qiMatEqB : QIMat -> QIMat -> Bool
  | [], [] => true
  | r1 :: rs1, r2 :: rs2 => qiRowEqB r1 r2 && qiMatEqB rs1 rs2
  | _, _ => false

private theorem qiMatEqB_sound : forall m1 m2, qiMatEqB m1 m2 = true -> m1 = m2
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | r1 :: rs1, r2 :: rs2, h => by
    simp only [qiMatEqB, Bool.and_eq_true] at h
    rw [qiRowEqB_sound r1 r2 h.1, qiMatEqB_sound rs1 rs2 h.2]

`)

	fmt.Fprintf(b, "def attDim : Nat := %d\n", att.Dim)
	fmt.Fprintf(b, "def attD1 : Int := %s\n", renderIntLit(d1))
	fmt.Fprintf(b, "def attD2 : Int := %s\n", renderIntLit(d2))
	fmt.Fprintf(b, "def attOpDen : Int := %s\n", renderIntLit(opDenom))
	fmt.Fprintf(b, "def attRhoDen : Int := %s\n\n", renderIntLit(rhoDenom))

	for i := range spec.Generators {
		s, err := renderScaledQuadMat(att.Operators[i], opDenom)
		if err != nil {
			return err
		}
		fmt.Fprintf(b, "def attOp_%d : QIMat := %s\n", i, s)
	}
	b.WriteString("\ndef attOps (g : Nat) : QIMat :=\n  match g with\n")
	for i := range spec.Generators {
		fmt.Fprintf(b, "  | %d => attOp_%d\n", i, i)
	}
	b.WriteString("  | _ => qiMatZero attDim\n\n")

	rhoStr, err := renderScaledQuadMat(att.DensityMatrix, rhoDenom)
	if err != nil {
		return err
	}
	fmt.Fprintf(b, "def attRho : QIMat := %s\n\n", rhoStr)

	type checkItem struct {
		prop  string
		proof string
	}
	var checks []checkItem

	const (
		matEqProof = "(qiMatEqB_sound _ _ (by decide +kernel))"
		qiEqProof  = "(qiEqB_sound _ _ (by decide +kernel))"
	)

	for i, g := range spec.Generators {
		checks = append(checks, checkItem{
			prop:  fmt.Sprintf("(qiMatTranspose attOp_%d = attOp_%d)", i, g.AdjointIdx),
			proof: matEqProof,
		})
	}

	for i, rel := range spec.Relations {
		_, rTerms, err := scalePolyToInt(rel.Poly)
		if err != nil {
			return err
		}
		deg := maxWordDegree(rel.Poly)
		name := fmt.Sprintf("attRelPoly_%d", i)
		fmt.Fprintf(b, "def %s : Poly := %s\n", name, renderIntPoly(rTerms))
		checks = append(checks, checkItem{
			prop:  fmt.Sprintf("(qiEvalPolyHom attD1 attD2 attOpDen attDim %d attOps %s = qiMatZero attDim)", deg, name),
			proof: matEqProof,
		})
	}

	checks = append(checks,
		checkItem{prop: "(qiMatTranspose attRho = attRho)", proof: matEqProof},
		checkItem{prop: "(qiMatMul attD1 attD2 attRho attRho = qiMatScale attRhoDen attRho)", proof: matEqProof},
		checkItem{prop: "(qiMatTrace attRho = qiFromInt attRhoDen)", proof: qiEqProof},
	)

	objDen, _, err := scalePolyToInt(spec.Objective)
	if err != nil {
		return err
	}
	objDen, err = bigLCM(objDen, spec.Bound.Denom(), MaxBitLen)
	if err != nil {
		return err
	}
	objTerms, err := scalePolyByDenom(spec.Objective, objDen)
	if err != nil {
		return err
	}
	objDeg := maxWordDegree(spec.Objective)
	fmt.Fprintf(b, "def attObjPoly : Poly := %s\n", renderIntPoly(objTerms))
	opDenPowObj := new(big.Int).Exp(opDenom, big.NewInt(int64(objDeg)), nil)
	if opDenPowObj.BitLen() > MaxBitLen {
		return fmt.Errorf("attainment opDen^objDeg exceeds bit limit %d", MaxBitLen)
	}
	objTotalScale := new(big.Int).Mul(rhoDenom, objDen)
	objTotalScale.Mul(objTotalScale, opDenPowObj)
	boundScaled, err := scaledInt(spec.Bound, objTotalScale, MaxBitLen)
	if err != nil {
		return err
	}
	checks = append(checks, checkItem{
		prop:  fmt.Sprintf("(qiMatTrace (qiMatMul attD1 attD2 attRho (qiEvalPolyHom attD1 attD2 attOpDen attDim %d attOps attObjPoly)) = qiFromInt %s)", objDeg, renderIntLit(boundScaled)),
		proof: qiEqProof,
	})

	if att.HasLinearObj {
		linDen, _, err := scalePolyToInt(att.LinearObjective)
		if err != nil {
			return err
		}
		for cIdx := 0; cIdx < 4; cIdx++ {
			linDen, err = bigLCM(linDen, att.LinearValue.C[cIdx].Denom(), MaxBitLen)
			if err != nil {
				return err
			}
		}
		linTerms, err := scalePolyByDenom(att.LinearObjective, linDen)
		if err != nil {
			return err
		}
		linDeg := maxWordDegree(att.LinearObjective)
		fmt.Fprintf(b, "def attLinObjPoly : Poly := %s\n", renderIntPoly(linTerms))
		opDenPowLin := new(big.Int).Exp(opDenom, big.NewInt(int64(linDeg)), nil)
		if opDenPowLin.BitLen() > MaxBitLen {
			return fmt.Errorf("attainment opDen^linDeg exceeds bit limit %d", MaxBitLen)
		}
		linTotalScale := new(big.Int).Mul(rhoDenom, linDen)
		linTotalScale.Mul(linTotalScale, opDenPowLin)
		linValStr, err := renderScaledQuadRat(att.LinearValue, linTotalScale)
		if err != nil {
			return err
		}
		checks = append(checks, checkItem{
			prop:  fmt.Sprintf("(qiMatTrace (qiMatMul attD1 attD2 attRho (qiEvalPolyHom attD1 attD2 attOpDen attDim %d attOps attLinObjPoly)) = %s)", linDeg, linValStr),
			proof: qiEqProof,
		})
	}

	props := make([]string, len(checks))
	for i, c := range checks {
		props[i] = c.prop
	}
	b.WriteString("\n")
	fmt.Fprintf(b, "theorem %s_attainment :\n    %s := by\n", spec.TheoremName, strings.Join(props, " /\\\n    "))
	for i := 0; i < len(checks)-1; i++ {
		fmt.Fprintf(b, "  refine And.intro %s ?_\n", checks[i].proof)
	}
	fmt.Fprintf(b, "  exact %s\n\n", checks[len(checks)-1].proof)
	return nil
}

func maxWordDegree(p NCPoly) int {
	m := 0
	for _, t := range p.Terms {
		if len(t.Word) > m {
			m = len(t.Word)
		}
	}
	return m
}

func quadMatDenom(acc *big.Int, mat QuadMat) (*big.Int, error) {
	var err error
	for _, row := range mat {
		for _, q := range row {
			for k := 0; k < 4; k++ {
				acc, err = bigLCM(acc, q.C[k].Denom(), MaxBitLen)
				if err != nil {
					return nil, err
				}
			}
		}
	}
	return acc, nil
}

func renderScaledQuadRat(q QuadRat, denom *big.Int) (string, error) {
	parts := make([]string, 4)
	for k := 0; k < 4; k++ {
		v, err := scaledInt(q.C[k], denom, MaxBitLen)
		if err != nil {
			return "", err
		}
		parts[k] = renderIntLit(v)
	}
	return fmt.Sprintf("{ c0 := %s, c1 := %s, c2 := %s, c3 := %s }", parts[0], parts[1], parts[2], parts[3]), nil
}

func renderScaledQuadMat(m QuadMat, denom *big.Int) (string, error) {
	rows := make([]string, len(m))
	for i, row := range m {
		cols := make([]string, len(row))
		for j, q := range row {
			s, err := renderScaledQuadRat(q, denom)
			if err != nil {
				return "", err
			}
			cols[j] = s
		}
		rows[i] = "[" + strings.Join(cols, ", ") + "]"
	}
	return "[" + strings.Join(rows, ", ") + "]", nil
}
