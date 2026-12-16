package main

import (
	"fmt"
	"strconv"
	"strings"
)

// The checker uses only declarations available in Lean's default environment.
// All interval arithmetic is on Nat. Rational products are represented by
// numerator-denominator pairs without division or rational normalization.
const leanCore = `private structure Slot where
  p : Nat
  q : Nat
  eMin : Nat
  eMax : Nat
  deriving DecidableEq

private inductive ATree where
  | L
  | U
  | N (slot d : Nat)
  | X (slot : Nat)
  | S (ds : List Nat)
  | SP (slot mid : Nat) (l r : ATree)
  | SE (slot : Nat) (l r : ATree)

private def sigmaPP (p : Nat) : Nat -> Nat
  | 0 => 1
  | e + 1 => 1 + p * sigmaPP p e

private def powNat (p : Nat) : Nat -> Nat
  | 0 => 1
  | e + 1 => p * powNat p e

private def getSlot : List Slot -> Nat -> Option Slot
  | [], _ => none
  | s :: _, 0 => some s
  | _ :: ss, i + 1 => getSlot ss i

private def updateSlot : List Slot -> Nat -> (Slot -> Slot) -> List Slot
  | [], _, _ => []
  | s :: ss, 0, f => f s :: ss
  | s :: ss, i + 1, f => s :: updateSlot ss i f

private def mulPair (a b : Prod Nat Nat) : Prod Nat Nat :=
  (a.1 * b.1, a.2 * b.2)

private def lowerBound : List Slot -> Prod Nat Nat
  | [] => (1, 1)
  | s :: ss =>
    bif Nat.beq s.q 0 then lowerBound ss
    else mulPair (sigmaPP s.q s.eMin, powNat s.q s.eMin) (lowerBound ss)

private def upperBound : List Slot -> Prod Nat Nat
  | [] => (1, 1)
  | s :: ss =>
    bif Nat.beq s.eMax 0 then mulPair (s.p, s.p - 1) (upperBound ss)
    else mulPair (sigmaPP s.p s.eMax, powNat s.p s.eMax) (upperBound ss)

private def isFixed (s : Slot) : Bool :=
  (Nat.beq s.p s.q) && (Nat.beq s.eMin s.eMax)

private def divides (d n : Nat) : Bool := Nat.beq (Nat.gcd d n) d

private theorem divides_sound {d n : Nat} (h : divides d n = true) : Dvd.dvd d n :=
  Nat.gcd_eq_left_iff_dvd.mp (Nat.eq_of_beq_eq_true h)

private theorem fixed_sound {s : Slot} (h : isFixed s = true) :
    And (s.p = s.q) (s.eMin = s.eMax) := by
  simpa only [isFixed, Bool.and_eq_true, Nat.beq_eq] using h

private theorem ble_sound {a b : Nat} (h : Nat.ble a b = true) : a <= b :=
  Nat.le_of_ble_eq_true h

private theorem blt_sound {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.blt_eq.mp h

private def sortSlots (ss : List Slot) : List Slot :=
  ss.filter isFixed ++ ss.filter (fun s => !isFixed s)

private def slotProduct (f : Slot -> Nat) : List Slot -> Nat
  | [] => 1
  | s :: ss => f s * slotProduct f ss

private theorem product_perm (f : Slot -> Nat) {xs ys : List Slot} (h : xs.Perm ys) :
    slotProduct f xs = slotProduct f ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => exact congrArg (fun n => f x * n) ih
  | swap x y l => exact Nat.mul_left_comm (f y) (f x) (slotProduct f l)
  | trans _ _ h1 h2 => exact h1.trans h2

private theorem product_sort (f : Slot -> Nat) (ss : List Slot) :
    slotProduct f (sortSlots ss) = slotProduct f ss :=
  product_perm f (List.filter_append_perm isFixed ss)

private def minimumN := slotProduct (fun s => powNat s.p s.eMin)

private def sigmaProduct := slotProduct (fun s => sigmaPP s.p s.eMin)

`

const leanPropagation = `private def primeStep : Nat :=
  bif oddOnly then 2 else 1

private def expStep : Nat :=
  bif evenExps then 2 else 1

private def roundLower (p : Nat) : Nat :=
  bif oddOnly && Nat.beq (p % 2) 0 then p + 1 else p

private def roundUpper (q : Nat) : Nat :=
  bif oddOnly && (!Nat.beq q 0) && Nat.beq (q % 2) 0 then q - 1 else q

private def propagateFwd (floorVal : Nat) : List Slot -> Option (List Slot)
  | [] => some []
  | s :: ss =>
    let p := roundLower (bif Nat.blt s.p floorVal then floorVal else s.p)
    bif (Nat.blt s.p 2) || (Nat.blt primeCap s.p) ||
       (Nat.blt primeCap s.q) || (Nat.blt primeCap p) ||
       ((!Nat.beq s.q 0) && (Nat.blt s.q p)) then
      none
    else
      match propagateFwd (p + primeStep) ss with
      | none => none
      | some tail => some ({ s with p := p } :: tail)

private def capUpper (q nextQ : Nat) : Nat :=
  bif Nat.beq nextQ 0 then q
  else
    let cap := nextQ - primeStep
    bif (Nat.beq q 0) || (Nat.blt cap q) then cap else q

private def propagateBwd (nextQ : Nat) : List Slot -> Option (List Slot)
  | [] => some []
  | s :: ss =>
    bif (!Nat.beq nextQ 0) && (Nat.ble nextQ primeStep) then
      none
    else
      let q := roundUpper (capUpper s.q nextQ)
      bif (!Nat.beq q 0) && (Nat.blt q s.p) then
        none
      else
        match propagateBwd q ss with
        | none => none
        | some tail => some ({ s with q := q } :: tail)

private def propagateBox (box : List Slot) : Option (List Slot) :=
  match propagateFwd 0 box with
  | none => none
  | some forward =>
    match propagateBwd 0 forward.reverse with
    | none => none
    | some backward => some backward.reverse

private def checkLeafN (box : List Slot) (i d : Nat) : Bool :=
  match getSlot box i with
  | none => false
  | some s =>
    (Nat.beq s.p s.q) && (Nat.blt 1 d) &&
    (Nat.blt d s.p) && divides d s.p

private def checkLeafX (box : List Slot) (i : Nat) : Bool :=
  match getSlot box i with
  | none => false
  | some s =>
    (Nat.ble 2 forbiddenMod) && isFixed s &&
    divides forbiddenMod (sigmaPP s.p s.eMin)

private def properSum (n : Nat) : Nat -> List Nat -> Bool
  | _, [] => true
  | prev, d :: ds =>
    Nat.blt 0 d && Nat.blt d prev && divides d n && properSum n d ds

private def checkLeafS (box : List Slot) (ds : List Nat) : Bool :=
  let n := minimumN (sortSlots box)
  subsetEnabled && box.all isFixed && properSum n n ds && Nat.beq ds.sum n

private def ProperDivisors (n : Nat) : Nat -> List Nat -> Prop
  | _, [] => True
  | prev, d :: ds =>
    And (And (And (0 < d) (d < prev)) (Dvd.dvd d n)) (ProperDivisors n d ds)

private theorem properSum_sound {n prev : Nat} {ds : List Nat}
    (h : properSum n prev ds = true) : ProperDivisors n prev ds := by
  induction ds generalizing prev with
  | nil => exact True.intro
  | cons d ds ih =>
    simp only [properSum, Bool.and_eq_true] at h
    exact And.intro (And.intro (And.intro (blt_sound h.1.1.1) (blt_sound h.1.1.2))
      (divides_sound h.1.2)) (ih h.2)

private theorem subset_sound {box : List Slot} {ds : List Nat}
    (h : checkLeafS box ds = true) :
    And (ProperDivisors (minimumN box) (minimumN box) ds) (ds.sum = minimumN box) := by
  simp only [checkLeafS, minimumN, product_sort, Bool.and_eq_true, Nat.beq_eq] at h
  exact And.intro (properSum_sound h.1.2) h.2

`

const leanQuasiPerfect = `private def checkLeafU (box : List Slot) : Bool :=
  let b := upperBound box
  Nat.ble b.1 (2 * b.2)

private def checkLeafL (box : List Slot) : Bool :=
  let b := lowerBound box
  let n := minimumN (sortSlots box)
  Nat.blt ((2 * n + 1) * b.2) (b.1 * n)

`

const leanOddWeird = `private def checkLeafU (box : List Slot) : Bool :=
  let b := upperBound box
  Nat.blt b.1 (2 * b.2)

private def checkLeafL (box : List Slot) : Bool :=
  let fixed := (sortSlots box).takeWhile isFixed
  Nat.blt 0 fixed.length && Nat.blt fixed.length box.length &&
  Nat.ble (2 * minimumN fixed) (sigmaProduct fixed)

`

const leanRatioWindow = `private def checkLeafU (box : List Slot) : Bool :=
  let b := upperBound box
  Nat.blt (b.1 * targetLoDen) (targetLoNum * b.2)

private def checkLeafL (box : List Slot) : Bool :=
  let b := lowerBound box
  (Nat.blt 0 targetHiNum) &&
  Nat.blt (targetHiNum * b.2) (b.1 * targetHiDen)

`

const leanTreeChecker = `private def splitPrime (box : List Slot) (i mid : Nat) :
    Option (Prod (List Slot) (List Slot)) :=
  match getSlot box i with
  | none => none
  | some s =>
    bif (Nat.blt mid s.p) || (Nat.ble primeCap mid) ||
       ((!Nat.beq s.q 0) && (Nat.ble s.q mid)) then
      none
    else
      let left := updateSlot box i (fun a => { a with q := mid })
      let right := updateSlot box i (fun a => { a with p := mid + 1 })
      match propagateBox left with
      | none => none
      | some l =>
        match propagateBox right with
        | none => none
        | some r => some (l, r)

private def splitExponent (box : List Slot) (i : Nat) :
    Option (Prod (List Slot) (List Slot)) :=
  match getSlot box i with
  | none => none
  | some s =>
    let nextE := s.eMin + expStep
    bif (Nat.blt s.eMin 1) || (Nat.blt expCap nextE) ||
       ((!Nat.beq s.eMax 0) && (Nat.blt s.eMax nextE)) then
      none
    else
      let left := updateSlot box i (fun a => { a with eMax := a.eMin })
      let right := updateSlot box i (fun a => { a with eMin := nextE })
      some (left, right)

private def checkTree (box : List Slot) (t : ATree) : Bool :=
  match t with
  | .L => checkLeafL box
  | .U => checkLeafU box
  | .N i d => checkLeafN box i d
  | .X i => checkLeafX box i
  | .S ds => checkLeafS box ds
  | .SP i mid l r =>
    match splitPrime box i mid with
    | none => false
    | some children =>
      checkTree children.1 l && checkTree children.2 r
  | .SE i l r =>
    match splitExponent box i with
    | none => false
    | some children =>
      checkTree children.1 l && checkTree children.2 r
termination_by structural t

`

// leanTreePacker serializes in postorder so each named part refers only to
// declarations already emitted. Every expression is ASCII, hence byte and
// character thresholds coincide.
type leanTreePacker struct {
	threshold int
	parts     int
	defs      strings.Builder
	witnesses []string // verified S occurrences in traversal order, including shared nodes
}

func (p *leanTreePacker) child(expr string) string {
	if len(expr) <= p.threshold {
		return expr
	}
	name := "part_" + strconv.Itoa(p.parts)
	p.parts++
	p.defs.WriteString("private def ")
	p.defs.WriteString(name)
	p.defs.WriteString(" : ATree := ")
	p.defs.WriteString(expr)
	p.defs.WriteString("\n\n")
	return name
}

// expression is called only after independent verification has established
// the node kinds, required children, field ranges, node count and depth.
func (p *leanTreePacker) expression(node *TreeNode) string {
	switch node.Kind {
	case "L":
		return "ATree.L"
	case "U":
		return "ATree.U"
	case "N":
		return "(ATree.N " + strconv.Itoa(node.Slot) + " " +
			strconv.FormatUint(node.Divisor, 10) + ")"
	case "X":
		return "(ATree.X " + strconv.Itoa(node.Slot) + ")"
	case "S":
		w := p.witnesses[0]
		p.witnesses = p.witnesses[1:]
		return "(ATree.S [" + w + "])"
	case "SP", "SE":
		left := p.child(p.expression(node.Left))
		right := p.child(p.expression(node.Right))

		var expr strings.Builder
		expr.Grow(len(left) + len(right) + 48)
		expr.WriteString("(ATree.")
		expr.WriteString(node.Kind)
		expr.WriteByte(' ')
		expr.WriteString(strconv.Itoa(node.Slot))
		if node.Kind == "SP" {
			expr.WriteByte(' ')
			expr.WriteString(strconv.FormatUint(node.Mid, 10))
		}
		expr.WriteByte(' ')
		expr.WriteString(left)
		expr.WriteByte(' ')
		expr.WriteString(right)
		expr.WriteByte(')')
		return expr.String()
	default:
		// VerifyTree rejects this case before serialization.
		return ""
	}
}

func writeLeanNat(out *strings.Builder, name string, value uint64) {
	out.WriteString("private def ")
	out.WriteString(name)
	out.WriteString(" : Nat := ")
	out.WriteString(strconv.FormatUint(value, 10))
	out.WriteByte('\n')
}

func writeLeanBool(out *strings.Builder, name string, value bool) {
	out.WriteString("private def ")
	out.WriteString(name)
	out.WriteString(" : Bool := ")
	out.WriteString(strconv.FormatBool(value))
	out.WriteByte('\n')
}

func writeLeanSpec(out *strings.Builder, spec Spec) {
	writeLeanBool(out, "oddOnly", spec.OddOnly)
	writeLeanBool(out, "evenExps", spec.EvenExps)
	writeLeanBool(out, "subsetEnabled", spec.SubsetSum)
	writeLeanNat(out, "primeCap", maxPrimeBound)
	writeLeanNat(out, "expCap", maxExpBound)
	writeLeanNat(out, "forbiddenMod", spec.ForbiddenSigmaMod)
	if spec.Mode == "ratio_window" {
		writeLeanNat(out, "targetLoNum", spec.TargetLoNum)
		writeLeanNat(out, "targetLoDen", spec.TargetLoDen)
		writeLeanNat(out, "targetHiNum", spec.TargetHiNum)
		writeLeanNat(out, "targetHiDen", spec.TargetHiDen)
	}
	out.WriteByte('\n')
}

func writeLeanBox(out *strings.Builder, name string, box []SlotBound) {
	fmt.Fprintf(out, "private def %sBox : List Slot := [\n", name)
	for i, b := range box {
		out.WriteString("  { p := ")
		out.WriteString(strconv.FormatUint(b.MinPrime, 10))
		out.WriteString(", q := ")
		out.WriteString(strconv.FormatUint(b.MaxPrime, 10))
		out.WriteString(", eMin := ")
		out.WriteString(strconv.FormatUint(b.MinExp, 10))
		out.WriteString(", eMax := ")
		out.WriteString(strconv.FormatUint(b.MaxExp, 10))
		out.WriteString(" }")
		if i+1 != len(box) {
			out.WriteByte(',')
		}
		out.WriteByte('\n')
	}
	out.WriteString("]\n\n")
}

func writeTree(out *strings.Builder, p *leanTreePacker, name string, root *TreeNode) {
	expr := p.expression(root)
	out.WriteString(p.defs.String())
	p.defs.Reset()
	fmt.Fprintf(out, "private def %sTree : ATree := %s\n\n", name, expr)
}

// EmitLean emits a self-contained Lean certificate and returns the number
// of named subtree declarations introduced by automatic packing.
func EmitLean(spec Spec, root *TreeNode, wrapper string) (string, int, error) {
	return EmitLeanWithThreshold(spec, root, wrapper, packSubtreeCharThreshold)
}

// EmitLeanWithThreshold permits a smaller packing threshold for testing.
// Neither the wrapper nor any other caller-provided string is interpolated
// into Lean source without first being selected from a fixed allowlist.
func EmitLeanWithThreshold(spec Spec, root *TreeNode, wrapper string, packThreshold int) (string, int, error) {
	var theorem string
	switch wrapper {
	case "standalone":
		theorem = "AbundanceTreeCert.certificate"
	case "oma":
		theorem = "OMA.solution"
	default:
		return "", 0, fmt.Errorf("unsupported Lean wrapper %q", wrapper)
	}
	if packThreshold < 1 {
		return "", 0, fmt.Errorf("packing threshold must be positive")
	}

	if !spec.SubsetSum {
		return emitAtCap(spec, root, wrapper, theorem, packThreshold, 0)
	}
	var last error
	for _, limit := range divisorCaps {
		src, parts, err := emitAtCap(spec, root, wrapper, theorem, packThreshold, limit)
		if err == nil {
			return src, parts, nil
		}
		last = err
	}
	return "", 0, fmt.Errorf("no usable subset-sum cap: %w", last)
}

func emitAtCap(spec Spec, root *TreeNode, wrapper, theorem string, packThreshold, limit int) (string, int, error) {
	packer := leanTreePacker{threshold: packThreshold}
	witnessBytes := 0
	_, err := verifyTree(spec, root, func(box []SlotBound) bool {
		ds, ok := subsetWitness(box, limit)
		if !ok {
			return false
		}
		terms := make([]string, len(ds))
		for i, d := range ds {
			terms[i] = d.String()
		}
		w := strings.Join(terms, ", ")
		witnessBytes += len(w)
		if witnessBytes >= maxSubsetBytes {
			return false
		}
		packer.witnesses = append(packer.witnesses, w)
		return true
	})
	if err != nil {
		return "", 0, fmt.Errorf("cannot emit unverified certificate: %w", err)
	}

	// The root checker takes an already propagated box. Use precisely the
	// same normalization as VerifyTree, including finite bounds inferred
	// from later coordinates.
	initial, ok := propagateBox(spec.Slots, spec.OddOnly)
	if !ok {
		return "", 0, fmt.Errorf("cannot emit an empty initial box")
	}

	var out strings.Builder
	out.WriteString(leanCore)
	writeLeanSpec(&out, spec)
	if spec.SubsetSum {
		fmt.Fprintf(&out, "-- subset-sum divisor cap %d\n", limit)
	}
	out.WriteString(leanPropagation)

	switch spec.Mode {
	case "quasi_perfect":
		out.WriteString(leanQuasiPerfect)
	case "odd_weird":
		out.WriteString(leanOddWeird)
	case "ratio_window":
		out.WriteString(leanRatioWindow)
	default:
		return "", 0, fmt.Errorf("unsupported mode %q", spec.Mode)
	}

	out.WriteString(leanTreeChecker)
	if spec.RangeSplit {
		writeLeanBox(&out, "root", initial)
		writeRangeProof(&out, spec, initial, root, &packer, theorem)
	} else {
		writeLeanBox(&out, "init", initial)
		writeTree(&out, &packer, "root", root)
		fmt.Fprintf(&out, "theorem %s : checkTree initBox rootTree = true := by decide +kernel\n", theorem)
	}

	if spec.SubsetSum && out.Len() >= maxSubsetBytes {
		return "", 0, fmt.Errorf("subset-sum Lean output is %d bytes, must be below %d", out.Len(), maxSubsetBytes)
	}
	if wrapper == "oma" && out.Len() > maxOMALeanBytes {
		return "", 0, fmt.Errorf("OMA Lean output is %d bytes, exceeding limit %d",
			out.Len(), maxOMALeanBytes)
	}
	return out.String(), packer.parts, nil
}

// EstimateLeanBytes returns the exact standalone size under default packing.
// The standalone theorem name is longer than the OMA theorem name, so this
// is also a conservative OMA estimate. Invalid certificates have no emitted
// representation and return zero.
func EstimateLeanBytes(spec Spec, root *TreeNode) int {
	source, _, err := EmitLean(spec, root, "standalone")
	if err != nil {
		return 0
	}
	return len(source)
}
