package main

import (
	_ "embed"
	"fmt"
	"strconv"
	"strings"
)

// The checker uses only declarations available in Lean's default environment.
// All interval arithmetic is on Nat. Rational products are represented by
// numerator-denominator pairs without division or rational normalization.
const leanTypes = `private structure Slot where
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
  | F (slot r : Nat)
  | V (r : Nat)
  | P (rs : List Nat)
  | G (i j : Nat)
  | J (r : Nat)
  | O (r : Nat) (hs : List Nat)
  | C (cut : List Nat)
  | M (recipients : List Nat)
  | S (ds : List Nat)
  | SP (slot mid : Nat) (l r : ATree)
  | SE (slot : Nat) (l r : ATree)

`

const leanOrdinarySigma = `private def sigmaPP (p : Nat) : Nat -> Nat
  | 0 => 1
  | e + 1 => 1 + p * sigmaPP p e

private def powNat (p : Nat) : Nat -> Nat
  | 0 => 1
  | e + 1 => p * powNat p e

`

const leanSlots = `private def getSlot : List Slot -> Nat -> Option Slot
  | [], _ => none
  | s :: _, 0 => some s
  | _ :: ss, i + 1 => getSlot ss i

private def updateSlot : List Slot -> Nat -> (Slot -> Slot) -> List Slot
  | [], _, _ => []
  | s :: ss, 0, f => f s :: ss
  | s :: ss, i + 1, f => s :: updateSlot ss i f

private def mulPair (a b : Prod Nat Nat) : Prod Nat Nat :=
  (a.1 * b.1, a.2 * b.2)

`

const leanOrdinaryBounds = `private def lowerBound : List Slot -> Prod Nat Nat
  | [] => (1, 1)
  | s :: ss =>
    bif Nat.beq s.q 0 then lowerBound ss
    else mulPair (sigmaPP s.q s.eMin, powNat s.q s.eMin) (lowerBound ss)

private def upperBound : List Slot -> Prod Nat Nat
  | [] => (1, 1)
  | s :: ss =>
    bif Nat.beq s.eMax 0 then mulPair (s.p, s.p - 1) (upperBound ss)
    else mulPair (sigmaPP s.p s.eMax, powNat s.p s.eMax) (upperBound ss)

`

const leanComparisons = `private def isFixed (s : Slot) : Bool :=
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

`

const leanProducts = `private def sortSlots (ss : List Slot) : List Slot :=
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

const leanCore = leanTypes + leanOrdinarySigma + leanSlots + leanOrdinaryBounds + leanComparisons + leanProducts

const leanSteps = `private def primeStep : Nat :=
  bif oddOnly then 2 else 1

private def expStep : Nat :=
  bif evenExps then 2 else 1

private def roundLower (p : Nat) : Nat :=
  bif oddOnly && Nat.beq (p % 2) 0 then p + 1 else p

private def roundUpper (q : Nat) : Nat :=
  bif oddOnly && (!Nat.beq q 0) && Nat.beq (q % 2) 0 then q - 1 else q

`

const leanOrdinaryPropagation = `private def propagateFwd (floorVal : Nat) : List Slot -> Option (List Slot)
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

`

const leanWitnesses = `private def checkLeafN (box : List Slot) (i d : Nat) : Bool :=
  match getSlot box i with
  | none => false
  | some s =>
    (Nat.beq s.p s.q) && (Nat.blt 1 d) &&
    (Nat.blt d s.p) && divides d s.p

private def checkLeafX (box : List Slot) (i : Nat) : Bool :=
  match getSlot box i with
  | none => false
  | some s =>
    __CHECK_LEAF_X__

private def hasDivisorFrom (r d : Nat) : Nat -> Bool
  | 0 => false
  | fuel + 1 =>
    bif Nat.blt r (d * d) then false
    else bif divides d r then true
    else hasDivisorFrom r (d + 2) fuel

private def isOddPrime (r : Nat) : Bool :=
  Nat.ble 3 r && Nat.beq (r % 2) 1 && !(hasDivisorFrom r 3 r)

private def slotRejectsPrime (j r : Nat) (s : Slot) : Bool :=
  Nat.blt r s.p || ((!Nat.beq s.q 0) && Nat.blt s.q r) ||
  (isOddPerfect && Nat.beq j eulerSlot && !(Nat.beq (r % 4) 1))

private def allOtherReject (slot r j : Nat) : List Slot -> Bool
  | [] => true
  | s :: ss =>
    (Nat.beq j slot || slotRejectsPrime j r s) && allOtherReject slot r (j + 1) ss

private def checkLeafF (box : List Slot) (i r : Nat) : Bool :=
  isOddPerfect &&
  match getSlot box i with
  | none => false
  | some s =>
    isFixed s && Nat.blt 0 s.eMin && (!Nat.beq r s.p) &&
    isOddPrime r && divides r (sigmaPP s.p s.eMin) &&
    allOtherReject i r 0 box

private def valOf (r n : Nat) : Nat -> Nat
  | 0 => 0
  | fuel + 1 =>
    bif Nat.blt n r || !(divides r n) then 0
    else 1 + valOf r (n / r) fuel

private def demandOf (r : Nat) : List Slot -> Nat
  | [] => 0
  | s :: ss =>
    let here :=
      bif isFixed s && Nat.blt 0 s.eMin then valOf r (sigmaPP s.p s.eMin) (expCap + 1)
      else 0
    here + demandOf r ss

private def capacityOf (r j cur : Nat) : List Slot -> Option Nat
  | [] => some cur
  | s :: ss =>
    bif slotRejectsPrime j r s then capacityOf r (j + 1) cur ss
    else bif Nat.beq s.eMax 0 then none
    else
      let nextCur := bif Nat.blt cur s.eMax then s.eMax else cur
      capacityOf r (j + 1) nextCur ss

private def checkLeafV (box : List Slot) (r : Nat) : Bool :=
  isOddPerfect && isOddPrime r &&
  match capacityOf r 0 0 box with
  | none => false
  | some cap => Nat.blt cap (demandOf r box)

private def slotAcceptsDemand (j r demand : Nat) (s : Slot) : Bool :=
  !(slotRejectsPrime j r s) && (Nat.beq s.eMax 0 || Nat.ble demand s.eMax)

private def placeFrom (r demand j : Nat) : List Slot -> Option (Prod Nat (List Slot))
  | [] => none
  | s :: ss =>
    bif slotAcceptsDemand j r demand s then some (j + 1, ss)
    else placeFrom r demand (j + 1) ss

private def allPlaceable (box : List Slot) (j : Nat) (rem : List Slot) : List Nat -> Bool
  | [] => true
  | r :: rs =>
    match placeFrom r (demandOf r box) j rem with
    | none => false
    | some (nextJ, nextRem) => allPlaceable box nextJ nextRem rs

private def strictOddPrimes : List Nat -> Bool
  | [] => true
  | [r] => isOddPrime r
  | a :: b :: rest => isOddPrime a && Nat.blt a b && strictOddPrimes (b :: rest)

private def allPositiveDemand (box : List Slot) : List Nat -> Bool
  | [] => true
  | r :: rs => Nat.blt 0 (demandOf r box) && allPositiveDemand box rs

private def checkLeafP (box : List Slot) (rs : List Nat) : Bool :=
  isOddPerfect &&
  Nat.blt 0 rs.length &&
  Nat.ble rs.length (box.length + 1) &&
  strictOddPrimes rs &&
  allPositiveDemand box rs &&
  !(allPlaceable box 0 box rs)

private def mulCap (a b limit : Nat) : Nat :=
  bif Nat.blt limit (a * b) then limit + 1 else a * b

private def powCap (base : Nat) : Nat -> Nat -> Nat -> Nat
  | 0, _, acc => acc
  | e + 1, limit, acc =>
    bif Nat.blt limit acc then limit + 1
    else powCap base e limit (mulCap acc base limit)

private def boxProdBeforeExcluding (i j limit : Nat) : Nat -> List Slot -> Option Nat
  | _, [] => some 1
  | idx, s :: ss =>
    bif Nat.ble j idx then some 1
    else bif Nat.beq idx i then boxProdBeforeExcluding i j limit (idx + 1) ss
    else bif (Nat.beq s.q 0) || (Nat.beq s.eMax 0) then none
    else
      match boxProdBeforeExcluding i j limit (idx + 1) ss with
      | none => none
      | some rest => some (mulCap (powCap s.q s.eMax limit 1) rest limit)

private def capDiv (z q : Nat) : Nat -> Nat -> Nat
  | 0, acc => acc
  | fuel + 1, acc =>
    bif Nat.ble q z then capDiv (z / q) q fuel (acc + 1) else acc

private def seenPair (e b : Nat) : List (Prod Nat Nat) -> Bool
  | [] => false
  | (e0, b0) :: rest => (Nat.beq e e0 && Nat.beq b b0) || seenPair e b rest

private def jointScan (qMin r idx rawSum discount : Nat) (seen : List (Prod Nat Nat)) :
    List Slot -> Option (Prod Nat Nat)
  | [] => some (rawSum, discount)
  | s :: ss =>
    bif Nat.beq idx r then jointScan qMin r (idx + 1) rawSum discount seen ss
    else bif (Nat.beq s.q 0) || (Nat.beq s.eMax 0) then none
    else
      let b := capDiv (sigmaPP s.q s.eMax) qMin (20 * s.eMax + 2) 0
      let isGroup := (Nat.blt 0 b) && (Nat.beq s.eMin s.eMax) &&
        (Nat.ble 4 s.eMin) && (Nat.beq (s.eMin % 2) 0)
      bif isGroup then
        bif seenPair s.eMin b seen then
          jointScan qMin r (idx + 1) (rawSum + b) (discount + 1) seen ss
        else
          jointScan qMin r (idx + 1) (rawSum + b) discount ((s.eMin, b) :: seen) ss
      else
        jointScan qMin r (idx + 1) (rawSum + b) discount seen ss

private def checkLeafJ (box : List Slot) (r : Nat) : Bool :=
  isOddPerfect && Nat.blt r box.length &&
  match getSlot box r with
  | none => false
  | some sr =>
    bif Nat.blt sr.p 3 then false
    else
      match jointScan sr.p r 0 0 0 [] box with
      | none => false
      | some (rawSum, discount) => Nat.blt (rawSum - discount) sr.eMin

private def divOut (h t : Nat) : Nat -> Nat
  | 0 => t
  | fuel + 1 =>
    bif Nat.blt t h || !(Nat.beq (t % h) 0) then t
    else divOut h (t / h) fuel

private def collectSupport (t : Nat) : List Nat -> Prod Nat (List Nat)
  | [] => (t, [])
  | h :: hs =>
    bif Nat.beq (t % h) 0 then
      let t' := divOut h t (expCap + 2)
      let (rem, sup) := collectSupport t' hs
      (rem, h :: sup)
    else
      collectSupport t hs

private def supportOf (t : Nat) (hs : List Nat) : List Nat :=
  bif Nat.ble t 1 then []
  else
    let (rem, sup) := collectSupport t hs
    bif Nat.beq rem 1 then sup else []

private def inNatList (x : Nat) : List Nat -> Bool
  | [] => false
  | y :: ys => Nat.beq x y || inNatList x ys

private def disjointNat (xs ys : List Nat) : Bool :=
  match xs with
  | [] => true
  | x :: rest => !(inNatList x ys) && disjointNat rest ys

private def subsetMod (limit acc : Nat) : List Nat -> Nat
  | [] => acc
  | h :: hs =>
    let next := mulCap acc h limit
    bif Nat.blt limit next then limit + 1
    else subsetMod limit next hs

private structure OrderSrc where
  cap     : Nat
  exp     : Nat
  isGroup : Bool
  sup     : List Nat

private def orderBuildSources (qMin r idx : Nat) (hs : List Nat) :
    List Slot -> Option (List OrderSrc)
  | [] => some []
  | s :: ss =>
    bif Nat.beq idx r then orderBuildSources qMin r (idx + 1) hs ss
    else bif (Nat.beq s.q 0) || (Nat.beq s.eMax 0) then none
    else
      match orderBuildSources qMin r (idx + 1) hs ss with
      | none => none
      | some rest =>
        let b := capDiv (sigmaPP s.q s.eMax) qMin (20 * s.eMax + 2) 0
        let fixedEven := (Nat.beq s.eMin s.eMax) && (Nat.blt 0 s.eMax) &&
          (Nat.beq (s.eMax % 2) 0)
        let sup := bif fixedEven then supportOf (s.eMax + 1) hs else []
        let isGroup := (Nat.blt 0 b) && fixedEven && (Nat.ble 4 s.eMax)
        some ({ cap := b, exp := s.eMax, isGroup := isGroup, sup := sup } :: rest)

private def orderJointScan (chosen : List Nat) (rawSum discount : Nat)
    (seen : List (Prod Nat Nat)) : List OrderSrc -> Prod Nat Nat
  | [] => (rawSum, discount)
  | src :: rest =>
    bif !(src.sup.isEmpty) && disjointNat src.sup chosen then
      orderJointScan chosen rawSum discount seen rest
    else bif src.isGroup then
      bif seenPair src.exp src.cap seen then
        orderJointScan chosen (rawSum + src.cap) (discount + 1) seen rest
      else
        orderJointScan chosen (rawSum + src.cap) discount ((src.exp, src.cap) :: seen) rest
    else
      orderJointScan chosen (rawSum + src.cap) discount seen rest

private def orderCheckSubsets (qMin qMax minExp : Nat) (srcs : List OrderSrc)
    (chosen : List Nat) : List Nat -> Prod Bool Bool
  | [] =>
    let rMinus1 := qMax - 1
    let m := subsetMod rMinus1 2 chosen
    bif Nat.blt rMinus1 m || Nat.ble (rMinus1 / m) ((qMin - 2) / m) then
      (false, true)
    else
      let (rawSum, discount) := orderJointScan chosen 0 0 [] srcs
      (true, Nat.blt (rawSum - discount) minExp)
  | h :: hs =>
    let (ret1, ok1) := orderCheckSubsets qMin qMax minExp srcs chosen hs
    bif !ok1 then (ret1, false)
    else
      let (ret2, ok2) := orderCheckSubsets qMin qMax minExp srcs (h :: chosen) hs
      (ret1 || ret2, ok2)

private def strictOddPrimesBelow (bound : Nat) : List Nat -> Bool
  | [] => true
  | [h] => isOddPrime h && Nat.blt h bound
  | a :: b :: rest =>
    isOddPrime a && Nat.blt a bound && Nat.blt a b && strictOddPrimesBelow bound (b :: rest)

private def checkLeafO (box : List Slot) (r : Nat) (hs : List Nat) : Bool :=
  isOddPerfect && Nat.blt r box.length &&
  Nat.blt 0 hs.length && Nat.ble hs.length 8 &&
  match getSlot box r with
  | none => false
  | some sr =>
    bif (Nat.blt sr.p 3) || (Nat.beq sr.q 0) || (Nat.blt sr.q sr.p) || (Nat.beq sr.eMin 0) then
      false
    else bif !(strictOddPrimesBelow sr.p hs) then false
    else
      match orderBuildSources sr.p r 0 hs box with
      | none => false
      | some srcs =>
        let (retained, ok) := orderCheckSubsets sr.p sr.q sr.eMin srcs [] hs
        retained && ok

private def strictSlotsBelow (n : Nat) : List Nat -> Bool
  | [] => true
  | [j] => Nat.blt j n
  | a :: b :: rest =>
    Nat.blt a n && Nat.blt a b && strictSlotsBelow n (b :: rest)

private def orderHitsInterval (l h d : Nat) : Bool :=
  (Nat.ble l d && Nat.ble d h) ||
  Nat.blt ((l - 2) / (2 * d)) ((h - 1) / (2 * d))

private def orderAllowsFuel (l h : Nat) : Nat -> Nat -> Nat -> Bool
  | 0, _, _ => true
  | fuel + 1, rem, d =>
    bif Nat.ble rem 1 then false
    else bif Nat.blt rem (d * d) then orderHitsInterval l h rem
    else bif Nat.beq (rem % d) 0 then
      orderHitsInterval l h d || orderAllowsFuel l h fuel (divOut d rem (expCap + 2)) (d + 2)
    else
      orderAllowsFuel l h fuel rem (d + 2)

private def orderAllowed (e l h : Nat) : Bool :=
  bif (Nat.beq e 0) || !(Nat.beq (e % 2) 0) || (Nat.blt l 2) || (Nat.beq h 0) || (Nat.blt h l) || (Nat.ble expCap e) then
    true
  else
    orderAllowsFuel l h (expCap + 2) (e + 1) 3

private def edgeExcluded (src dst : Slot) : Bool :=
  let sizeEx := !(Nat.beq src.q 0) && !(Nat.beq src.eMax 0) && Nat.blt (sigmaPP src.q src.eMax) dst.p
  let orderEx := (Nat.beq src.eMin src.eMax) && (Nat.blt 0 src.eMax) &&
    (Nat.beq (src.eMax % 2) 0) && (Nat.ble 2 dst.p) && !(Nat.beq dst.q 0) &&
    (Nat.ble dst.p dst.q) && !(orderAllowed src.eMax dst.p dst.q)
  sizeEx || orderEx

private def cutTargetExcluded (box : List Slot) (src : Slot) : List Nat -> Bool
  | [] => true
  | j :: rest =>
    match getSlot box j with
    | none => false
    | some dst => edgeExcluded src dst && cutTargetExcluded box src rest

private def noIncomingFrom (box : List Slot) (cut : List Nat) (idx : Nat) : List Slot -> Bool
  | [] => true
  | src :: rest =>
    bif inNatList idx cut then
      noIncomingFrom box cut (idx + 1) rest
    else
      cutTargetExcluded box src cut && noIncomingFrom box cut (idx + 1) rest

private def checkLeafC (box : List Slot) (cut : List Nat) : Bool :=
  isOddPerfect && Nat.ble 2 box.length &&
  Nat.blt 0 cut.length && Nat.blt cut.length box.length &&
  strictSlotsBelow box.length cut &&
  noIncomingFrom box cut 0 box

private def finiteM : List Slot -> Bool
  | [] => true
  | s :: ss =>
    Nat.ble 3 s.p && Nat.ble s.p s.q && Nat.ble s.q primeCap &&
    Nat.ble 1 s.eMin && Nat.ble s.eMin s.eMax && Nat.ble s.eMax expCap && finiteM ss

private def rowMaxM (box : List Slot) (src : Slot) (i : Nat) : List Nat -> Nat
  | [] => 0
  | j :: js =>
    let rest := rowMaxM box src i js
    match getSlot box j with
    | none => rest
    | some dst =>
      bif Nat.beq i j || edgeExcluded src dst then rest
      else
        -- sigma < 2 * q^e and 3^20 exceeds primeCap.
        let b := capDiv (sigmaPP src.q src.eMax) dst.p (20 * src.eMax + 2) 0
        bif Nat.blt rest b then b else rest

private def totalsM (box : List Slot) (js : List Nat) (i : Nat) :
    List Slot -> Prod Nat Nat
  | [] => (0, 0)
  | s :: ss =>
    let rest := totalsM box js (i + 1) ss
    let need := bif inNatList i js then s.eMin else 0
    (rowMaxM box s i js + rest.1, need + rest.2)

private def checkLeafM (box : List Slot) (js : List Nat) : Bool :=
  isOddPerfect && Nat.blt 0 js.length && strictSlotsBelow box.length js && finiteM box &&
  let totals := totalsM box js 0 box
  Nat.blt totals.1 totals.2

private def checkLeafG (box : List Slot) (i j : Nat) : Bool :=
  (isOddPerfect || isUnitaryPerfect) &&
  Nat.blt i j && Nat.blt j box.length &&
  match getSlot box j with
  | none => false
  | some sj =>
    let r := box.length - j
    bif Nat.ble sj.p (4 * r) then false
    else
      let limit := (sj.p - 1) / (4 * r)
      match boxProdBeforeExcluding i j limit 0 box with
      | none => false
      | some prodB => Nat.ble prodB limit

`

const leanSubset = `private def properSum (n : Nat) : Nat -> List Nat -> Bool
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

const leanPropagation = leanSteps + leanOrdinaryPropagation + leanWitnesses + leanSubset

//go:embed lean/unitary.lean.in
var leanUnitary string

//go:embed lean/unitary_sound.lean.in
var leanUnitarySound string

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

const leanOddPerfect = `private def checkLeafU (box : List Slot) : Bool :=
  let b := upperBound box
  Nat.blt b.1 (2 * b.2)

private def checkLeafL (box : List Slot) : Bool :=
  let b := lowerBound box
  Nat.blt (2 * b.2) b.1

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
    let nextE := s.eMin + __STEP_EXPR__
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
  | .F i r => checkLeafF box i r
  | .V r => checkLeafV box r
  | .P rs => checkLeafP box rs
  | .G i j => checkLeafG box i j
  | .J r => checkLeafJ box r
  | .O r hs => checkLeafO box r hs
  | .C cut => checkLeafC box cut
  | .M js => checkLeafM box js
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
	case "F":
		return "(ATree.F " + strconv.Itoa(node.Slot) + " " +
			strconv.FormatUint(node.Divisor, 10) + ")"
	case "V":
		return "(ATree.V " + strconv.FormatUint(node.Divisor, 10) + ")"
	case "P":
		parts := make([]string, len(node.Primes))
		for i, r := range node.Primes {
			parts[i] = strconv.FormatUint(r, 10)
		}
		return "(ATree.P [" + strings.Join(parts, ", ") + "])"
	case "G":
		return "(ATree.G " + strconv.Itoa(node.Slot) + " " +
			strconv.FormatUint(node.Divisor, 10) + ")"
	case "J":
		return "(ATree.J " + strconv.Itoa(node.Slot) + ")"
	case "O":
		parts := make([]string, len(node.Primes))
		for i, h := range node.Primes {
			parts[i] = strconv.FormatUint(h, 10)
		}
		return "(ATree.O " + strconv.Itoa(node.Slot) + " [" + strings.Join(parts, ", ") + "])"
	case "C", "M":
		parts := make([]string, len(node.Primes))
		for i, j := range node.Primes {
			parts[i] = strconv.FormatUint(j, 10)
		}
		return "(ATree." + node.Kind + " [" + strings.Join(parts, ", ") + "])"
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
	writeLeanBool(out, "isOddPerfect", spec.Mode == "odd_perfect")
	writeLeanBool(out, "isUnitaryPerfect", spec.Mode == "unitary_perfect")
	eulerSlot := uint64(0)
	if spec.EulerSlot != nil {
		eulerSlot = uint64(*spec.EulerSlot)
	}
	writeLeanNat(out, "eulerSlot", eulerSlot)
	var mods []string
	if spec.Mode == "odd_perfect" {
		mods = append(mods, "4")
		for _, m := range spec.ForbiddenSigmaMods {
			mods = append(mods, strconv.FormatUint(m, 10))
		}
	} else if spec.ForbiddenSigmaMod >= 2 {
		mods = append(mods, strconv.FormatUint(spec.ForbiddenSigmaMod, 10))
	}
	out.WriteString("private def forbiddenMods : List Nat := [")
	out.WriteString(strings.Join(mods, ", "))
	out.WriteString("]\n")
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
	unitary := spec.Mode == "unitary_perfect"
	var body strings.Builder
	if unitary {
		body.WriteString(leanTypes + leanSlots + leanComparisons)
	} else {
		body.WriteString(leanCore)
	}
	writeLeanSpec(&body, spec)
	if spec.SubsetSum {
		fmt.Fprintf(&body, "-- subset-sum divisor cap %d\n", limit)
	}
	if unitary {
		body.WriteString(leanSteps)
		body.WriteString(leanUnitary)
		body.WriteString(leanWitnesses)
	} else {
		body.WriteString(leanPropagation)
		switch spec.Mode {
		case "odd_perfect":
			body.WriteString(leanOddPerfect)
		case "quasi_perfect":
			body.WriteString(leanQuasiPerfect)
		case "odd_weird":
			body.WriteString(leanOddWeird)
		case "ratio_window":
			body.WriteString(leanRatioWindow)
		default:
			return "", 0, fmt.Errorf("unsupported mode %q", spec.Mode)
		}
	}
	xExpr := "(Nat.ble 2 forbiddenMod) && isFixed s && divides forbiddenMod (sigmaPP s.p s.eMin)"
	if spec.Mode == "odd_perfect" {
		xExpr = "isFixed s && forbiddenMods.any (fun m => (Nat.ble 2 m) && divides m (sigmaPP s.p s.eMin))"
	}
	out.WriteString(strings.ReplaceAll(body.String(), "__CHECK_LEAF_X__", xExpr))

	if spec.Mode == "odd_perfect" {
		out.WriteString("private def stepFor (i : Nat) : Nat := bif Nat.beq i eulerSlot then 4 else 2\n\n")
		out.WriteString(strings.ReplaceAll(leanTreeChecker, "__STEP_EXPR__", "stepFor i"))
	} else {
		out.WriteString(strings.ReplaceAll(leanTreeChecker, "__STEP_EXPR__", "expStep"))
	}
	declaration := "theorem " + theorem
	if unitary {
		out.WriteString(leanUnitarySound)
		writeLeanBox(&out, "input", spec.Slots)
		declaration = "private theorem rootChecked"
	}
	boxName := "init"
	if spec.RangeSplit {
		boxName = "root"
	}
	writeLeanBox(&out, boxName, initial)
	if spec.RangeSplit {
		writeRangeProof(&out, spec, initial, root, &packer, declaration)
	} else {
		writeTree(&out, &packer, "root", root)
		fmt.Fprintf(&out, "%s : checkTree initBox rootTree = true := by decide +kernel\n", declaration)
	}
	if unitary {
		fmt.Fprintf(&out, `
theorem %s (xs : List Power) (hx : Inside 0 inputBox xs) :
    (abundance xs).1 = 2 * (abundance xs).2 -> False := by
  have hn : tighten 0 inputBox = %sBox := by decide +kernel
  have h := tighten_sound (Nat.le_refl 0) hx
  rw [hn] at h
  exact tree_sound rootChecked h
`, theorem, boxName)
	}

	if spec.SubsetSum && out.Len() >= maxSubsetBytes {
		return "", 0, fmt.Errorf("subset-sum Lean output is %d bytes, must be below %d", out.Len(), maxSubsetBytes)
	}
	return out.String(), packer.parts, nil
}

// EstimateLeanBytes returns the exact standalone size under default packing.
// Invalid certificates have no emitted representation and return zero.
func EstimateLeanBytes(spec Spec, root *TreeNode) int {
	source, _, err := EmitLean(spec, root, "standalone")
	if err != nil {
		return 0
	}
	return len(source)
}
