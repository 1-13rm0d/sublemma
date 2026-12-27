module

public import Sensitivity2144208.PairedCert
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod

@[expose] public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Lean2144209.Graph212
open Lean2144209.Numeric

def paleyMoment (k : Nat) : Nat :=
  match k with
  | 0 => 2699
  | 1 => 1349
  | 2 => 674
  | _ => 349

def paleyCycleCap : Nat := 1372

def momentCap (h q k : Nat) : Nat :=
  if k ≤ h-q then h.choose k * paleyMoment k / (h-q).choose k else 2699

def quadCapAt (h q a : Nat) : Nat :=
  if a + 1 < h - q then
    (674 * h * (h - 1) + 2699 * a * (a + 1) - 2 * a * 1349 * h) / ((h - q - a) * (h - q - a - 1))
  else 2699

def quadMomentCap (h q : Nat) : Nat :=
  (List.range (h - q)).foldl (fun acc a => min acc (quadCapAt h q a)) 2699

def directCap (h q : Nat) : Nat :=
  min (2699-h) (min (momentCap h q 1) (min (momentCap h q 2) (min (momentCap h q 3) (quadMomentCap h q))))

def paleyCap : Nat → Nat → Nat
  | 0, q => directCap 0 q
  | h+1, q => min (directCap (h+1) q) (paleyCap h q)

end Lean2144209.Graph212

namespace Lean2144209.Unary212
open Lean2144209.Numeric

structure Spec where
  soft : Nat
  hard : Nat
  quota : Nat
  target : Nat → Nat

end Lean2144209.Unary212

namespace Lean2144209.Unary212
open Lean2144209.Numeric

def intervalEntry (k : Nat) (table : Nat → Nat → Nat) (i j : Nat) : Nat :=
  if 0 < i ∧ i ≤ j ∧ j ≤ k then table (i - 1) (j - 1) else 0

def lossCutoff (weak : Spec) (r b : Nat) : Nat :=
  if b = weak.quota ∨ r < weak.target (b+1) then weak.soft else weak.hard

def lossFee (k D : Nat) (up down : Nat → Nat → Nat) (weak strong : Spec)
    (r m b : Nat) : Nat :=
  let cutoff := lossCutoff weak r b
  intervalEntry k down (weak.target b) r +
    (D-m) * intervalEntry k up strong.soft cutoff +
    (m-b) * intervalEntry k up (min weak.soft strong.hard) cutoff +
    b * intervalEntry k up strong.hard weak.hard

def lossState (weak strong : Spec) (r m b : Nat) : Prop :=
  strong.target m ≤ r ∧ (strong.soft = strong.hard → m = 0) ∧
    weak.target b ≤ r ∧ b ≤ m ∧ (strong.soft = weak.soft → b = m) ∧
    (strong.hard ≤ weak.soft → b = 0)

instance {a b : Spec} {r m c : Nat} : Decidable (lossState a b r m c) := by
  unfold lossState
  infer_instance

def lossRaw (k D : Nat) (up down : Nat → Nat → Nat) (weak strong : Spec) : Nat :=
  (Finset.univ : Finset (Fin k)).sup fun r =>
    (Finset.univ : Finset (Fin (strong.quota+1))).sup fun m =>
      (Finset.univ : Finset (Fin (weak.quota+1))).sup fun b =>
        if lossState weak strong (r.val+1) m b then
          lossFee k D up down weak strong (r.val+1) m b
        else 0

def lossIntervals {ko : Nat} (i j : Fin ko) : Finset (Fin ko × Fin ko) :=
  Finset.univ.filter fun p => i ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ j

end Lean2144209.Unary212

namespace Lean2144209.Numeric212
open Lean2144209.Numeric

def unarySpecs (i : Fin 12) : Unary212.Spec :=
  let e := unaryEntries i
  ⟨e.soft, e.hard, e.quota, fun d => e.targets.getD d 13⟩

def unaryRise (t r target : Nat) : Nat := up t r (target - 1)

def unaryDrop (t threshold r : Nat) : Nat := Unary212.intervalEntry 12 (down t) threshold r

def unaryTail (t threshold base : Nat) : Nat :=
  maxN (13 - base) fun off => unaryDrop t threshold (base + off)

def ordinaryLow (t : Nat) (a c : Unary212.Spec) : Nat :=
  maxN (min (a.target 0) (c.target 0)) fun r =>
    if r < c.soft then unaryRise t r (c.target 0) else 0

def ordinaryHigh (t : Nat) (a c : Unary212.Spec) : Nat :=
  maxN (min (a.target 0) (c.target 0)) fun r =>
    if c.soft ≤ r then unaryRise t r (c.target 0) else 0

def ordinaryMarked (t : Nat) (a c : Unary212.Spec) : Nat :=
  maxN (min (a.target 0) (c.target 0)) fun r =>
    let fee := unaryRise t r (c.target 0)
    if c.soft ≤ r ∧ fee ≠ 0 then
      fee + (if a.soft ≤ r then unaryDrop t c.soft r else 0)
    else 0

def ordinaryExternal (t : Nat) (a c : Unary212.Spec) : Nat := unaryTail t c.soft a.soft

def ordinaryInternal (t : Nat) (a c : Unary212.Spec) : Nat :=
  unaryTail t c.soft (max a.soft (c.target 0))

def ordinaryCap (q m u e : Nat) : Nat :=
  let cap := Graph212.paleyCap (m+u+e) q
  if q = 1 ∧ m = 0 ∧ u = 3 ∧ e = 0 then min cap Graph212.paleyCycleCap else cap

def OrdinaryFeasible (q Q high m u e : Nat) : Prop :=
  m ≤ 2*Q+3 ∧ (q ≠ Q → m = 0) ∧ u ≤ 2*Q+1 ∧ (high = 0 → u = 0) ∧
  m.choose 2 ≤ m*(Q+1) ∧ (m+u).choose 2+e ≤ m*(Q+1)+u*Q ∧
  e ≤ m*(Q+1)-m.choose 2 ∧ m*(Q+1)-m.choose 2 ≤ m*(u+e)

instance (q Q high m u e : Nat) : Decidable (OrdinaryFeasible q Q high m u e) := by
  unfold OrdinaryFeasible
  infer_instance

def ordinaryState (t : Nat) (a c : Unary212.Spec) (m u e : Nat) : Nat :=
  let tr := m.choose 2
  let remaining := m*(c.quota+1)-tr
  let high := ordinaryHigh t a c
  ordinaryCap c.quota m u e * ordinaryLow t a c + u*high +
    min u (remaining-e)*(ordinaryMarked t a c-high) +
    min m tr * ordinaryInternal t a c + e*ordinaryExternal t a c

def ordinaryRaw (t : Nat) (a c : Unary212.Spec) : Nat :=
  let Q := c.quota
  let high := ordinaryHigh t a c
  maxN (2*Q+4) fun m => maxN (2*Q+2) fun u =>
    maxN (m*(Q+1)-m.choose 2+1) fun e =>
      if OrdinaryFeasible a.quota Q high m u e then ordinaryState t a c m u e else 0

end Lean2144209.Numeric212

namespace Lean2144209.Numeric212
open Lean2144209.Numeric

def warmHard (c : Unary212.Spec) (d b0 b1 : Nat) : Nat :=
  (if 0 < d ∧ c.hard ≤ b0 then 1 else 0) + (if 1 < d ∧ c.hard ≤ b1 then 1 else 0)

def warmOwnTarget (c : Unary212.Spec) (r d z : Nat) : Nat :=
  if z = 0 ∧ d ≤ c.quota ∧ r < c.target d then c.target d else 0

def warmGuardCutoff (c : Unary212.Spec) (r d z b : Nat) : Nat :=
  if 0 < d ∧ z = (if c.hard ≤ b then 1 else 0) then
    if z = 1 ∧ d ≤ c.quota ∧ c.target d ≤ r then c.hard
    else if c.target (d-1) ≤ r then c.soft else 0
  else 0

structure WarmState where
  own : Nat
  cut0 : Nat
  cut1 : Nat
  hardCount : Nat
  live : Bool
  deriving Inhabited

def warmState (t : Nat) (a c : Unary212.Spec) (r d b0 b1 : Nat) : WarmState :=
  let z := warmHard c d b0 b1
  let b : Nat := (if 0 < d ∧ a.soft ≤ b0 then 1 else 0) + (if 1 < d ∧ a.soft ≤ b1 then 1 else 0)
  let old : Prop := warmHard a d b0 b1 = 0 ∧ b ≤ a.quota ∧ a.target b ≤ r
  let target := warmOwnTarget c r d z
  let own := if target = 0 then 0 else unaryRise t r target
  let cut0 := if 0 < d then warmGuardCutoff c r d z b0 else 0
  let cut1 := if 1 < d then warmGuardCutoff c r d z b1 else 0
  let usable : Prop := d ≤ c.quota+1 ∧ z ≤ 1 ∧
    (if 0 < d then c.soft ≤ b0 else b0 = 0) ∧ (if 1 < d then c.soft ≤ b1 else b1 = 0) ∧
    ¬ old ∧ (own ≠ 0 ∨ cut0 ≠ 0 ∨ cut1 ≠ 0)
  ⟨own, cut0, cut1, z, decide usable⟩

structure WarmSummary where
  low : Nat
  middle : Nat
  external : Nat
  noHard : Nat → Option Nat
  oneHard : Nat → Bool
  donorCutoff : Nat → Nat

def zeroWarmSummary : WarmSummary := ⟨0, 0, 0, fun _ => none, fun _ => false, fun _ => 0⟩

def warmStateBill (t b0 b1 : Nat) (v : WarmState) : Nat :=
  v.own + unaryDrop t v.cut0 b0 + unaryDrop t v.cut1 b1

def WarmSummary.Bounds (w : WarmSummary) (t : Nat) (c : Unary212.Spec)
    (r b0 b1 : Nat) (v : WarmState) : Prop :=
  (r < c.soft → v.cut0 = 0 ∧ v.cut1 = 0 ∧ v.own ≤ w.low) ∧
  (c.soft ≤ r → r < c.hard → v.cut0 = 0 ∧ v.cut1 = 0 ∧ v.own ≤ w.middle) ∧
  (c.hard ≤ r → v.hardCount = 0 → ∃ n ∈ w.noHard r, warmStateBill t b0 b1 v ≤ n) ∧
  (c.hard ≤ r → v.hardCount = 1 → w.oneHard r = true ∧ warmStateBill t b0 b1 v ≤ w.external) ∧
  (v.hardCount = 1 → v.cut0 ≤ w.donorCutoff b0 ∧ v.cut1 ≤ w.donorCutoff b1)

instance (w : WarmSummary) (t : Nat) (c : Unary212.Spec) (r b0 b1 : Nat) (v : WarmState) :
    Decidable (w.Bounds t c r b0 b1 v) := by
  unfold WarmSummary.Bounds
  infer_instance

def warmOK (t : Nat) (a c : Unary212.Spec) (w : WarmSummary) : Bool :=
  (allN 13 fun r => w.donorCutoff r ≤ r) &&
    allN 13 fun r => allN 3 fun d => allN 13 fun b0 => allN 13 fun b1 =>
      let v := warmState t a c r d b0 b1
      !v.live || decide (w.Bounds t c r b0 b1 v)

def warmMidCap (Q heads : Nat) : Nat :=
  maxN (2*Q+2) fun n =>
    if (n+heads).choose 2 ≤ Q*n+(Q+1)*heads then n else 0

def warmLowerBill (w : WarmSummary) (Q heads donors : Nat) : Nat :=
  let cap := Graph212.paleyCap (heads+donors) 0
  cap*w.low + min (warmMidCap Q heads) cap*(w.middle-w.low)

def warmStandalone (w : WarmSummary) : Nat := maxN 13 (fun r => (w.noHard r).getD 0)

def warmPaired (t : Nat) (w : WarmSummary) : Nat := maxN 13 fun r =>
  match w.noHard r with
  | none => 0
  | some fee => fee + unaryDrop t (w.donorCutoff r) r

def warmInternal (t : Nat) (w : WarmSummary) : Nat := maxN 13 fun r =>
  if w.oneHard r then unaryDrop t (w.donorCutoff r) r else 0

def hasWarmP (w : WarmSummary) : Bool := (List.range 13).any fun r => (w.noHard r).isSome

def hasWarmG (w : WarmSummary) : Bool := (List.range 13).any w.oneHard

def warmRaw (t Q : Nat) (w : WarmSummary) : Nat :=
  let lo := warmLowerBill w Q
  let p0 := warmStandalone w
  let p1 := warmPaired t w
  let int := warmInternal t w
  let ext := w.external
  let P := hasWarmP w
  let G := hasWarmG w
  max (lo 0 0) (max (if P then lo 1 0+p0 else 0)
    (if G then max (lo 1 1+ext) (max (lo 2 1+ext+int)
      (max (lo 3 0+3*int) (if P then lo 2 0+p1 else 0))) else 0))

end Lean2144209.Numeric212

namespace Lean2144209.Numeric212
open Lean2144209.Numeric

def unaryGainBound (t a c : Nat) : Nat :=
  match 144*t+12*a+c with
  | 0 => 2897532225845165
  | 1 => 1081216069434
  | 5 => 127562680042
  | 7 => 126501493036
  | 13 => 504288983522982
  | 14 => 5448188569826
  | 15 => 3278687751786
  | 16 => 1450096483612
  | 17 => 973623517918
  | 18 => 127562680042
  | 19 => 126501493036
  | 26 => 302980794993538
  | 27 => 3278687751786
  | 28 => 1450096483612
  | 29 => 973623517918
  | 30 => 127562680042
  | 31 => 126501493036
  | 39 => 151927526804955
  | 40 => 1450096483612
  | 41 => 973623517918
  | 42 => 127562680042
  | 43 => 126501493036
  | 52 => 50692450247813
  | 53 => 50569706284119
  | 55 => 126501493036
  | 65 => 100826037554360
  | 67 => 126501493036
  | 78 => 100826037554360
  | 79 => 50309852868161
  | 80 => 126501493036
  | 91 => 50309852868161
  | 93 => 1032946225576
  | 95 => 937382397573
  | 104 => 100550259794205
  | 105 => 1032946225576
  | 107 => 937382397573
  | 117 => 50293928523965
  | 119 => 1785278735079
  | 130 => 100518411105815
  | 131 => 1785278735079
  | 143 => 50278004179770
  | _ => 0

def unaryLossBound (t a c : Nat) : Nat :=
  match 144*t+12*a+c with
  | 0 => 1302084207687832
  | 1 => 279693993148
  | 13 => 1399591256013357
  | 14 => 149751748836439
  | 18 => 8689094424135
  | 26 => 1400519814339640
  | 27 => 149751748836439
  | 30 => 8689094424135
  | 39 => 1401448372665923
  | 40 => 149751748836439
  | 42 => 8689094424135
  | 52 => 1402376930992206
  | 53 => 150466673797376
  | 54 => 10332047744742
  | 55 => 9404019385072
  | 65 => 4149580946524494
  | 66 => 3875165711130665
  | 67 => 9404019385072
  | 78 => 4352085082588874
  | 79 => 4151501407242767
  | 80 => 34474405703831
  | 81 => 26377227764534
  | 91 => 4151501407242767
  | 92 => 227811868580722
  | 93 => 219714690641425
  | 104 => 8499340454690600
  | 105 => 684362622939780
  | 106 => 235401621849382
  | 117 => 8502412532324252
  | 118 => 652824430336863
  | 119 => 647334350885159
  | 130 => 14240494709772810
  | 131 => 1336015851648498
  | 143 => 14244573613094602
  | _ => 0

def warmEntries : Nat → Nat × Nat × Nat × Array Nat × Array Bool × Array Nat
  | 5 => (46869764, 400598766, 0, #[0, 0, 0, 0, 0, 0, 400598767, 0, 0, 0, 0, 0, 0], #[false, false, false, false, false, false, false, false, false, false, false, false, false], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 7 => (46869764, 0, 0, #[0, 0, 0, 0, 0, 400598767, 400598767, 0, 0, 0, 0, 0, 0], #[false, false, false, false, false, false, false, false, false, false, false, false, false], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 16 => (400598766, 0, 0, #[0, 0, 0, 0, 0, 0, 400598767, 909688748279, 0, 0, 0, 0, 0], #[false, false, false, false, false, false, false, false, false, false, false, false, false], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 17 => (46869764, 400598766, 0, #[0, 0, 0, 0, 0, 0, 400598767, 909688748279, 0, 0, 0, 0, 0], #[false, false, false, false, false, false, false, false, false, false, false, false, false], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 18 => (46869764, 400598766, 0, #[0, 0, 0, 0, 0, 0, 400598767, 16820718381, 0, 0, 0, 0, 0], #[false, false, false, false, false, false, false, false, false, false, false, false, false], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 19 => (46869764, 0, 0, #[0, 0, 0, 0, 0, 400598767, 400598767, 16820718381, 0, 0, 0, 0, 0], #[false, false, false, false, false, false, false, false, false, false, false, false, false], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 28 => (400598766, 0, 0, #[0, 0, 0, 0, 0, 0, 400598767, 909688748279, 0, 0, 0, 0, 0], #[false, false, false, false, false, false, false, false, false, false, false, false, false], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 29 => (46869764, 400598766, 0, #[0, 0, 0, 0, 0, 0, 400598767, 909688748279, 0, 0, 0, 0, 0], #[false, false, false, false, false, false, false, false, false, false, false, false, false], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 30 => (46869764, 400598766, 0, #[0, 0, 0, 0, 0, 0, 400598767, 16820718381, 0, 0, 0, 0, 0], #[false, false, false, false, false, false, false, false, false, false, false, false, false], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 31 => (46869764, 0, 0, #[0, 0, 0, 0, 0, 400598767, 400598767, 16820718381, 0, 0, 0, 0, 0], #[false, false, false, false, false, false, false, false, false, false, false, false, false], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 40 => (400598766, 0, 0, #[0, 0, 0, 0, 0, 0, 400598767, 909688748279, 0, 0, 0, 0, 0], #[false, false, false, false, false, false, false, false, false, false, false, false, false], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 41 => (46869764, 400598766, 0, #[0, 0, 0, 0, 0, 0, 400598767, 909688748279, 0, 0, 0, 0, 0], #[false, false, false, false, false, false, false, false, false, false, false, false, false], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 42 => (46869764, 400598766, 0, #[0, 0, 0, 0, 0, 0, 400598767, 16820718381, 0, 0, 0, 0, 0], #[false, false, false, false, false, false, false, false, false, false, false, false, false], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 43 => (46869764, 0, 0, #[0, 0, 0, 0, 0, 400598767, 400598767, 16820718381, 0, 0, 0, 0, 0], #[false, false, false, false, false, false, false, false, false, false, false, false, false], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
  | 52 => (400598766, 0, 50272947285331, #[0, 0, 0, 0, 0, 0, 400598767, 909688748279, 0, 0, 0, 0, 0], #[false, false, false, false, false, false, false, false, true, true, true, true, true], #[0, 0, 0, 0, 0, 0, 6, 6, 6, 6, 6, 6, 6])
  | 53 => (46869764, 400598766, 50272947285331, #[0, 0, 0, 0, 0, 0, 400598767, 909688748279, 0, 0, 0, 0, 0], #[false, false, false, false, false, false, false, false, true, true, true, true, true], #[0, 0, 0, 0, 0, 0, 6, 6, 6, 6, 6, 6, 6])
  | 55 => (46869764, 0, 36656133042, #[0, 0, 0, 0, 0, 400598767, 400598767, 16820718381, 0, 0, 0, 0, 0], #[false, false, false, false, false, false, false, false, false, true, true, true, true], #[0, 0, 0, 0, 0, 0, 5, 5, 5, 5, 5, 5, 5])
  | 65 => (46869764, 400598766, 50272947285331, #[0, 0, 0, 0, 0, 0, 400598767, 909688748279, 51166402648217, 100514045882273, 100514045882273, 100514045882273, 100514045882273], #[false, false, false, false, false, false, false, false, true, true, true, true, true], #[0, 0, 0, 0, 0, 0, 6, 6, 6, 6, 6, 6, 6])
  | 67 => (46869764, 0, 36656133042, #[0, 0, 0, 0, 0, 400598767, 400598767, 16820718381, 0, 0, 0, 0, 0], #[false, false, false, false, false, false, false, false, false, true, true, true, true], #[0, 0, 0, 0, 0, 0, 5, 5, 5, 5, 5, 5, 5])
  | 78 => (46869764, 400598766, 50272947285331, #[0, 0, 0, 0, 0, 0, 400598767, 16820718381, 909379707081, 51166093607019, 100514045882273, 100514045882273, 100514045882273], #[false, false, false, false, false, false, false, false, false, true, true, true, true], #[0, 0, 0, 0, 0, 0, 6, 6, 6, 6, 6, 6, 6])
  | 79 => (46869764, 0, 50257022941136, #[0, 0, 0, 0, 0, 400598767, 400598767, 16820718381, 909379707081, 0, 0, 0, 0], #[false, false, false, false, false, false, false, false, false, true, true, true, true], #[0, 0, 0, 0, 0, 5, 5, 5, 5, 5, 5, 5, 5])
  | 80 => (46869764, 46869764, 36656133042, #[0, 0, 0, 0, 0, 400598767, 400598767, 16820718381, 33473143209, 0, 0, 0, 0], #[false, false, false, false, false, false, false, false, false, false, true, true, true], #[0, 0, 0, 0, 0, 0, 5, 5, 5, 5, 5, 5, 5])
  | 91 => (46869764, 0, 50257022941136, #[0, 0, 0, 0, 0, 400598767, 400598767, 16820718381, 909379707081, 0, 0, 0, 0], #[false, false, false, false, false, false, false, false, false, true, true, true, true], #[0, 0, 0, 0, 0, 5, 5, 5, 5, 5, 5, 5, 5])
  | 93 => (46869764, 0, 980116298551, #[0, 0, 46869765, 46869765, 46869765, 400598767, 400598767, 16820718381, 33473143209, 0, 0, 0, 0], #[false, false, false, false, false, false, false, false, false, false, false, true, true], #[0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2])
  | 95 => (46869764, 0, 884552470548, #[0, 46869765, 46869765, 46869765, 46869765, 400598767, 400598767, 16820718381, 33473143209, 0, 0, 0, 0], #[false, false, false, false, false, false, false, false, false, false, false, false, true], #[0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1])
  | 104 => (46869764, 46869764, 50257022941136, #[0, 0, 0, 0, 0, 400598767, 400598767, 16820718381, 33473143209, 909070665883, 51150169262823, 100482197193881, 100482197193881], #[false, false, false, false, false, false, false, false, false, false, true, true, true], #[0, 0, 0, 0, 0, 5, 5, 5, 5, 5, 5, 5, 5])
  | 105 => (46869764, 0, 980116298551, #[0, 0, 46869765, 46869765, 46869765, 400598767, 400598767, 16820718381, 33473143209, 909070665883, 0, 0, 0], #[false, false, false, false, false, false, false, false, false, false, false, true, true], #[0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2])
  | 107 => (46869764, 0, 884552470548, #[0, 46869765, 46869765, 46869765, 46869765, 400598767, 400598767, 16820718381, 33473143209, 33473143209, 0, 0, 0], #[false, false, false, false, false, false, false, false, false, false, false, false, true], #[0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1])
  | 117 => (46869764, 0, 50241098596940, #[0, 0, 46869765, 46869765, 46869765, 400598767, 400598767, 16820718381, 33473143209, 909070665883, 909070665883, 0, 0], #[false, false, false, false, false, false, false, false, false, false, false, true, true], #[0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2])
  | 119 => (46869764, 0, 1732448808054, #[0, 46869765, 46869765, 46869765, 46869765, 400598767, 400598767, 16820718381, 33473143209, 33473143209, 33473143209, 0, 0], #[false, false, false, false, false, false, false, false, false, false, false, false, true], #[0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])
  | 130 => (46869764, 46869764, 50241098596940, #[0, 0, 46869765, 46869765, 46869765, 400598767, 400598767, 16820718381, 33473143209, 33473143209, 33473143209, 908761624685, 100450348505491], #[false, false, false, false, false, false, false, false, false, false, false, false, true], #[0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2])
  | 131 => (46869764, 0, 1732448808054, #[0, 46869765, 46869765, 46869765, 46869765, 400598767, 400598767, 16820718381, 33473143209, 33473143209, 33473143209, 908761624685, 0], #[false, false, false, false, false, false, false, false, false, false, false, false, true], #[0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])
  | 143 => (46869764, 0, 50225174252745, #[0, 46869765, 46869765, 46869765, 46869765, 400598767, 400598767, 16820718381, 33473143209, 33473143209, 33473143209, 908761624685, 0], #[false, false, false, false, false, false, false, false, false, false, false, false, true], #[0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1])
  | _ => (0,0,0,#[],#[],#[])

def warmSummary (t a c : Nat) : WarmSummary :=
  let (low,mid,ext,Nh,Gh,donor) := warmEntries (144*t+12*a+c)
  ⟨low, mid, ext, fun r => let n := Nh.getD r 0; if n = 0 then none else some (n-1),
    fun r => Gh.getD r false, fun r => donor.getD r 0⟩

end Lean2144209.Numeric212

namespace Lean2144209.Numeric212
open Lean2144209.Numeric

def unaryWeak (code : Nat) : Fin 12 := ⟨(code/12)%12, Nat.mod_lt _ (by decide)⟩

def unaryStrong (code : Nat) : Fin 12 := ⟨code%12, Nat.mod_lt _ (by decide)⟩

def unaryGainCert (t code : Nat) : Prop :=
  let a := unaryWeak code
  let c := unaryStrong code
  let A := unarySpecs a
  let C := unarySpecs c
  if C.hard = 13 then ordinaryRaw t A C ≤ unaryGainBound t a c else
    let w := warmSummary t a c
    warmOK t A C w = true ∧ warmRaw t C.quota w ≤ unaryGainBound t a c

instance (t code : Nat) : Decidable (unaryGainCert t code) := by
  unfold unaryGainCert
  infer_instance

def unaryLossCert (t code : Nat) : Prop :=
  let a := unaryWeak code
  let c := unaryStrong code
  Unary212.lossRaw 12 paleyDegree (up t) (down t) (unarySpecs a) (unarySpecs c) ≤
    unaryLossBound t a c

instance (t code : Nat) : Decidable (unaryLossCert t code) := by
  unfold unaryLossCert
  infer_instance

def gainCodes : Nat → List Nat
  | 0 => [0, 1, 5, 7, 13, 14, 15, 16, 17, 18, 19, 26, 27, 28, 29, 30, 31, 39, 40, 41, 42, 43, 52, 53, 55, 65, 67, 78, 79, 80, 91, 93, 95, 104, 105, 107, 117, 119, 130, 131, 143]
  | _ => []

def lossCodes : Nat → List Nat
  | 0 => [0, 1, 13, 14, 18, 26, 27, 30, 39, 40, 42, 52, 53, 54, 55, 65, 66, 67, 78, 79, 80, 81, 91, 92, 93, 104, 105, 106, 117, 118, 119, 130, 131, 143]
  | _ => []

def unaryWitnessOK (t : Nat) (i j : Fin 12) : Prop :=
  let g := gainWitness t i j
  let l := lossWitness t i j
  let ga := unaryWeak g
  let gc := unaryStrong g
  let la := unaryWeak l
  let lc := unaryStrong l
  i ≤ ga ∧ ga ≤ gc ∧ gc ≤ j ∧ g ∈ gainCodes t ∧
    unaryGainBound t ga gc ≤ up (t+1) i j ∧
  i ≤ la ∧ la ≤ lc ∧ lc ≤ j ∧ l ∈ lossCodes t ∧
    unaryLossBound t la lc ≤ down (t+1) i j

instance (t : Nat) (i j : Fin 12) : Decidable (unaryWitnessOK t i j) := by
  unfold unaryWitnessOK
  infer_instance

end Lean2144209.Numeric212

namespace Lean2144209.Numeric212

def unaryNumericsOK (t : Nat) : Prop :=
  (∀ code ∈ gainCodes t, unaryGainCert t code) ∧
    (∀ code ∈ lossCodes t, unaryLossCert t code) ∧
    (∀ i j : Fin 12, i ≤ j → unaryWitnessOK t i j)

end Lean2144209.Numeric212
