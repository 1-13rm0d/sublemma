package main

import (
	"fmt"
	"math/big"
	"strings"

	"github.com/1-13rm0d/sublemma/tools/internal/leanlex"
)

const maxScaleBits = 65536
const maxLeanBytes = 16 << 20

// Use one common scale for A, b and w. The two witness scales
// are independent, so all comparisons cross-multiply exactly.
func commonScale(groups ...[]*big.Rat) *big.Int {
	m := big.NewInt(1)
	for _, g := range groups {
		for _, v := range g {
			d := v.Denom()
			gcd := new(big.Int).GCD(nil, nil, m, d)
			m.Mul(m.Quo(m, gcd), d)
			if m.BitLen() > maxScaleBits {
				return nil
			}
		}
	}
	return m
}

func (vc *VerifiedCert) optimalLean() string {
	var b, y []*big.Rat
	var eq []string
	groups := [][]*big.Rat{vc.Objective}
	for _, r := range vc.Rows {
		b = append(b, r.RHS)
		y = append(y, r.Y)
		eq = append(eq, fmt.Sprint(r.Kind == "eq"))
		groups = append(groups, r.Coeffs)
	}
	m, sx, sy := commonScale(append(groups, b)...), commonScale(vc.Primal), commonScale(y)
	if m == nil || sx == nil || sy == nil {
		return ""
	}
	var out strings.Builder
	vector := func(s *big.Int, v []*big.Rat) bool {
		out.WriteString("[")
		for j, r := range v {
			if j > 0 {
				out.WriteString(", ")
			}
			z := new(big.Int).Quo(s, r.Denom())
			out.WriteString(z.Mul(z, r.Num()).String())
			if out.Len() > maxLeanBytes {
				return false
			}
		}
		out.WriteString("]")
		return true
	}
	fmt.Fprintf(&out, "namespace %s\nnamespace Internal\n", vc.Spec.Namespace)
	fmt.Fprintf(&out, "def scale : Int := %s\ndef sx : Int := %s\ndef sy : Int := %s\n", m, sx, sy)
	fmt.Fprintf(&out, "def integral : Bool := %t\ndef nn : Bool := %t\n", vc.Result.IntegralDual, vc.Spec.NonnegVars)
	fmt.Fprintf(&out, "def eqs : List Bool := [%s]\n", strings.Join(eq, ", "))
	out.WriteString("def mat : List (List Int) := [")
	for i, r := range vc.Rows {
		if i > 0 {
			out.WriteString(", ")
		}
		if !vector(m, r.Coeffs) {
			return ""
		}
	}
	out.WriteString("]\n")
	for _, g := range []struct {
		name  string
		scale *big.Int
		data  []*big.Rat
	}{
		{"rhs", m, b}, {"primal", sx, vc.Primal}, {"dual", sy, y}, {"obj", m, vc.Objective},
	} {
		fmt.Fprintf(&out, "def %s : List Int := ", g.name)
		if !vector(g.scale, g.data) {
			return ""
		}
		out.WriteString("\n")
	}
	fmt.Fprintf(&out, optimalProof, vc.Spec.Theorem, vc.Spec.Namespace, vc.Spec.Theorem, vc.Spec.Namespace)
	src := out.String()
	if len(src) > maxLeanBytes || leanlex.LintArtifact(src, leanlex.LintOptions{RequireASCII: true, AllowDataDecls: true}) != nil {
		return ""
	}
	return src
}

const optimalProof = `
def get (a : List Int) (i : Nat) : Int := a[i]?.getD 0
def rows := List.range mat.length
def cols := List.range obj.length
def a (i j : Nat) := get (mat[i]?.getD []) j
def total (s : List Nat) (f : Nat -> Int) : Int := (s.map f).sum
def dot (f : Nat -> Int) (x : List Int) := total cols fun j => f j * get x j
def value := dot (get obj)
def cost := total rows fun i => get dual i * get rhs i
def col (j : Nat) := total rows fun i => get dual i * a i j

def feasible (x : List Int) (d : Int) : Bool :=
  decide (0 < d) && x.length == obj.length &&
  cols.all (fun j => !nn || decide (0 <= get x j)) &&
  rows.all (fun i => decide (dot (a i) x <= get rhs i * d) &&
    (!(eqs[i]?.getD false) || dot (a i) x == get rhs i * d))

def checkCert : Bool :=
  (decide (0 < scale) && decide (0 < sy) &&
   rhs.length == mat.length && eqs.length == mat.length &&
   dual.length == mat.length && mat.all (fun r => r.length == obj.length) &&
   feasible primal sx) &&
  rows.all (fun i => decide (0 <= get dual i) && (!integral || get dual i %% sy == 0)) &&
  cols.all (fun j => decide (sy * get obj j <= col j) &&
    (nn || sy * get obj j == col j)) &&
  cost * sx == sy * value primal

theorem mono (s : List Nat) (f g : Nat -> Int)
    (h : forall i, List.Mem i s -> f i <= g i) : total s f <= total s g := by
  induction s with
  | nil => exact Int.le_refl _
  | cons i s ih =>
    simp only [total, List.map_cons, List.sum_cons]
    exact Int.add_le_add (h i (.head _)) (ih fun j hj => h j (.tail _ hj))

theorem mul (s : List Nat) (k : Int) (f : Nat -> Int) :
    k * total s f = total s (fun i => k * f i) := by
  induction s with
  | nil => simp [total]
  | cons i s ih => simpa [total, Int.mul_add] using ih

theorem add (s : List Nat) (f g : Nat -> Int) :
    total s (fun i => f i + g i) = total s f + total s g := by
  induction s with
  | nil => simp [total]
  | cons i s ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih |-
    rw [ih]
    ac_rfl

theorem swap (s t : List Nat) (f : Nat -> Nat -> Int) :
    total s (fun i => total t (f i)) = total t (fun j => total s (fun i => f i j)) := by
  induction s with
  | nil =>
    induction t with
    | nil => rfl
    | cons j t ih => simpa [total] using ih
  | cons i s ih =>
    change total t (f i) + total s (fun l => total t (f l)) =
      total t (fun j => f i j + total s (fun l => f l j))
    rw [ih, add]

end Internal


theorem %s : Internal.checkCert = true := by decide +kernel

theorem optimal_upper_bound (x : List Int) (d : Int) (hx : Internal.feasible x d = true) :
    Internal.value x * Internal.sx <= Internal.value Internal.primal * d := by
  have hc := _root_.%s.%s
  simp only [Internal.checkCert, Internal.feasible, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hc hx
  have h : Internal.sy * Internal.value x <= d * Internal.cost := by
    unfold Internal.value Internal.dot Internal.cost
    rw [Internal.mul, Internal.mul]
    calc
      _ <= Internal.total Internal.cols (fun j => Internal.get x j * Internal.col j) := by
        apply Internal.mono
        intro j hj
        rw [Int.mul_comm (Internal.get Internal.obj j), Int.mul_left_comm]
        have hle := (hc.1.2 j hj).1
        have he := (hc.1.2 j hj).2
        rcases he with hn | he
        . exact Int.mul_le_mul_of_nonneg_left hle ((hx.1.2 j hj).resolve_left (by simp [hn]))
        . rw [he]
          exact Int.le_refl _
      _ = Internal.total Internal.rows (fun i => Internal.get Internal.dual i * Internal.dot (Internal.a i) x) := by
        simp only [Internal.col, Internal.dot, Internal.mul]
        rw [Internal.swap]
        simp only [Int.mul_comm, Int.mul_assoc, Int.mul_left_comm]
      _ <= _ := by
        apply Internal.mono
        intro i hi
        rw [Int.mul_left_comm d, Int.mul_comm d]
        exact Int.mul_le_mul_of_nonneg_left (hx.2 i hi).1 (hc.1.1.2 i hi).1
  have hs := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hc.1.1.1.2.1.1.1)
  rw [Int.mul_assoc, Int.mul_assoc, hc.2, Int.mul_comm d, Int.mul_assoc] at hs
  exact Int.le_of_mul_le_mul_left hs hc.1.1.1.1.1.1.1.1.2

end %s
`
