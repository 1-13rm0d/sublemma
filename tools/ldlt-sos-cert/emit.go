package main

import (
	"fmt"
	"math/big"
	"strings"

	"github.com/1-13rm0d/sublemma/tools/internal/leanlex"
)

const maxScaleBits = 65536
const maxLeanBytes = 16 << 20

func includeDenom(m, d *big.Int) {
	if m.BitLen() > maxScaleBits {
		return
	}
	g := new(big.Int).GCD(nil, nil, m, d)
	m.Mul(m, new(big.Int).Quo(d, g))
}

func scaledList(xs []*big.Rat, m *big.Int) string {
	parts := make([]string, len(xs))
	for i, x := range xs {
		n := new(big.Int).Quo(m, x.Denom())
		parts[i] = n.Mul(n, x.Num()).String()
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

// EmitLean clears every input by M. For factor d v v^T, let L clear
// v alone. Its integer vector L v then has integer weight M d / L^2.
func (vc *VerifiedCert) EmitLean() (string, error) {
	if vc == nil || !vc.Result.OK {
		return "", fmt.Errorf("cannot emit an unverified certificate")
	}
	m := big.NewInt(1)
	data := []struct {
		name string
		xs   []*big.Rat
	}{
		{"a", vc.A}, {"b", vc.B}, {"alpha", vc.Alpha}, {"beta", vc.Beta},
		{"f", vc.F}, {"r", vc.R}, {"uTilde", vc.UTilde},
	}
	count, maxBits := 1, 0
	track := func(x *big.Rat) { count++; maxBits = max(maxBits, x.Num().BitLen()) }
	for _, v := range data {
		for _, x := range v.xs {
			includeDenom(m, x.Denom())
			track(x)
		}
	}
	for _, row := range vc.Q {
		for _, x := range row {
			includeDenom(m, x.Denom())
			track(x)
		}
	}
	scales := make([]struct{ vector, weight *big.Int }, len(vc.Factors))
	for i, t := range vc.Factors {
		l := big.NewInt(1)
		track(t.D)
		for _, x := range t.V {
			includeDenom(l, x.Denom())
			track(x)
		}
		d := new(big.Int).Mul(l, l)
		scales[i].vector = l
		scales[i].weight = d.Mul(d, t.D.Denom())
		includeDenom(m, scales[i].weight)
	}
	// Three binary digits fit in one decimal digit. Bound all integer
	// literals before expanding any of them, including factor vectors.
	if m.BitLen() > maxScaleBits || count > maxLeanBytes/((m.BitLen()+maxBits+2)/3+10) {
		return "", fmt.Errorf("integer scale or Lean output estimate exceeds limit")
	}
	var out strings.Builder
	fmt.Fprintf(&out, "namespace %s\nnamespace Internal\n\ndef M : Int := %s\n", vc.Result.Namespace, m)
	rows := make([]string, len(vc.Q))
	for i, row := range vc.Q {
		rows[i] = scaledList(row, m)
	}
	fmt.Fprintf(&out, "def qMat : List (List Int) := [%s]\n", strings.Join(rows, ", "))
	terms := make([]string, len(vc.Factors))
	for i, t := range vc.Factors {
		w := new(big.Int).Quo(m, scales[i].weight)
		terms[i] = fmt.Sprintf("(%s, %s)", w.Mul(w, t.D.Num()), scaledList(t.V, scales[i].vector))
	}
	fmt.Fprintf(&out, "def factors : List (Prod Nat (List Int)) := [%s]\n", strings.Join(terms, ", "))
	for _, v := range data {
		fmt.Fprintf(&out, "def %s : List Int := %s\n", v.name, scaledList(v.xs, m))
	}
	fmt.Fprintf(&out, checkerLean, vc.Result.Mode == "quadratic", vc.Result.Theorem, vc.Result.Namespace)
	src := out.String()
	if len(src) > maxLeanBytes {
		return "", fmt.Errorf("Lean output too large")
	}
	if err := leanlex.LintArtifact(src, leanlex.LintOptions{RequireASCII: true, AllowDataDecls: true}); err != nil {
		return "", err
	}
	return src, nil
}

const checkerLean = `
def dot (x y : List Int) : Int := (List.zipWith (fun i j => i * j) x y).sum

def entry (i j : Nat) : Int :=
  (factors.map fun t => Int.ofNat t.1 * t.2[i]! * t.2[j]!).sum

def checkLDLT : Bool :=
  let n := qMat.length
  let ix := List.range n
  decide (0 < M) &&
    factors.all (fun t => decide (0 < t.1) && t.2.length == n) &&
    qMat == ix.map (fun i => ix.map (entry i))

def checkAffine : Bool :=
  [a,b,alpha,beta].all (fun x => x.length == qMat.length) &&
    qMat.map (fun row => dot row alpha) == a.map (fun x => M*x) &&
    qMat.map (fun row => dot row beta) == b.map (fun x => M*x)

def coeff (p : List Int) (i : Nat) : Int := p[i]?.getD 0

-- r = (alpha*t + beta)^T (a*t + b), in ascending powers.
def checkSchurSplit : Bool :=
  let rhs := [dot beta b, dot alpha b + dot beta a, dot alpha a]
  let n := max 3 (max r.length (max f.length uTilde.length))
  (List.range n).all fun i =>
    M * coeff r i == coeff rhs i &&
    coeff f i == coeff r i + coeff uTilde i

def checkCert : Bool :=
  checkLDLT && checkAffine && checkSchurSplit &&
    (if %t then
      a.all (fun x => x == 0) && alpha.all (fun x => x == 0) &&
      decide (f.length <= 1) && decide (uTilde.length <= 1) && decide (0 <= coeff uTilde 0)
     else true)

def weightedSOS (ts : List (Prod Nat (List Int))) (z : List Int) : Int :=
  match ts with
  | [] => 0
  | t :: rest => Int.ofNat t.1 * (dot t.2 z)^2 + weightedSOS rest z

theorem nonneg (ts : List (Prod Nat (List Int))) (z : List Int) : 0 <= weightedSOS ts z := by
  induction ts with
  | nil => exact Int.le_refl 0
  | cons t rest ih =>
    exact Int.add_nonneg (Int.mul_nonneg (Int.natCast_nonneg _) (Int.sq_nonneg _)) ih

end Internal

theorem %s : Internal.checkCert = true := by decide +kernel

theorem weightedSOS_nonneg : forall z : List Int, 0 <= Internal.weightedSOS Internal.factors z :=
  Internal.nonneg Internal.factors

end %s
`
