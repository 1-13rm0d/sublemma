package main

import (
	_ "embed"
	"fmt"
	"math/big"
	"strconv"
	"strings"

	"github.com/1-13rm0d/sublemma/tools/internal/leanlex"
)

//go:embed core.lean.tmpl
var core string

//go:embed tree.lean.tmpl
var tree string

//go:embed minimum.lean.tmpl
var minimum string

const maxScaleBits = 65536
const maxLeanBytes = 16 << 20

func list[T any](xs []T, render func(T) string) string {
	var parts []string
	for _, x := range xs {
		parts = append(parts, render(x))
	}
	return "[" + strings.Join(parts, ", ") + "]"
}

func (c *VerifiedCert) EmitLean() (string, error) {
	if !c.Result.OK {
		return "", fmt.Errorf("unverified certificate")
	}
	m := big.NewInt(1)
	groups := append([][]*big.Rat{c.caps, c.labels}, c.flows...)
	count, bits := 0, 0
	for _, xs := range groups {
		for _, x := range xs {
			count++
			bits = max(bits, x.Num().BitLen())
			d := x.Denom()
			g := new(big.Int).GCD(nil, nil, m, d)
			m.Mul(m, g.Quo(d, g))
			if m.BitLen() > maxScaleBits {
				return "", fmt.Errorf("integer scale exceeds limit")
			}
		}
	}
	if count > maxLeanBytes/((m.BitLen()+bits)/3+12) {
		return "", fmt.Errorf("scaled output exceeds limit")
	}
	scaled := func(x *big.Rat) string {
		n := new(big.Int).Quo(m, x.Denom())
		return n.Mul(n, x.Num()).String()
	}
	var b strings.Builder
	fmt.Fprintf(&b, "namespace %s\nnamespace Internal\n%s\ndef M : Int := %s\ndef n : Nat := %d\n", c.Namespace, core, m, c.N)
	// Isolated vertices outside every input set contribute zero to every sum.
	var vertices []int
	seen := map[int]bool{}
	add := func(x int) {
		if !seen[x] {
			seen[x] = true
			vertices = append(vertices, x)
		}
	}
	for _, x := range c.Terminals {
		add(x)
	}
	var es, ts []string
	for i, e := range c.Edges {
		add(e.U)
		add(e.V)
		es = append(es, fmt.Sprintf("{u := %d, v := %d, cap := %s}", e.U, e.V, scaled(c.caps[i])))
	}
	for i, w := range c.Tree {
		for _, x := range w.Cut {
			add(x)
		}
		ts = append(ts, fmt.Sprintf("{u := %d, v := %d, label := %s, flow := %s, cut := %s}", w.U, w.V, scaled(c.labels[i]), list(c.flows[i], scaled), list(w.Cut, strconv.Itoa)))
	}
	fmt.Fprintf(&b, "def vertices : List Nat := %s\ndef graph : List Edge := [%s]\n", list(vertices, strconv.Itoa), strings.Join(es, ", "))
	if c.Mode == "mincut" {
		b.WriteString(minimum)
		fmt.Fprintf(&b, "def w : Witness := %s\n", ts[0])
		b.WriteString(singleProof)
	} else {
		b.WriteString(tree)
		fmt.Fprintf(&b, "def ks : List Nat := %s\ndef tree : List Witness := [%s]\n", list(c.Terminals, strconv.Itoa), strings.Join(ts, ", "))
		b.WriteString(treeProof)
	}
	fmt.Fprintf(&b, "\ntheorem %s : Internal.checkCert = true := Internal.checked\nend %s\n", c.Theorem, c.Namespace)
	if b.Len() > maxLeanBytes {
		return "", fmt.Errorf("Lean output too large")
	}
	src := b.String()
	if err := leanlex.LintArtifact(src, leanlex.LintOptions{RequireASCII: true, AllowDataDecls: true}); err != nil {
		return "", err
	}
	return src, nil
}

const singleProof = `
def checkCert := decide (0 < M) && graphOK n vertices graph && valid vertices graph w
theorem checked : checkCert = true := by decide +kernel
end Internal


theorem mincut_sound :
    And (Internal.IsMinCut Internal.graph Internal.w.u Internal.w.v (Internal.side Internal.w))
      (Internal.minCutValue Internal.graph Internal.w.u Internal.w.v Internal.vertices =
        Internal.cost (Internal.side Internal.w) Internal.graph) := by
  have h := Internal.checked
  simp only [Internal.checkCert, Bool.and_eq_true] at h
  have g := Internal.graphFacts _ _ _ h.1.2
  have bound := Internal.weak _ _ _ g.1 g.2 h.2
  have v := h.2
  simp only [Internal.valid, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at v
  have opt : Internal.IsMinCut Internal.graph Internal.w.u Internal.w.v
      (Internal.side Internal.w) :=
    And.intro v.1.1.1.1.2 (And.intro v.1.1.1.2 (by rw [v.1.2]; exact bound))
  apply And.intro opt
  apply Internal.value_eq _ _ _ _ opt
  intro x hx
  simp only [Internal.side, List.contains_iff_mem] at hx
  have incl := v.1.1.1.1.1.2
  simp only [List.all_eq_true, List.contains_iff_mem] at incl
  exact incl x hx
`

const treeProof = `
def checkCert := decide (0 < M) && graphOK n vertices graph &&
  decide ks.Nodup && ks.all vertices.contains && tree.length + 1 == ks.length &&
  tree.all (fun a => ks.contains a.u && ks.contains a.v && fundamental tree a) &&
  tree.all (valid vertices graph) && pairs ks tree
theorem checked : checkCert = true := by decide +kernel
end Internal


theorem gomory_hu_sound (r s : Nat) (hr : Membership.mem Internal.ks r)
    (hs : Membership.mem Internal.ks s) (ne : Not (r = s)) :
    Exists fun w => And (Membership.mem Internal.tree w)
      (And (Internal.least Internal.tree r s w = true)
        (And (Internal.cost (Internal.facing w r) Internal.graph = w.label)
          (Internal.IsMinCut Internal.graph r s (Internal.facing w r)))) := by
  have h := Internal.checked
  simp only [Internal.checkCert, Bool.and_eq_true] at h
  exact Internal.allPairs _ _ _ _ _ h.1.1.1.1.1.1.2 h.1.2 h.2 r s hr hs ne
`
