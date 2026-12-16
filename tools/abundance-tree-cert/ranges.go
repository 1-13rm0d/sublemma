package main

import (
	"fmt"
	"strings"
)

// Each run reduces only one subtree. ext_split consumes the checked halves
// and a proof that splitPrime reconstructs exactly these two boxes.
const leanRange = `private def runPU (box : List Slot) (i lo hi : Nat) (t : ATree) : Bool :=
  match getSlot box i with
  | none => false
  | some s => Nat.beq s.p lo && Nat.beq s.q hi && checkTree box t

private theorem runPU_sound {box : List Slot} {i lo hi : Nat} {t : ATree}
    (h : runPU box i lo hi t = true) : checkTree box t = true := by
  unfold runPU at h
  cases he : getSlot box i with
  | none => simp_all
  | some s => simp_all

private theorem ext_split {box a b : List Slot} {i mid : Nat} {l r : ATree}
    (hs : splitPrime box i mid = some (a, b))
    (hl : checkTree a l = true) (hr : checkTree b r = true) :
    checkTree box (.SP i mid l r) = true := by
  rw [checkTree, hs]
  simp only [hl, hr, Bool.and_self]

`

func writeRun(out *strings.Builder, name string, box []SlotBound, i int) {
	fmt.Fprintf(out, "private theorem %sOK : runPU %sBox %d %d %d %sTree = true := by decide +kernel\n\n",
		name, name, i, box[i].MinPrime, box[i].MaxPrime, name)
}

func writeRangeProof(out *strings.Builder, spec Spec, box []SlotBound, root *TreeNode, p *leanTreePacker, theorem string) {
	out.WriteString(leanRange)
	i := rangeSlot(box)
	if i < 0 {
		writeTree(out, p, "root", root)
		writeRun(out, "root", box, 0)
		fmt.Fprintf(out, "theorem %s : checkTree rootBox rootTree = true := runPU_sound rootOK\n", theorem)
		return
	}
	a, b, _ := splitPrime(spec, box, i, root.Mid) // verified root SP
	writeLeanBox(out, "left", a)
	writeLeanBox(out, "right", b)
	writeTree(out, p, "left", root.Left)
	writeTree(out, p, "right", root.Right)
	writeRun(out, "left", a, i)
	writeRun(out, "right", b, i)
	fmt.Fprintf(out, `private def rootTree : ATree := .SP %d %d leftTree rightTree

private theorem coverage : splitPrime rootBox %d %d = some (leftBox, rightBox) := by decide +kernel

theorem %s : checkTree rootBox rootTree = true :=
  ext_split coverage (runPU_sound leftOK) (runPU_sound rightOK)
`, i, root.Mid, i, root.Mid, theorem)
}
