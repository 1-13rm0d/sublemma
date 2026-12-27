package main

import (
	"math/big"
	"strings"
	"testing"

	"github.com/1-13rm0d/sublemma/tools/internal/leancore"
	"github.com/1-13rm0d/sublemma/tools/internal/leanlex"
)

func TestKernel(t *testing.T) {
	for name, input := range map[string]string{"Min": single, "Tree": cycle, "Singleton": one, "Zero": zero, "Named": strings.Replace(cycle, "{", `{"namespace":"Example.Cuts","theorem":"r",`, 1)} {
		t.Run(name, func(t *testing.T) {
			src, err := accepted(t, input).EmitLean()
			if err != nil {
				t.Fatal(err)
			}
			if err := leanlex.LintArtifact(src, leanlex.LintOptions{RequireASCII: true, AllowDataDecls: true}); err != nil {
				t.Fatal(err)
			}
			leancore.Verify(t, name+".lean", src)
			g := leancore.NewTamperGroup(src)
			switch name {
			case "Min":
				g.AssertRejected(t, "M : Int := 6", "M : Int := 0")
				g.AssertRejected(t, "flow := [3, -2, 5, 12]", "flow := [3, -2, 4, 12]")
				g.AssertRejected(t, "cut := [0]", "cut := [0, 1]")
			case "Tree":
				g.AssertRejected(t, "cut := [0, 2, 3]", "cut := [0]")
				g.AssertRejected(t, "label := 2, flow := [-1", "label := 3, flow := [-1")
			case "Zero":
				g.AssertRejected(t, "ks : List Nat := [1, 0]", "ks : List Nat := [1, 1]")
			}
		})
	}
}

func TestScaleLimit(t *testing.T) {
	c := accepted(t, single)
	c.caps[0] = new(big.Rat).SetFrac(big.NewInt(1), new(big.Int).Lsh(big.NewInt(1), maxScaleBits))
	if _, err := c.EmitLean(); err == nil {
		t.Fatal("unbounded scale")
	}
}
