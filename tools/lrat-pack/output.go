package main

import (
	"bufio"
	"fmt"
	"math/big"
	"strconv"
	"strings"
)

// Words are little-endian base-2^width digits followed by a single high
// sentinel bit. Emit each word and definition immediately to bound memory.
type words struct {
	out                   *bufio.Writer
	name                  string
	width, perWord, chunk int
	digits                []uint64
	n                     int
	value, scratch        big.Int
}

func (w *words) word() {
	if len(w.digits) == 0 {
		return
	}
	w.value.SetUint64(1)
	for j := len(w.digits) - 1; j >= 0; j-- {
		w.value.Lsh(&w.value, uint(w.width))
		w.value.Or(&w.value, w.scratch.SetUint64(w.digits[j]))
	}
	if w.n%w.chunk == 0 {
		if w.n > 0 {
			fmt.Fprint(w.out, "]\n\n")
		}
		fmt.Fprintf(w.out, "def %s_%d : List Nat := [\n", w.name, w.n/w.chunk)
	} else {
		fmt.Fprint(w.out, ",\n")
	}
	fmt.Fprint(w.out, w.value.String())
	w.n++
	w.digits = w.digits[:0]
}
func (w *words) put(x uint64) {
	w.digits = append(w.digits, x)
	if len(w.digits) == w.perWord {
		w.word()
	}
}
func (w *words) close() {
	w.word()
	if w.n > 0 {
		fmt.Fprint(w.out, "]\n\n")
	}
	fmt.Fprintf(w.out, "def %s : List Nat := ", w.name)
	if w.n == 0 {
		fmt.Fprint(w.out, "[]")
	}
	for i := 0; i*w.chunk < w.n; i++ {
		if i > 0 {
			fmt.Fprint(w.out, " ++ ")
		}
		fmt.Fprintf(w.out, "%s_%d", w.name, i)
	}
	fmt.Fprint(w.out, "\n\n")
}
func (p *plan) emit(d *database, out *bufio.Writer) error {
	block := func(name string) *words {
		return &words{out: out, name: name, width: p.width, perWord: 1024 / p.width, chunk: p.chunk}
	}
	fk := block("c_Kw")
	for _, r := range d.records[:d.formula] {
		fk.put(uint64(r.key + 1))
	}
	fk.close()
	fmt.Fprintf(out, "noncomputable def c_K : List Nat := unpack %d c_Kw\n\n", p.width)
	n := len(p.starts)
	cuts := newCuts(d, n)
	for b := 1; b < n; b++ {
		w := block(fmt.Sprintf("c_B%dw", b))
		for _, k := range cuts.at(d, b) {
			w.put(uint64(d.records[k].key + 1))
			for _, l := range d.clause(k) {
				w.put(uint64(l))
			}
			w.put(0)
		}
		w.close()
		fmt.Fprintf(out, "noncomputable def c_B%d : List (List Nat) := decodeF (unpack %d c_B%dw)\n\n", b, p.width, b)
	}
	rd := bufio.NewReaderSize(p.spool, 1<<20)
	for k, from := range p.starts {
		name := "c_P"
		top := len(d.records)
		if n > 1 {
			name = "c_S" + strconv.Itoa(k)
		}
		if k+1 < n {
			top = p.starts[k+1]
		}
		w := block(name)
		if err := p.steps(d, rd, from, top, w.put); err != nil {
			return err
		}
		w.close()
		switch {
		case n == 1:
			fmt.Fprintf(out, "theorem unsat : ¬ FormulaSat F :=\n  checkW_sound F c_K %d c_P (by decide +kernel)\n\n", p.width)
		case k == 0:
			fmt.Fprintf(out, "theorem seg0 : ∀ a, (∀ c ∈ F, ClauseSat a c) → EntriesSat a c_B1 :=\n  checkFirst_sound F c_K %d c_S0 c_B1 (by decide +kernel)\n\n", p.width)
		case k < n-1:
			fmt.Fprintf(out, "theorem seg%d : ∀ a, EntriesSat a c_B%d → EntriesSat a c_B%d :=\n  checkSeg_sound c_B%d %d c_S%d c_B%d (by decide +kernel)\n\n", k, k, k+1, k, p.width, k, k+1)
		default:
			fmt.Fprintf(out, "theorem seg%d : ∀ a, EntriesSat a c_B%d → False :=\n  checkLast_sound c_B%d %d c_S%d (by decide +kernel)\n\n", k, k, k, p.width, k)
		}
	}
	if n > 1 {
		fmt.Fprint(out, "theorem unsat : ¬ FormulaSat F := fun ⟨a, ha⟩ =>\n  ")
		for i := n - 1; i > 0; i-- {
			fmt.Fprintf(out, "seg%d a (", i)
		}
		fmt.Fprint(out, "seg0 a ha", strings.Repeat(")", n-1), "\n\n")
	}
	return out.Flush()
}

func (p *plan) header(d *database, out *bufio.Writer) {
	fmt.Fprint(out, "import PEqualNP.Library.LRAT.Checker\nnamespace NumericRUP\nopen PEqualNP.Library.LRAT\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n")
	w := words{out: out, name: "inputWords", width: p.width, perWord: 1024 / p.width, chunk: p.chunk}
	for k := 0; k < d.formula; k++ {
		for _, l := range d.clause(k) {
			w.put(uint64(l))
		}
		w.put(0)
	}
	w.close()
	fmt.Fprintf(out, "noncomputable def F : List (List Nat) := decodeF (unpack %d inputWords)\n\n", p.width)
}
