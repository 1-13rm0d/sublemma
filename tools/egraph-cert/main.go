package main

import (
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"strings"

	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
	"github.com/1-13rm0d/sublemma/tools/internal/strictjson"
)

// The theorem quantifies over the constants by node id. Let binders
// preserve DAG sharing and keep arbitrary user strings out of Lean syntax.
func (c certificate) lean() string {
	var b strings.Builder
	b.WriteString("theorem groundEquality {α : Type u} (_op : α → α → α)")
	for i, n := range c.Nodes {
		if n.App == nil {
			fmt.Fprintf(&b, " (_t%d : α)", i)
		}
	}
	b.WriteString(" :\n")
	var intro strings.Builder
	for i, n := range c.Nodes {
		if a := n.App; a != nil {
			fmt.Fprintf(&b, "    let _t%d := _op _t%d _t%d\n", i, a[0], a[1])
			fmt.Fprintf(&intro, " _t%d", i)
		}
	}
	for i, a := range c.Assumptions {
		fmt.Fprintf(&b, "    _t%d = _t%d →\n", a[0], a[1])
		fmt.Fprintf(&intro, " _h%d", i)
	}
	fmt.Fprintf(&b, "    _t%d = _t%d := by\n", c.Goal[0], c.Goal[1])
	if intro.Len() > 0 {
		fmt.Fprintf(&b, "  intro%s\n", intro.String())
	}
	for i, s := range c.Steps {
		fmt.Fprintf(&b, "  have p%d := ", i)
		for rule, a := range s {
			switch rule {
			case "Refl":
				fmt.Fprintf(&b, "Eq.refl _t%d", a[0])
			case "Assump":
				fmt.Fprintf(&b, "_h%d", a[0])
			case "Symm":
				fmt.Fprintf(&b, "Eq.symm p%d", a[0])
			case "Trans":
				fmt.Fprintf(&b, "Eq.trans p%d p%d", a[0], a[1])
			case "Cong":
				fmt.Fprintf(&b, "congr (congr (Eq.refl _op) p%d) p%d", a[2], a[3])
			}
		}
		b.WriteByte('\n')
	}
	fmt.Fprintf(&b, "  exact p%d\n#print axioms groundEquality\n", c.Root)
	return b.String()
}

func run(args []string, in io.Reader, out io.Writer) error {
	fs := flag.NewFlagSet("egraph-cert", flag.ContinueOnError)
	mode := fs.String("mode", "solve", "solve, refute, verify, extract or verify-extract")
	spec := fs.String("spec", "-", "JSON file or - for stdin")
	lean := fs.Bool("emit-lean", false, "emit a standalone Lean theorem for legacy solve inputs")
	if err := fs.Parse(args); err != nil {
		return err
	}
	extraction := *mode == "extract" || *mode == "verify-extract"
	verify := *mode == "verify"
	if fs.NArg() != 0 || (!extraction && !verify && *mode != "solve" && *mode != "refute") || (*mode != "solve" && *lean) {
		return errors.New("expected -mode solve [-emit-lean] or -mode verify or -mode refute or -mode extract or -mode verify-extract")
	}
	data, _, _, err := safefile.ReadSpec(*spec, in, strictjson.DefaultMaxBytes)
	if err != nil {
		return err
	}
	if extraction {
		return runExtraction(data, *mode == "verify-extract", out)
	}
	c, err := decode(data, verify)
	if err != nil {
		return err
	}
	if !verify {
		if err := c.problem.validate(); err != nil {
			return err
		}
		if *mode == "refute" {
			result, err := refute(c.problem)
			if err != nil {
				return err
			}
			return json.NewEncoder(out).Encode(result)
		}
		if *lean && c.CommOps != nil {
			return errors.New("-emit-lean supports legacy inputs only (omit comm_ops and ac_ops)")
		}
		c.certificate, err = closeTerms(c.problem).prove(c.Goal)
		if err != nil {
			return err
		}
	}
	if err := c.verify(); err != nil {
		return err
	}
	if verify {
		_, err = fmt.Fprintln(out, `{"status":"verified"}`)
		return err
	}
	if *lean {
		_, err = io.WriteString(out, c.lean())
		return err
	}
	return json.NewEncoder(out).Encode(c)
}

func main() {
	if err := run(os.Args[1:], os.Stdin, os.Stdout); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
