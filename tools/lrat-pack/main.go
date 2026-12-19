// Command lrat-pack writes the Lean certificate declarations for an existing
// formula named F. It expects DIMACS with one clause per line and text RUP LRAT.
package main

import (
	"bufio"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
)

func run(args []string, output io.Writer) error {
	flags := flag.NewFlagSet("lrat-pack", flag.ContinueOnError)
	seg := flags.Int("seg", 0, "minimum propagation hints per segment (0 for one segment)")
	chunk := flags.Int("chunk", 2000, "maximum packed words per Lean definition")
	rank := flags.Bool("rank", false, "assign keys by decreasing use count")
	standalone := flags.Bool("standalone", false, "emit a full Lean module with the input DIMACS formula")
	if err := flags.Parse(args); err != nil {
		return err
	}
	if flags.NArg() != 2 || *seg < 0 || *chunk < 1 {
		return fmt.Errorf("usage: lrat-pack [-standalone] [-rank] [-seg hints] [-chunk words] formula.cnf proof.lrat")
	}
	cnf, err := os.Open(flags.Arg(0))
	if err != nil {
		return err
	}
	defer cnf.Close()
	proof, err := os.Open(flags.Arg(1))
	if err != nil {
		return err
	}
	defer proof.Close()
	d, err := readDatabase(cnf, proof)
	if err != nil {
		return err
	}
	if err = d.trim(); err != nil {
		return err
	}
	temp, err := os.CreateTemp("", "lrat-pack-*")
	if err != nil {
		return err
	}
	defer os.Remove(temp.Name())
	defer temp.Close()
	p, err := d.prepare(temp, *seg, *chunk, *rank)
	if err != nil {
		return err
	}
	writer := bufio.NewWriterSize(output, 1<<20)
	if *standalone {
		p.header(d, writer)
	}
	if err = p.emit(d, writer); err != nil {
		return err
	}
	if *standalone {
		if _, err = fmt.Fprint(writer, "#print axioms unsat\nend NumericRUP\n"); err != nil {
			return err
		}
		if err = writer.Flush(); err != nil {
			return err
		}
	}
	fmt.Fprintf(os.Stderr, "clauses=%d steps=%d hints=%d W=%d segments=%d\n", d.formula, p.kept, p.hints, p.width, len(p.starts))
	return nil
}
func main() {
	if err := run(os.Args[1:], os.Stdout); err != nil && !errors.Is(err, flag.ErrHelp) {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
