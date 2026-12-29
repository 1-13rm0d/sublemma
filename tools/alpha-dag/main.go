package main

import (
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
	"io"
	"os"
)

func run(args []string, in io.Reader, out io.Writer) error {
	usage := errors.New("expected canonicalize, equiv or verify")
	if len(args) == 0 {
		return usage
	}
	cmd := args[0]
	fs := flag.NewFlagSet(cmd, flag.ContinueOnError)
	fs.SetOutput(io.Discard)
	path := fs.String("in", "-", "input file")
	format, mode := "json", "sort"
	switch cmd {
	case "canonicalize":
		fs.StringVar(&mode, "mode", mode, "sort or hash")
		fallthrough
	case "verify":
		fs.StringVar(&format, "format", format, "output or input format")
	case "equiv":
	default:
		return usage
	}
	if err := fs.Parse(args[1:]); err != nil {
		return err
	}
	if fs.NArg() != 0 || mode != "sort" && mode != "hash" || format != "json" && format != "binary" && !(cmd == "canonicalize" && format == "wire") {
		return errors.New("invalid arguments")
	}
	limit := int64(maxBytes)
	if cmd == "verify" && format == "binary" {
		limit += 8
	}
	b, _, _, err := safefile.ReadSpec(*path, in, limit)
	if err != nil {
		return err
	}
	enc := json.NewEncoder(out)
	if cmd == "verify" {
		verify := VerifyWireJSON
		if format == "binary" {
			verify = VerifyWireBinary
		}
		g, err := verify(b)
		if err != nil {
			return err
		}
		return enc.Encode(struct {
			Valid bool `json:"valid"`
			Nodes int  `json:"nodes"`
			Roots int  `json:"roots"`
		}{true, len(g.Nodes), len(g.Roots)})
	}
	d, err := decode(b)
	if err != nil {
		return err
	}
	input, err := parse(d, cmd == "equiv")
	if err != nil {
		return err
	}
	g, err := input.quotient(Mode(mode))
	if err != nil {
		return err
	}
	summary := object{"raw_nodes": len(input.Nodes), "canonical_nodes": len(g.Nodes)}
	if cmd == "equiv" {
		summary["left_root"], summary["right_root"] = g.Roots[0], g.Roots[1]
		summary["equivalent"] = g.Roots[0] == g.Roots[1]
		return enc.Encode(summary)
	}
	if mode == "hash" {
		g, err = g.quotient(ModeSort)
		if err != nil {
			return err
		}
	}
	forest := true
	for _, k := range g.Nodes {
		if k.Tag != TagConst && k.Tag != TagApp {
			forest = false
			break
		}
	}
	if forest || format != "json" {
		w, err := g.wire()
		if err != nil {
			return err
		}
		if format != "json" {
			if format == "binary" {
				w = frame(w)
			}
			_, err = out.Write(w)
			return err
		}
		summary["wire"] = string(w)
	}
	nodes := make([]object, len(g.Nodes))
	for i, k := range g.Nodes {
		n := object{"kind": k.Tag}
		switch k.Tag {
		case TagFree, TagConst:
			n["name"] = g.Symbols[k.Aux]
		case TagBound:
			n["index"] = k.Aux
		case TagLam, TagPi, TagLet:
			n["info"] = k.BinderInfo
		}
		if c := k.children(); len(c) > 0 {
			n["children"] = c
		}
		nodes[i] = n
	}
	summary["nodes"], summary["roots"] = nodes, g.Roots
	summary["compression_ratio"] = float64(len(input.Nodes)) / float64(len(g.Nodes))
	return enc.Encode(summary)
}

func main() {
	if err := run(os.Args[1:], os.Stdin, os.Stdout); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
