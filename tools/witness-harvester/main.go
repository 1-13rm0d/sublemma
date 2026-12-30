package main

import (
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"

	"github.com/1-13rm0d/sublemma/tools/internal/strictjson"
)

var invalid = errors.New("invalid or unsupported expression, specification or arithmetic range")

func run(args []string, in io.Reader, out io.Writer) error {
	if len(args) == 1 && (args[0] == "-h" || args[0] == "--help") {
		_, err := fmt.Fprintln(out, "usage: witness-harvester {disprove|cegar-strengthen} [-in path|-]")
		return err
	}
	if len(args) == 0 {
		return errors.New("expected disprove or cegar-strengthen")
	}
	var d struct {
		Goal string `json:"goal"`
	}
	var c spec
	var dst any
	switch args[0] {
	case "disprove":
		dst = &d
	case "cegar-strengthen":
		dst = &c
	default:
		return errors.New("unknown subcommand")
	}
	f := flag.NewFlagSet(args[0], flag.ContinueOnError)
	f.SetOutput(out)
	path := f.String("in", "-", "JSON file or - for stdin")
	if err := f.Parse(args[1:]); err != nil {
		if err == flag.ErrHelp {
			return nil
		}
		return err
	}
	if f.NArg() != 0 {
		return errors.New("unexpected arguments")
	}
	if *path != "-" {
		file, err := os.Open(*path)
		if err != nil {
			return err
		}
		defer file.Close()
		in = file
	}
	if err := strictjson.DecodeReader(in, dst, strictjson.Options{MaxBytes: 65536, MaxDepth: 8, RejectNulls: true, DisallowUnknownFields: true}); err != nil {
		return err
	}
	var result any
	var err error
	if dst == &d {
		result, err = disprove(d.Goal)
	} else {
		result, err = strengthen(c)
	}
	if err != nil {
		return err
	}
	return json.NewEncoder(out).Encode(result)
}
func main() {
	if err := run(os.Args[1:], os.Stdin, os.Stdout); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(2)
	}
}
