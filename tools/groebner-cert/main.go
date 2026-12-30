package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"

	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
	"github.com/1-13rm0d/sublemma/tools/internal/strictjson"
)

const maxBytes = 2 << 20

func process(mode string, data []byte) (result object, err error) {
	defer func() {
		if x := recover(); x != nil {
			if reason, ok := x.(failure); ok {
				err = errors.New(string(reason))
				return
			}
			panic(x)
		}
	}()
	o, err := decode(data)
	if err != nil {
		return nil, err
	}
	require(o["version"] == json.Number("1"), "invalid version")
	require(o["field"] == "Q" || o["field"] == "F2", "invalid field")
	if mode == "refute" {
		return refute(o), nil
	}
	r := ring{n: unsigned(o["n"], maxVars), binary: o["field"] == "F2"}
	if mode == "fglm" {
		keys(o, "version", "field", "n", "from_order", "to_order", "F")
		r.lex = order(o["from_order"])
		lex := order(o["to_order"])
		g, _, _ := r.buch(r.list(o["F"]))
		basis, a, ops := r.convert(g, lex)
		standard := make([][]uint16, len(a))
		for i := range a {
			standard[i] = a[i][:r.n]
		}
		return object{"dimension": len(a), "field_ops": ops, "basis": r.encodeRow(basis), "standard_monomials": standard}, nil
	}
	r.lex = order(o["order"])
	if mode == "verify" {
		keys(o, "version", "field", "n", "order", "F", "f", "proof")
		p, _ := o["proof"].(object)
		r.verify(r.list(o["F"]), r.parse(o["f"]), p)
		return object{"ok": true, "kind": p["kind"]}, nil
	}
	require(mode == "prove", "expected prove, verify or fglm")
	if cnf, ok := o["cnf"]; ok {
		keys(o, "version", "field", "n", "order", "cnf")
		f := r.boolean(cnf)
		delete(o, "cnf")
		o["F"] = r.encodeRow(f)
		o["f"] = r.encode(r.unit())
		o["proof"] = r.decide(f, cnf)
	} else {
		keys(o, "version", "field", "n", "order", "F", "f")
		o["proof"] = r.prove(r.list(o["F"]), r.parse(o["f"]))
	}
	// Replay the wire representation with fresh verifier counters. Products
	// can exceed the degree limit even when their sum is small.
	encoded, err := json.Marshal(o)
	if err != nil {
		return nil, err
	}
	if _, err := process("verify", encoded); err != nil {
		return nil, err
	}
	return o, nil
}

// ReadSpec opens the leaf with O_NOFOLLOW. Check the original directory
// components too, before a lexical clean could hide a link followed by "..".
func checkParents(path string) error {
	for {
		dir, _ := filepath.Split(path)
		path = strings.TrimRight(dir, string(os.PathSeparator))
		if path == "" {
			return nil
		}
		info, err := os.Lstat(path)
		if err != nil {
			return err
		}
		if !info.IsDir() {
			return fmt.Errorf("expected a directory without symlinks: %q", path)
		}
	}
}

func run(args []string, stdin io.Reader, stdout io.Writer) error {
	if len(args) == 0 {
		return errors.New("expected prove, verify or fglm")
	}
	mode := args[0]
	fs := flag.NewFlagSet(mode, flag.ContinueOnError)
	var out string
	var spec *string
	if strings.HasPrefix(mode, "-") {
		fs = flag.NewFlagSet("refute", flag.ContinueOnError)
		fs.StringVar(&mode, "mode", "", "refute")
		spec = fs.String("spec", "-", "JSON file or - for stdin")
		if err := fs.Parse(args); err != nil {
			return err
		}
		if mode != "refute" {
			return errors.New("expected -mode refute")
		}
	} else {
		spec = fs.String("in", "-", "JSON file or - for stdin")
		if mode == "prove" || mode == "fglm" {
			fs.StringVar(&out, "out", "", "new output file")
		}
		if err := fs.Parse(args[1:]); err != nil {
			return err
		}
	}
	if fs.NArg() != 0 {
		return errors.New("unexpected positional arguments")
	}
	if err := checkParents(*spec); err != nil {
		return err
	}
	data, path, info, err := safefile.ReadSpec(*spec, stdin, maxBytes)
	if err != nil {
		return err
	}
	result, err := process(mode, data)
	if err != nil {
		return err
	}
	data, err = json.Marshal(result)
	if err != nil {
		return err
	}
	data = append(data, '\n')
	if len(data) > maxBytes {
		return errors.New("output size limit")
	}
	if out == "" {
		n, err := stdout.Write(data)
		if err == nil && n != len(data) {
			return io.ErrShortWrite
		}
		return err
	}
	opts := safefile.PublishOptions{}
	if path != "" {
		opts.NoAliasPaths = []string{path}
	}
	if info != nil {
		opts.NoAliasInfos = []os.FileInfo{info}
	}
	return safefile.PublishAtomic(out, data, opts)
}
func main() {
	if err := run(os.Args[1:], os.Stdin, os.Stdout); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}

// strictjson rejects case collisions, but the statement requires both F and f.
// Check exact decoded keys here (only ASCII schema keys can pass keys), and
// validate each complete value with strictjson before preserving number lexemes.
func decode(data []byte) (object, error) {
	require(len(data) <= maxBytes, "input size limit")
	d := json.NewDecoder(bytes.NewReader(data))
	start, err := d.Token()
	require(err == nil && start == json.Delim('{'), "expected object")
	o := object{}
	for d.More() {
		key, err := d.Token()
		name, ok := key.(string)
		require(err == nil && ok && len(o) < 7, "invalid object key")
		_, seen := o[name]
		require(!seen, "duplicate key")
		var raw, checked json.RawMessage
		if err = d.Decode(&raw); err != nil {
			return nil, err
		}
		if err = strictjson.DecodeBytes(raw, &checked, strictjson.Options{MaxBytes: maxBytes, MaxDepth: 11, RejectNulls: true}); err != nil {
			return nil, err
		}
		value := json.NewDecoder(bytes.NewReader(checked))
		value.UseNumber()
		var v any
		if err = value.Decode(&v); err != nil {
			return nil, err
		}
		o[name] = v
	}
	end, err := d.Token()
	require(err == nil && end == json.Delim('}'), "unterminated object")
	_, err = d.Token()
	require(err == io.EOF, "trailing input")
	return o, nil
}
