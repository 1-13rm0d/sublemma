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

// ReadSpec opens the leaf with O_NOFOLLOW. Check the original directory
// components too, before a lexical clean could hide a link followed by "..".
func checkParents(path string) error {
	path = filepath.FromSlash(path)
	for {
		dir, _ := filepath.Split(path)
		path = strings.TrimRight(dir, string(os.PathSeparator))
		if path == filepath.VolumeName(path) {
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
		return errors.New("expected normalize, verify, equiv or anf")
	}
	mode := args[0]
	switch mode {
	case "normalize", "verify", "equiv", "anf":
	default:
		return errors.New("expected normalize, verify, equiv or anf")
	}
	fs := flag.NewFlagSet(mode, flag.ContinueOnError)
	spec := fs.String("in", "-", "JSON file or - for stdin")
	var out string
	if mode == "normalize" || mode == "equiv" || mode == "anf" {
		fs.StringVar(&out, "out", "", "new output file")
	}
	if err := fs.Parse(args[1:]); err != nil {
		return err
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

func process(mode string, data []byte) (result object, err error) {
	defer func() {
		if x := recover(); x != nil {
			if msg, ok := x.(failure); ok {
				err = errors.New(string(msg))
				return
			}
			panic(x)
		}
	}()
	var raw json.RawMessage
	if err = strictjson.DecodeBytes(data, &raw, strictjson.Options{MaxBytes: maxBytes, MaxDepth: 12, RejectNulls: true}); err != nil {
		return nil, err
	}
	d := json.NewDecoder(bytes.NewReader(raw))
	d.UseNumber()
	var o object
	if err = d.Decode(&o); err != nil {
		return nil, err
	}
	require(o["version"] == json.Number("1"), "invalid version")
	e := engine{n: unsigned(o["n"], maxVars), boolean: mode == "anf" || o["domain"] == "B", record: mode == "anf" || mode == "normalize"}
	if mode == "anf" {
		return e.anf(o), nil
	}
	require(e.boolean || o["domain"] == "N", "invalid domain")
	switch mode {
	case "equiv":
		keys(o, "version", "domain", "n", "left", "right")
		i, j := e.expr(o["left"], false), e.expr(o["right"], false)
		a, b := e.values[i], e.values[j]
		return object{"equivalent": equal(a, b), "left": e.encode(a), "right": e.encode(b)}, nil
	case "normalize", "verify":
		return e.trace(o, mode), nil
	default:
		return nil, errors.New("unknown command")
	}
}
