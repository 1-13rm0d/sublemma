package main

import (
	"bytes"
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"os"
	"reflect"

	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
	"github.com/1-13rm0d/sublemma/tools/internal/strictjson"
)

// Compare JSON objects independent of key order while preserving integer
// tokens, field presence and exact spelling (encoding/json folds case).
func equalJSON(x, y []byte) bool {
	parse := func(data []byte) any {
		d := json.NewDecoder(bytes.NewReader(data))
		d.UseNumber()
		var v any
		if err := d.Decode(&v); err != nil {
			return nil
		}
		return v
	}
	return reflect.DeepEqual(parse(x), parse(y))
}

func run(args []string, in io.Reader, out io.Writer) error {
	fs := flag.NewFlagSet("presburger-cert", flag.ContinueOnError)
	mode := fs.String("mode", "solve", "solve or verify")
	path := fs.String("spec", "-", "JSON file or - for stdin")
	if err := fs.Parse(args); err != nil {
		if err == flag.ErrHelp {
			return nil
		}
		return err
	}
	verify := *mode == "verify"
	if fs.NArg() != 0 || (!verify && *mode != "solve") {
		return fmt.Errorf("expected -mode solve or verify")
	}
	data, _, _, err := safefile.ReadSpec(*path, in, maxBytes)
	if err != nil {
		return err
	}
	var input certificate
	var dst any = &input.Spec
	if verify {
		dst = &input
	}
	opts := strictjson.Options{DisallowUnknownFields: true, RejectNulls: true, RejectNullArrayElements: true, MaxBytes: maxBytes, MaxDepth: 2*maxDepth + 8}
	if !verify {
		opts.MaxDepth--
	}
	if _, err := strictjson.DecodeObjectWithKeys(data, dst, opts); err != nil {
		return err
	}
	canonical, err := json.Marshal(dst)
	if err != nil {
		return err
	}
	if !equalJSON(data, canonical) {
		return fmt.Errorf("missing, empty or incorrectly spelled field")
	}
	if verify {
		if err := check(input); err != nil {
			return err
		}
		_, err = fmt.Fprintln(out, `{"status":"verified"}`)
		return err
	}
	t, err := solve(input.Spec)
	if err != nil {
		return err
	}
	if err := check(t); err != nil {
		return fmt.Errorf("internal certificate error: %w", err)
	}
	encoded, err := json.Marshal(t)
	if err != nil {
		return err
	}
	if int64(len(encoded)) >= maxBytes {
		return fmt.Errorf("transcript exceeds verification size limit")
	}
	_, err = out.Write(append(encoded, '\n'))
	return err
}

func main() {
	if err := run(os.Args[1:], os.Stdin, os.Stdout); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
