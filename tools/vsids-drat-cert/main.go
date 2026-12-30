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

const maxBytes = 1 << 20

func run(args []string, in io.Reader, out io.Writer) error {
	fs := flag.NewFlagSet("vsids-drat-cert", flag.ContinueOnError)
	path := fs.String("spec", "-", "JSON file or - for stdin")
	if err := fs.Parse(args); err != nil {
		if err == flag.ErrHelp {
			return nil
		}
		return err
	}
	if fs.NArg() != 0 {
		return fmt.Errorf("unexpected positional argument")
	}
	data, _, _, err := safefile.ReadSpec(*path, in, maxBytes)
	if err != nil {
		return err
	}
	var s spec
	opts := strictjson.Options{DisallowUnknownFields: true, RejectNulls: true, RejectNullArrayElements: true, MaxBytes: maxBytes, MaxDepth: 48}
	if _, err = strictjson.DecodeObjectWithKeys(data, &s, opts); err != nil {
		return err
	}
	canonical, err := json.Marshal(s)
	if err != nil {
		return err
	}
	if !equalJSON(data, canonical) {
		return fmt.Errorf("missing or incorrectly spelled field")
	}
	result, err := verify(s)
	if err != nil {
		return err
	}
	result["status"] = "verified"
	return json.NewEncoder(out).Encode(result)
}

func main() {
	if err := run(os.Args[1:], os.Stdin, os.Stdout); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
