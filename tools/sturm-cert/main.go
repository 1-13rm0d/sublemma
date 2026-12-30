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
	"reflect"
	"regexp"
	"strings"

	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
	"github.com/1-13rm0d/sublemma/tools/internal/strictjson"
)

type object = map[string]any

var rational = regexp.MustCompile(`^-?(0|[1-9][0-9]*)(/[1-9][0-9]*)?$`)

func parse(v any) (poly, error) {
	xs, ok := v.([]any)
	if !ok {
		return nil, errors.New("expected rational array")
	}
	p := make(poly, len(xs))
	for i, x := range xs {
		t, _ := x.(string)
		if !rational.MatchString(t) {
			return nil, fmt.Errorf("invalid rational at index %d", i)
		}
		p[i], ok = new(rat).SetString(t)
		if !ok {
			return nil, errors.New("invalid fraction")
		}
	}
	return p, nil
}

func stringsOf(p poly) []string {
	t := make([]string, len(p))
	for i, a := range p {
		t[i] = a.RatString()
	}
	return t
}

func certificate(p poly, ab poly, s chain) (object, bool) {
	a, b := ab[0], ab[1]
	va, vb := s.variations(a), s.variations(b)
	sa, sb := p.sign(a), p.sign(b)
	ok := sa > 0 && sb > 0 && va == vb
	rows := make([][]string, len(s.seq))
	for i, q := range s.seq {
		rows[i] = stringsOf(q)
	}
	return object{"schema_version": 1, "mode": "positivity", "certified": ok,
		"poly": stringsOf(p), "p_sf": rows[0], "interval": stringsOf(ab),
		"scaled_sturm_seq": rows, "scales": stringsOf(s.scales),
		"sign_counts": object{"v_a": va, "v_b": vb, "p_a_sign": sa, "p_b_sign": sb}}, ok
}

// Keep numbers lexical, including in untrusted sign counts.
func decode(data []byte) (object, error) {
	var raw json.RawMessage
	if err := strictjson.DecodeBytes(data, &raw, strictjson.Options{RejectNulls: true, MaxDepth: 10}); err != nil {
		return nil, err
	}
	d := json.NewDecoder(bytes.NewReader(raw))
	d.UseNumber()
	var obj object
	err := d.Decode(&obj)
	return obj, err
}

func solve(in object, mode string) (object, error) {
	if mode == "refute" {
		return refute(in)
	}
	if mode == "" {
		mode, _ = in["mode"].(string)
	}
	if mode == "verify" && in["mode"] == "verify" {
		cert, ok := in["certificate"].(object)
		if !ok || len(in) != 2 {
			return nil, errors.New("expected certificate")
		}
		in = cert
	}
	if mode != "verify" {
		allowed := map[string]bool{"mode": true, "poly": true, "interval": mode == "positivity", "schema_version": true}
		for k := range in {
			if !allowed[k] {
				return nil, fmt.Errorf("unexpected field %q", k)
			}
		}
		if m, ok := in["mode"]; ok && m != mode {
			return nil, errors.New("mode mismatch")
		}
		if v, ok := in["schema_version"]; ok && v != json.Number("1") {
			return nil, errors.New("unsupported schema")
		}
	}
	p, err := parse(in["poly"])
	if err != nil {
		return nil, err
	}
	p = trim(p)
	if len(p) == 0 {
		return nil, errors.New("zero polynomial")
	}
	if mode == "isolate" {
		s := sturm(p)
		m := bound(s.seq[0])
		return object{"mode": mode, "schema_version": 1, "poly": stringsOf(p), "p_sf": stringsOf(s.seq[0]), "roots": s.isolate(new(rat).Neg(m), m)}, nil
	}
	if mode != "positivity" && mode != "verify" {
		return nil, errors.New("expected positivity, isolate or verify")
	}
	ab, err := parse(in["interval"])
	if err != nil || len(ab) != 2 || ab[0].Cmp(ab[1]) >= 0 {
		return nil, errors.New("expected interval [a,b] with a < b")
	}
	s := sturm(p)
	out, ok := certificate(p, ab, s)
	if mode == "verify" {
		// Replaying the primitive PRS fixes every scale and row uniquely.
		// Compare the full JSON value so omitted zero counts cannot pass.
		data, err := json.Marshal(out)
		if err != nil {
			return nil, err
		}
		want, err := decode(data)
		if err != nil || !ok || !reflect.DeepEqual(in, want) {
			return nil, errors.New("invalid positivity certificate")
		}
		return object{"schema_version": 1, "mode": "verify", "verified": true}, nil
	}
	if !ok {
		for _, x := range ab {
			if p.sign(x) <= 0 {
				out["witness"] = object{"x": x.RatString()}
				return out, nil
			}
		}
		out["witness"] = s.isolate(ab[0], ab[1])[0]
	}
	return out, nil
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
	fs := flag.NewFlagSet("sturm-cert", flag.ContinueOnError)
	spec := fs.String("spec", "-", "JSON input file or - for stdin")
	mode := fs.String("mode", "", "positivity, isolate, refute or verify")
	out := fs.String("out", "", "new output file (default stdout)")
	if err := fs.Parse(args); err != nil {
		return err
	}
	if fs.NArg() != 0 {
		return errors.New("unexpected positional arguments")
	}
	if err := checkParents(*spec); err != nil {
		return err
	}
	data, path, info, err := safefile.ReadSpec(*spec, stdin, strictjson.DefaultMaxBytes)
	if err != nil {
		return err
	}
	in, err := decode(data)
	if err != nil {
		return err
	}
	result, err := solve(in, *mode)
	if err != nil {
		return err
	}
	data, err = json.Marshal(result)
	if err != nil {
		return err
	}
	data = append(data, '\n')
	if *out == "" {
		_, err = stdout.Write(data)
		return err
	}
	opts := safefile.PublishOptions{}
	if path != "" {
		opts.NoAliasPaths = []string{path}
	}
	if info != nil {
		opts.NoAliasInfos = []os.FileInfo{info}
	}
	return safefile.PublishAtomic(*out, data, opts)
}

func main() {
	if err := run(os.Args[1:], os.Stdin, os.Stdout); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
