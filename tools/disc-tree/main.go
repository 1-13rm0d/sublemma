package main

import (
	"bytes"
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"os"
	"reflect"
	"slices"

	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
	"github.com/1-13rm0d/sublemma/tools/internal/strictjson"
)

type spec struct {
	Alphabet   map[string]int `json:"alphabet"`
	Operations []operation    `json:"operations"`
}
type operation struct {
	Op   string `json:"op"`
	ID   string `json:"term_id,omitempty"`
	Name string `json:"name,omitempty"`
	Term *term  `json:"term,omitempty"`
	Mode string `json:"mode,omitempty"`
}
type result struct {
	allocations
	traversal
	Candidates *[]string `json:"candidates,omitempty"`
	Matches    *[]string `json:"unifiable_matches,omitempty"`
	Entries    *[]entry  `json:"entries,omitempty"`
}
type transcript struct {
	Spec       spec     `json:"spec"`
	Results    []result `json:"results"`
	Invariants string   `json:"invariants"`
}
type record struct {
	entry
	t    *term
	prev *record
}
type version struct {
	root *RadixNode
	head *record
}
type engine struct {
	version
	saved map[string]version
}

func (e *engine) Snapshot(name string) error {
	if e.saved[name].root != nil || blank(name) {
		return fmt.Errorf("invalid or duplicate snapshot %q", name)
	}
	e.saved[name] = e.version
	return nil
}
func (e *engine) Rollback(name string) error {
	v := e.saved[name]
	if v.root == nil {
		return fmt.Errorf("unknown snapshot %q", name)
	}
	e.version = v
	if e.root != v.root || e.head != v.head {
		return fmt.Errorf("rollback mismatch")
	}
	return nil
}

func (e *engine) apply(o *operation, a map[string]int) (result, error) {
	var r result
	switch o.Op {
	case "snapshot", "rollback":
		if o.ID != "" || o.Term != nil || o.Mode != "" {
			return r, fmt.Errorf("unexpected snapshot fields")
		}
		if o.Op == "snapshot" {
			return r, e.Snapshot(o.Name)
		}
		return r, e.Rollback(o.Name)
	case "enumerate":
		if *o != (operation{Op: "enumerate"}) {
			return r, fmt.Errorf("unexpected enumeration fields")
		}
		entries := Enumerate(e.root)
		var expected []entry
		for p := e.head; p != nil; p = p.prev {
			expected = append(expected, p.entry)
		}
		slices.SortFunc(expected, func(x, y entry) int {
			if d := slices.Compare(x.Seq, y.Seq); d != 0 {
				return d
			}
			return bytes.Compare([]byte(x.ID), []byte(y.ID))
		})
		if !slices.EqualFunc(entries, expected, func(x, y entry) bool { return x.ID == y.ID && slices.Equal(x.Seq, y.Seq) }) {
			return r, fmt.Errorf("enumeration mismatch")
		}
		r.Entries = &entries
		return r, nil
	case "insert", "query":
		if o.Term == nil || o.Name != "" {
			return r, fmt.Errorf("expected term and no snapshot name")
		}
	default:
		return r, fmt.Errorf("unknown operation %q", o.Op)
	}
	seq, err := flatten(o.Term, a)
	if err != nil {
		return r, err
	}
	if o.Op == "insert" {
		if blank(o.ID) || o.Mode != "" {
			return r, fmt.Errorf("expected term_id and no mode")
		}
		for p := e.head; p != nil; p = p.prev {
			if p.ID == o.ID {
				return r, fmt.Errorf("duplicate term_id %q", o.ID)
			}
		}
		root, m := Insert(e.root, seq, o.ID, len(a)+1)
		if m.Radix > m.RadixBound || int64(m.AVL) > m.AVLBound || int64(m.Steps) > m.StepBound {
			return r, fmt.Errorf("allocation or step bound exceeded")
		}
		e.version = version{root, &record{entry{o.ID, seq}, o.Term, e.head}}
		r.allocations = m
		return r, nil
	}
	if o.ID != "" {
		return r, fmt.Errorf("unexpected query term_id")
	}
	switch o.Mode {
	case "":
		o.Mode = "unify"
	case "exact", "generalization", "unify":
	default:
		return r, fmt.Errorf("unknown query mode %q", o.Mode)
	}
	ids, m := Retrieve(e.root, seq, a, o.Mode)
	expected, matches := []string{}, []string{}
	for p := e.head; p != nil; p = p.prev {
		candidate := compatible(p.t, o.Term, o.Mode)
		if candidate {
			expected = append(expected, p.ID)
		}
		if (candidate || o.Mode == "unify") && IsUnifiable(p.t, o.Term) {
			if !candidate {
				return r, fmt.Errorf("missed unifier %q", p.ID)
			}
			matches = append(matches, p.ID)
		}
	}
	slices.Sort(expected)
	slices.Sort(matches)
	if !slices.Equal(ids, expected) {
		return r, fmt.Errorf("candidate mismatch")
	}
	r.traversal = m
	r.Candidates = &ids
	r.Matches = &matches
	return r, nil
}

func replay(s spec) (transcript, error) {
	t := transcript{Spec: s, Results: []result{}, Invariants: "passed"}
	if s.Alphabet == nil || s.Operations == nil {
		return t, fmt.Errorf("alphabet and operations required")
	}
	for k, v := range s.Alphabet {
		if blank(k) || k == "*" || v < 0 {
			return t, fmt.Errorf("invalid symbol %q or arity", k)
		}
	}
	saved := make(map[string]version)
	for _, o := range s.Operations {
		if o.Op == "snapshot" {
			saved[o.Name] = version{}
		}
	}
	e := engine{version{&RadixNode{}, nil}, saved}
	remaining := strictjson.DefaultMaxBytes
	for i := range s.Operations {
		r, err := e.apply(&s.Operations[i], s.Alphabet)
		if err != nil {
			return t, fmt.Errorf("operation %d: %w", i, err)
		}
		// Bound repeated enumeration and query output before retaining it.
		part, err := json.Marshal(r)
		if err != nil {
			return t, err
		}
		remaining -= int64(len(part))
		if remaining < 0 {
			return t, fmt.Errorf("results exceed verification size limit")
		}
		t.Results = append(t.Results, r)
	}
	return t, nil
}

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
	fs := flag.NewFlagSet("disc-tree", flag.ContinueOnError)
	mode := fs.String("mode", "run", "run or verify")
	path := fs.String("spec", "-", "JSON file or - for stdin")
	if err := fs.Parse(args); err != nil {
		return err
	}
	verify := *mode == "verify"
	if fs.NArg() != 0 || (!verify && *mode != "run") {
		return fmt.Errorf("expected -mode run or verify")
	}
	data, _, _, err := safefile.ReadSpec(*path, in, strictjson.DefaultMaxBytes)
	if err != nil {
		return err
	}
	var input transcript
	var dst any = &input.Spec
	if verify {
		dst = &input
	}
	opts := strictjson.Options{DisallowUnknownFields: true, RejectNulls: true, RejectNullArrayElements: true, MaxDepth: 256}
	if !verify {
		opts.MaxDepth--
	}
	if err := strictjson.DecodeBytes(data, dst, opts); err != nil {
		return err
	}
	canonical, err := json.Marshal(dst)
	if err != nil {
		return err
	}
	if !equalJSON(data, canonical) {
		return fmt.Errorf("missing, empty or incorrectly spelled field")
	}
	t, err := replay(input.Spec)
	if err != nil {
		return err
	}
	encoded, err := json.Marshal(t)
	if err != nil {
		return err
	}
	if verify {
		if !bytes.Equal(encoded, canonical) {
			return fmt.Errorf("transcript differs from replay")
		}
		_, err = fmt.Fprintln(out, `{"status":"verified"}`)
		return err
	}
	if int64(len(encoded)) >= strictjson.DefaultMaxBytes {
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
