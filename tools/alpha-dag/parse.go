package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"strconv"

	"github.com/1-13rm0d/sublemma/tools/internal/strictjson"
)

const maxBytes = 4 << 20

type object = map[string]any
type document object

func (d *document) UnmarshalJSON(b []byte) error {
	dec := json.NewDecoder(bytes.NewReader(b))
	dec.UseNumber()
	return dec.Decode((*object)(d))
}

func decode(b []byte) (object, error) {
	var d document
	err := strictjson.DecodeBytes(b, &d, strictjson.Options{MaxBytes: maxBytes, MaxDepth: 256, RejectNulls: true})
	return object(d), err
}

func number(v any) (uint32, error) {
	s, _ := v.(json.Number)
	n, err := strconv.ParseUint(string(s), 10, 32)
	if err != nil {
		return 0, errors.New("expected unsigned 32-bit integer")
	}
	return uint32(n), nil
}

type builder struct {
	graph
	symbols map[string]uint32
}

func (b *builder) symbol(s string) uint32 {
	if id, ok := b.symbols[s]; ok {
		return id
	}
	if b.symbols == nil {
		b.symbols = make(map[string]uint32)
	}
	// Each new symbol belongs to a distinct, size-checked leaf.
	id := uint32(len(b.Symbols))
	b.Symbols = append(b.Symbols, s)
	b.symbols[s] = id
	return id
}

func (b *builder) add(k NodeKey) (uint32, error) {
	if len(b.Nodes) >= maxNodes {
		return 0, errors.New("too many nodes")
	}
	b.Nodes = append(b.Nodes, k)
	return uint32(len(b.Nodes) - 1), nil
}

func (b *builder) term(v any, stack []string) (uint32, error) {
	m, _ := v.(object)
	kind, _ := m["kind"].(string)
	k := NodeKey{Tag: Tag(kind)}
	invalid := errors.New("unknown term constructor or invalid fields")
	if len(b.Nodes) >= maxNodes {
		return 0, errors.New("too many nodes")
	}
	switch kind {
	case "var", "const":
		s, _ := m["name"].(string)
		if s == "" || len(m) != 2 {
			return 0, invalid
		}
		if kind == "var" {
			for i := len(stack) - 1; i >= 0; i-- {
				if stack[i] == s {
					return b.add(NodeKey{Tag: TagBound, Aux: uint32(len(stack) - 1 - i)})
				} // depth <= 256
			}
			k.Tag = TagFree
		}
		k.Aux = b.symbol(s)
	case "app":
		if len(m) != 3 {
			return 0, invalid
		}
		var err error
		k.Child0, err = b.term(m["fn"], stack)
		if err != nil {
			return 0, err
		}
		k.Child1, err = b.term(m["arg"], stack)
		if err != nil {
			return 0, err
		}
	case "lam", "pi", "let":
		name, _ := m["binder"].(string)
		if name == "" {
			return 0, invalid
		}
		fields := 3
		var err error
		if info, ok := m["info"]; ok {
			fields++
			k.BinderInfo, err = number(info)
			if err != nil {
				return 0, err
			}
		}
		field := "domain"
		body := &k.Child1
		if kind == "let" {
			field = "type"
			body = &k.Child2
			fields++
		}
		if domain, ok := m[field]; ok {
			fields++
			k.Child0, err = b.term(domain, stack)
		} else if kind == "pi" {
			return 0, invalid
		} else {
			k.Child0, err = b.add(NodeKey{Tag: TagMissing})
		}
		if err != nil {
			return 0, err
		}
		if len(m) != fields {
			return 0, invalid
		}
		if kind == "let" {
			k.Child1, err = b.term(m["value"], stack)
			if err != nil {
				return 0, err
			}
		}
		*body, err = b.term(m["body"], append(stack, name))
		if err != nil {
			return 0, err
		}
	default:
		return 0, invalid
	}
	return b.add(k)
}

func parse(d object, equiv bool) (graph, error) {
	if !equiv && d["nodes"] != nil {
		return raw(d, false)
	}
	terms, _ := d["terms"].([]any)
	switch {
	case len(d) == 1 && len(terms) > 0 && len(terms) <= maxNodes && (!equiv || len(terms) == 2):
	case !equiv && len(d) == 1 && d["term"] != nil:
		terms = []any{d["term"]}
	case equiv && len(d) == 2 && d["left"] != nil && d["right"] != nil:
		terms = []any{d["left"], d["right"]}
	default:
		return graph{}, errors.New("invalid term document")
	}
	var b builder
	for _, t := range terms {
		id, err := b.term(t, nil)
		if err != nil {
			return graph{}, err
		}
		b.Roots = append(b.Roots, id)
	}
	return b.graph, nil
}

func raw(d object, wire bool) (graph, error) {
	rows, _ := d["nodes"].([]any)
	roots, _ := d["roots"].([]any)
	if len(d) != 2 || len(rows) == 0 || len(rows) > maxNodes || len(roots) == 0 || len(roots) > maxNodes {
		return graph{}, errors.New("invalid forest fields or size")
	}
	var b builder
	for i, row := range rows {
		m, _ := row.(object)
		s, _ := m["const"].(string)
		pair, _ := m["app"].([]any)
		switch {
		case len(m) == 1 && s != "":
			b.Nodes = append(b.Nodes, NodeKey{Tag: TagConst, Aux: b.symbol(s)})
		case len(m) == 1 && len(pair) == 2:
			x, e := number(pair[0])
			y, f := number(pair[1])
			limit := len(rows)
			if wire {
				limit = i
			}
			if e != nil || f != nil || x >= uint32(limit) || y >= uint32(limit) {
				return graph{}, fmt.Errorf("invalid children at node %d", i)
			}
			b.Nodes = append(b.Nodes, NodeKey{Tag: TagApp, Child0: x, Child1: y})
		default:
			return graph{}, fmt.Errorf("invalid node %d", i)
		}
	}
	for _, v := range roots {
		r, err := number(v)
		if err != nil || r >= uint32(len(rows)) {
			return graph{}, errors.New("invalid root")
		}
		b.Roots = append(b.Roots, r)
	}
	return b.graph, nil
}
