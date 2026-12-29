package main

import (
	"encoding/json"
	"reflect"
	"testing"
)

func variable(s string) object { return object{"kind": "var", "name": s} }
func bind(kind, name string, a, b object) object {
	return object{"kind": kind, "binder": name, "domain": a, "body": b}
}

func enumerate(depth int) []object {
	out := []object{variable("x"), variable("y")}
	if depth == 0 {
		return out
	}
	prev := enumerate(depth - 1)
	for _, a := range prev {
		for _, b := range prev {
			out = append(out, object{"kind": "app", "fn": a, "arg": b})
			for _, name := range []string{"x", "y"} {
				for _, kind := range []string{"lam", "pi"} {
					out = append(out, bind(kind, name, a, b))
				}
			}
		}
	}
	return out
}

// Match names against paired binders, stopping when either side shadows.
type context struct {
	left, right string
	outer       *context
}

func alpha(a, b object, c *context) bool {
	if a["kind"] != b["kind"] {
		return false
	}
	switch a["kind"] {
	case "var":
		for ; c != nil; c = c.outer {
			x, y := a["name"] == c.left, b["name"] == c.right
			if x || y {
				return x && y
			}
		}
		return a["name"] == b["name"]
	case "app":
		return alpha(a["fn"].(object), b["fn"].(object), c) && alpha(a["arg"].(object), b["arg"].(object), c)
	default:
		return alpha(a["domain"].(object), b["domain"].(object), c) && alpha(a["body"].(object), b["body"].(object), &context{a["binder"].(string), b["binder"].(string), c})
	}
}

func treeEqual(g graph, i, j uint32) bool {
	a, b := g.Nodes[i], g.Nodes[j]
	if a.Tag != b.Tag || a.Aux != b.Aux || a.BinderInfo != b.BinderInfo {
		return false
	}
	x, y := a.children(), b.children()
	for p := range x {
		if !treeEqual(g, x[p], y[p]) {
			return false
		}
	}
	return true
}

func quotient(t *testing.T, g graph, m Mode) graph {
	t.Helper()
	q, err := g.quotient(m)
	if err != nil {
		t.Fatal(err)
	}
	return q
}

func TestParity(t *testing.T) {
	terms := enumerate(2)
	if len(terms) != 2422 {
		t.Fatal(len(terms))
	}
	var b builder
	for _, term := range terms {
		r, err := b.term(term, nil)
		if err != nil {
			t.Fatal(err)
		}
		b.Roots = append(b.Roots, r)
	}
	q := quotient(t, b.graph, ModeSort)
	for i, a := range terms {
		for j, v := range terms[:i+1] {
			want := alpha(a, v, nil)
			if want != treeEqual(b.graph, b.Roots[i], b.Roots[j]) || want != (q.Roots[i] == q.Roots[j]) {
				t.Fatalf("pair %d %d", i, j)
			}
		}
	}
	for _, mode := range []Mode{ModeHash, ModeCollide} {
		h := quotient(t, b.graph, mode)
		if len(h.Nodes) != len(q.Nodes) || !reflect.DeepEqual(q, quotient(t, h, ModeSort)) {
			t.Fatal(mode)
		}
	}
}

func TestScope(t *testing.T) {
	x, y := variable("x"), variable("y")
	typ := object{"kind": "const", "name": "T"}
	lam := func(s string, v object) object { return bind("lam", s, typ, v) }
	let := func(s string, a, v, b object) object {
		return object{"kind": "let", "binder": s, "type": a, "value": v, "body": b}
	}
	metadata := lam("x", x)
	metadata["info"] = json.Number("1")
	for i, tc := range []struct {
		a, b object
		want bool
	}{
		{lam("x", x), lam("y", y), true},
		{lam("x", y), lam("y", y), false},
		{lam("x", lam("y", x)), lam("x", lam("x", x)), false},
		{lam("x", variable("f")), lam("y", variable("g")), false},
		{lam("x", x), metadata, false},
		{let("x", x, x, x), let("y", x, x, y), true},
		{let("x", x, x, x), let("y", y, x, y), false},
		{let("x", x, x, x), let("y", x, y, y), false},
		{lam("x", let("x", x, x, x)), lam("y", let("z", y, y, variable("z"))), true},
		{lam("x", let("x", x, x, x)), lam("y", let("z", y, y, y)), false},
		{bind("pi", "x", x, x), bind("pi", "y", y, y), false},
		{typ, variable("T"), false},
	} {
		g, err := parse(object{"left": tc.a, "right": tc.b}, true)
		if err != nil {
			t.Fatal(err)
		}
		for _, m := range []Mode{ModeSort, ModeHash, ModeCollide} {
			q := quotient(t, g, m)
			if (q.Roots[0] == q.Roots[1]) != tc.want {
				t.Fatal(i, m)
			}
		}
	}
}
