package main

import (
	"fmt"
	"strings"
)

type term struct {
	Var  string  `json:"var,omitempty"`
	Fn   string  `json:"fn,omitempty"`
	Args []*term `json:"args,omitzero"`
}

func blank(s string) bool { return strings.TrimSpace(s) == "" }

func flatten(t *term, a map[string]int) ([]string, error) {
	var seq []string
	var visit func(*term) error
	visit = func(t *term) error {
		if t.Var != "" {
			if blank(t.Var) || t.Fn != "" || t.Args != nil {
				return fmt.Errorf("invalid variable")
			}
			seq = append(seq, "*")
			return nil
		}
		arity, ok := a[t.Fn]
		if !ok || arity != len(t.Args) {
			return fmt.Errorf("unknown function or wrong arity for %q", t.Fn)
		}
		seq = append(seq, t.Fn)
		for _, arg := range t.Args {
			if err := visit(arg); err != nil {
				return err
			}
		}
		return nil
	}
	if err := visit(t); err != nil {
		return nil, err
	}
	balance := 0
	for i, k := range seq {
		balance += a[k] - 1
		if i < len(seq)-1 && balance < 0 {
			return nil, fmt.Errorf("early term boundary")
		}
	}
	if balance != -1 {
		return nil, fmt.Errorf("invalid final balance")
	}
	return seq, nil
}

// Separate namespaces rename the two inputs apart without changing names
// shared by repeated occurrences within either input.
type ref struct {
	*term
	right bool
}
type variable struct {
	name  string
	right bool
}

func (r ref) key() variable { return variable{r.Var, r.right} }

func IsUnifiable(left, right *term) bool {
	bindings := map[variable]ref{}
	resolve := func(x ref) ref {
		for x.Var != "" {
			y, ok := bindings[x.key()]
			if !ok {
				break
			}
			x = y
		}
		return x
	}
	var occurs func(variable, ref, map[ref]bool) bool
	occurs = func(v variable, x ref, seen map[ref]bool) bool {
		x = resolve(x)
		if x.Var != "" {
			return v == x.key()
		}
		if seen[x] {
			return false
		}
		seen[x] = true
		for _, arg := range x.Args {
			if occurs(v, ref{arg, x.right}, seen) {
				return true
			}
		}
		return false
	}
	type equation struct{ x, y ref }
	pending := []equation{{ref{left, false}, ref{right, true}}}
	seen := map[equation]bool{}
	for len(pending) > 0 {
		e := pending[len(pending)-1]
		pending = pending[:len(pending)-1]
		x, y := resolve(e.x), resolve(e.y)
		if x.Var == "" {
			x, y = y, x
		}
		if x.Var != "" {
			if y.Var != "" && x.key() == y.key() {
				continue
			}
			if occurs(x.key(), y, map[ref]bool{}) {
				return false
			}
			bindings[x.key()] = y
			continue
		}
		if x.Fn != y.Fn || len(x.Args) != len(y.Args) {
			return false
		}
		pair := equation{x, y}
		if seen[pair] {
			continue
		}
		seen[pair] = true
		for i, arg := range x.Args {
			pending = append(pending, equation{ref{arg, x.right}, ref{y.Args[i], y.right}})
		}
	}
	return true
}

// Structural candidate oracle treats each variable occurrence independently.
func compatible(s, q *term, mode string) bool {
	if s.Var != "" || q.Var != "" {
		return mode == "unify" || s.Var != "" && (mode == "generalization" || q.Var != "")
	}
	if s.Fn != q.Fn {
		return false
	}
	for i, arg := range s.Args {
		if !compatible(arg, q.Args[i], mode) {
			return false
		}
	}
	return true
}
