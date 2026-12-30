package main

import (
	"fmt"
	"slices"
	"strings"
)

func (p *parser) bind() bool {
	if !p.take("∀") {
		return true
	}
	paren := p.take("(")
	for namePattern.MatchString(p.peek()) {
		n := p.peek()
		if slices.Contains(p.names, n) || len(p.names) >= 3 {
			return false
		}
		p.names = append(p.names, n)
		p.take(n)
	}
	if len(p.names) == 0 || !p.take(":") {
		return false
	}
	p.signed = p.take("Int") || p.take("ℤ")
	return (p.signed || p.take("Nat") || p.take("ℕ")) && (!paren || p.take(")")) && p.take(",")
}

func disprove(goal string) (any, error) {
	p := lex(goal)
	if p == nil || !p.bind() {
		return nil, invalid
	}
	e := p.finish(true)
	if e == nil {
		return nil, invalid
	}
	env := map[string]int64{}
	var search func(int) (bool, error)
	search = func(i int) (bool, error) {
		if i == len(p.names) {
			v, ok := e.eval(env, p.signed)
			if !ok {
				return false, invalid
			}
			return v == 0, nil
		}
		start := 0
		if p.signed {
			start = -6
		}
		for n := start; n <= 8; n++ {
			env[p.names[i]] = int64(n)
			found, err := search(i + 1)
			if err != nil || found {
				return found, err
			}
		}
		return false, nil
	}
	found, err := search(0)
	if err != nil {
		return nil, err
	}
	if !found {
		return map[string]string{"status": "no_counterexample"}, nil
	}
	proof := "by decide"
	if len(p.names) > 0 {
		var args []string
		for _, n := range p.names {
			args = append(args, fmt.Sprintf("(%d)", env[n]))
		}
		proof = "by\n  intro h\n  exact absurd (h " + strings.Join(args, " ") + ") (by decide)"
	}
	return map[string]any{"status": "refuted", "assignment": env, "lean": "example : ¬ (" + goal + ") := " + proof}, nil
}
