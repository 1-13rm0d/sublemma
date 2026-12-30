package main

import (
	"errors"
	"strconv"
)

type table [9]int

func (t table) lawful(k int, rule string) bool {
	for _, v := range t[:k*k] {
		if !in(v, k) {
			return false
		}
	}
	for a := range k {
		for b := range k {
			ab := t[a*k+b]
			if rule != "Cong" && ab != t[b*k+a] {
				return false
			}
			if rule == "ACPerm" {
				for c := range k {
					if t[ab*k+c] != t[a*k+t[b*k+c]] {
						return false
					}
				}
			}
		}
	}
	return true
}

func operations(k int, rule string) []table {
	var standard [7]table
	for a := range k {
		for b := range k {
			for i, v := range []int{(a + b) % k, (a * b) % k, a, b, min(a, b), max(a, b), (a ^ b) % k} {
				standard[i][a*k+b] = v
			}
		}
	}
	var result []table
	add := func(t table) {
		if t.lawful(k, rule) {
			result = append(result, t)
		}
	}
	for _, t := range standard {
		add(t)
	}
	// Enumerate symmetric tables via their upper triangle. For unrestricted
	// ternary-domain application, take a bounded sample of base-k codes.
	count := k * k
	if rule != "Cong" {
		count = k * (k + 1) / 2
	}
	size := 1
	for range count {
		size *= k
	}
	for code := 0; code < size; code += 1 + size/1024 {
		var t table
		digits := code
		for a := range k {
			for b := range k {
				if rule != "Cong" && b < a {
					t[a*k+b] = t[b*k+a]
					continue
				}
				t[a*k+b] = digits % k
				digits /= k
			}
		}
		add(t)
	}
	return result
}

type model struct {
	k         int
	constants map[string]int
	ops       map[head]table
}

func (m model) separates(p problem, values []int) bool {
	for i, n := range p.Nodes {
		h, args := n.term()
		if h.rule == "" {
			values[i] = m.constants[n.Name]
			continue
		}
		t := m.ops[h]
		v := values[args[0]]
		for _, j := range args[1:] {
			v = t[v*m.k+values[j]]
		}
		values[i] = v
	}
	for _, a := range p.Assumptions {
		if values[a[0]] != values[a[1]] {
			return false
		}
	}
	return values[p.Goal[0]] != values[p.Goal[1]]
}

type modelResult struct {
	Status    string           `json:"status"`
	Domain    int              `json:"domain_size,omitempty"`
	Constants map[string]int   `json:"constants,omitempty"`
	Tables    map[string][]int `json:"tables,omitempty"`
	Left      *int             `json:"lhs_value,omitempty"`
	Right     *int             `json:"rhs_value,omitempty"`
}

func (m model) verifyModel(p problem) (modelResult, error) {
	if m.k != 2 && m.k != 3 {
		return modelResult{}, errors.New("invalid domain")
	}
	// Unused declarations all denote min, so even very large declaration
	// counts need only one exhaustive check for this shared table.
	var unused table
	for a := range m.k {
		for b := range m.k {
			unused[a*m.k+b] = min(a, b)
		}
	}
	if !unused.lawful(m.k, "ACPerm") {
		return modelResult{}, errors.New("invalid default operation")
	}
	tables := map[string][]int{}
	for h, t := range m.ops {
		if !t.lawful(m.k, h.rule) {
			return modelResult{}, errors.New("invalid operation")
		}
		name := "app"
		if h.rule == "Comm" {
			name = "comm:" + strconv.Itoa(h.op)
		}
		if h.rule == "ACPerm" {
			name = "ac:" + strconv.Itoa(h.op)
		}
		tables[name] = t[:m.k*m.k]
	}
	// Replay from the exported tables, folding AC children from the right.
	values := make([]int, len(p.Nodes))
	for i, n := range p.Nodes {
		if n.Name != "" {
			if v, ok := m.constants[n.Name]; !ok || !in(v, m.k) {
				return modelResult{}, errors.New("invalid constant")
			}
			values[i] = m.constants[n.Name]
			continue
		}
		name := "app"
		var children []int
		switch {
		case n.App != nil:
			children = n.App[:]
		case n.Comm != nil:
			name = "comm:" + strconv.Itoa(n.Comm[0])
			children = n.Comm[1:]
		default:
			name = "ac:" + strconv.Itoa(n.AC.Op)
			children = n.AC.Children
		}
		t, ok := tables[name]
		if !ok {
			return modelResult{}, errors.New("missing table")
		}
		v := values[children[len(children)-1]]
		for j := len(children) - 2; j >= 0; j-- {
			v = t[m.k*values[children[j]]+v]
		}
		values[i] = v
	}
	for _, a := range p.Assumptions {
		if values[a[0]] != values[a[1]] {
			return modelResult{}, errors.New("false assumption")
		}
	}
	if values[p.Goal[0]] == values[p.Goal[1]] {
		return modelResult{}, errors.New("equal goal")
	}
	return modelResult{"REFUTED", m.k, m.constants, tables, &values[p.Goal[0]], &values[p.Goal[1]]}, nil
}

func refute(p problem) (modelResult, error) {
	var names []string
	var heads []head
	seen := map[head]bool{}
	cost := len(p.Nodes) + len(p.Assumptions)
	for _, n := range p.Nodes {
		h, args := n.term()
		cost += len(args)
		if n.Name != "" {
			names = append(names, n.Name)
		} else if !seen[h] {
			heads = append(heads, h)
			seen[h] = true
		}
	}
	values := make([]int, len(p.Nodes))
	for _, k := range []int{2, 3} {
		m := model{k, map[string]int{}, map[head]table{}}
		choices := map[string][]table{}
		for _, h := range heads {
			if choices[h.rule] == nil {
				choices[h.rule] = operations(k, h.rule)
			}
		}
		budget := min(8192, 200000/cost)
		assignments := 1
		for range names {
			assignments = min(129, assignments*k)
		}
		for trial := 0; trial < budget; trial++ {
			digits := trial / assignments
			for _, h := range heads {
				pool := choices[h.rule]
				m.ops[h] = pool[digits%len(pool)]
				digits /= len(pool)
			}
			if digits != 0 {
				break
			}
			digits = trial % assignments
			for i, name := range names {
				// Sample single-constant perturbations for large signatures.
				if assignments == 129 && digits > 0 {
					m.constants[name] = 0
					if i == (digits-1)/(k-1) {
						m.constants[name] = 1 + (digits-1)%(k-1)
					}
				} else {
					m.constants[name] = digits % k
					digits /= k
				}
			}
			if m.separates(p, values) {
				return m.verifyModel(p)
			}
		}
	}
	return modelResult{Status: "NO_WITNESS"}, nil
}
