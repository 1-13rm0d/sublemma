package main

import (
	"fmt"
	"reflect"
	"slices"
)

// A projected telescope retains the original names even across permutations.
type guard struct {
	names []string
	tele  telescope
}
type state struct {
	budget
	arity   map[string]int
	guards  map[string][]guard
	sub     subst
	serial  int
	trace   []step
	replay  bool
	pending []step
}

func start(s spec, v *validation) *state {
	m := &state{arity: v.arity, guards: map[string][]guard{}, sub: subst{}, trace: []step{}}
	if s.Tel != nil {
		for n, t := range *s.Tel {
			k, ok := m.arity[n]
			require(ok && len(t.Params) == k, "bad telescope arity")
			names := []string{}
			deps := func(ds []string) {
				require(len(ds) <= k, "too many dependencies")
				for i, d := range ds {
					require(slices.Contains(names, d) && !slices.Contains(ds[:i], d), "invalid dependency")
				}
			}
			for _, p := range t.Params {
				require(name(p.Name) && p.Name != "target" && !slices.Contains(names, p.Name), "invalid parameter")
				deps(p.Deps)
				names = append(names, p.Name)
			}
			deps(t.Target)
			m.guards[n] = []guard{{names, t}}
		}
	}
	return m
}
func (m *state) fresh(k int) string {
	for {
		m.serial++
		n := fmt.Sprintf("_H%d", m.serial)
		if _, ok := m.arity[n]; !ok {
			m.arity[n] = k
			return n
		}
	}
}
func (m *state) emit(s step) {
	require(len(m.trace) < maxSteps, "step limit")
	if m.replay {
		require(len(m.pending) > 0 && reflect.DeepEqual(s, m.pending[0]), "invalid trace step")
		m.pending = m.pending[1:]
	}
	for n, a := range s.Bind {
		m.sub[n] = a
	}
	m.trace = append(m.trace, s)
}
func (m *state) project(l location, rule string, keep []int, heads ...*term) *witness {
	h := m.fresh(len(keep))
	bindings := subst{}
	for _, f := range heads {
		x := *f.Spine
		positions := make([]int, len(keep))
		formal := make([]int, len(keep))
		for i, j := range keep {
			positions[i] = slices.Index(x, j)
			formal[i] = len(x) - 1 - positions[i]
		}
		for _, g := range m.guards[f.Meta] {
			names := make([]string, len(keep))
			for i, p := range positions {
				names[i] = g.names[p]
			}
			blocked := func(n string, deps []string) *witness {
				var missing []string
				for _, d := range deps {
					m.charge(1 + len(names))
					if !slices.Contains(names, d) {
						missing = append(missing, d)
					}
				}
				if len(missing) == 0 {
					return nil
				}
				return &witness{location: l, Code: "DEP_PRUNE_BLOCKED", Meta: f.Meta, Blocked: n, Missing: missing}
			}
			for _, p := range g.tele.Params {
				m.charge(1 + len(names))
				if slices.Contains(names, p.Name) {
					if w := blocked(p.Name, p.Deps); w != nil {
						return w
					}
				}
			}
			if w := blocked("target", g.tele.Target); w != nil {
				return w
			}
			m.guards[h] = append(m.guards[h], guard{names, g.tele})
		}
		delete(m.guards, f.Meta)
		bindings[f.Meta] = binding{len(x), &term{Meta: h, Spine: &formal}}
	}
	m.emit(step{l, rule, h, bindings})
	if m.replay {
		for _, head := range heads {
			got := applyMetaSubst(head, bindings, &budget{})
			require(got.Meta == h && slices.Equal(*got.Spine, keep), "incorrect projection")
		}
	}
	return nil
}

func (m *state) flexPair(a, b *term, l location) *witness {
	keep := []int{}
	for i, j := range *a.Spine {
		if a.Meta == b.Meta {
			if j == (*b.Spine)[i] {
				keep = append(keep, j)
			}
		} else if slices.Contains(*b.Spine, j) {
			keep = append(keep, j)
		}
	}
	if a.Meta != b.Meta {
		return m.project(l, "intersection", keep, a, b)
	}
	if len(keep) < len(*a.Spine) {
		return m.project(l, "agreement", keep, a)
	}
	m.emit(step{location: l, Rule: "identity"})
	return nil
}

// Stop at the first necessary projection. Restart inversion after committing it,
// so repeated occurrences also see the new binding.
func (m *state) invert(f, r *term, d int, l location) (*term, *witness) {
	x := *f.Spine
	inv := func(j int) int {
		if j < d {
			return j
		}
		p := slices.Index(x, j-d)
		if p < 0 {
			return -1
		}
		return len(x) - 1 - p + d
	}
	u := *r
	switch {
	case r.Body != nil:
		body, w := m.invert(f, r.Body, d+1, l.at("/body"))
		if body == nil {
			return nil, w
		}
		u.Body = body
	case r.Meta != "":
		if r.Meta == f.Meta {
			return nil, &witness{location: l, Code: "OCCURS_CHECK", Meta: f.Meta}
		}
		keep, y := []int{}, []int{}
		for _, j := range *r.Spine {
			if v := inv(j); v >= 0 {
				keep = append(keep, j)
				y = append(y, v)
			}
		}
		if len(keep) < len(*r.Spine) {
			return nil, m.project(l, "prune", keep, r)
		}
		u.Spine = &y
	default:
		if r.Bvar != nil {
			j := inv(*r.Bvar)
			if j < 0 {
				return nil, &witness{location: l, Code: "SCOPE_ESCAPE", Meta: f.Meta, Escape: ptr(*r.Bvar - d)}
			}
			u.Bvar = &j
		}
		args := make([]*term, len(*r.Args))
		for i, t := range *r.Args {
			a, w := m.invert(f, t, d, l.arg(i))
			if a == nil {
				return nil, w
			}
			args[i] = a
		}
		u.Args = &args
	}
	return &u, nil
}
func (m *state) unify(a, b *term, l location) *witness {
	for {
		a = applyMetaSubst(a, m.sub, &m.budget)
		b = applyMetaSubst(b, m.sub, &m.budget)
		switch {
		case a.Body != nil && b.Body != nil:
			m.emit(step{location: l, Rule: "strip"})
			return m.unify(a.Body, b.Body, l.at("/body"))
		case a.Body != nil || b.Body != nil:
			return &witness{location: l, Code: "TYPE_SHAPE_MISMATCH", LK: a.kind(), RK: b.kind()}
		case a.Meta != "" && b.Meta != "":
			return m.flexPair(a, b, l)
		case a.Meta != "" || b.Meta != "":
			f, r, side := a, b, "/rhs"
			if f.Meta == "" {
				f, r, side = b, a, "/lhs"
			}
			body, w := m.invert(f, r, 0, l.at(side))
			if w != nil {
				return w
			}
			if body == nil {
				continue
			}
			// Even a failing prefix must fit the checker's per-binding limit.
			v := validation{arity: map[string]int{}}
			v.visit(body, len(*f.Spine), 1, l)
			require(v.dup == nil, "invalid inverted body")
			m.emit(step{location: l, Rule: "invert", Bind: subst{f.Meta: {len(*f.Spine), body}}})
			return nil
		default:
			if a.head() != b.head() || len(*a.Args) != len(*b.Args) {
				return &witness{location: l, Code: "HEAD_CLASH", LH: a.head(), RH: b.head(), LA: ptr(len(*a.Args)), RA: ptr(len(*b.Args))}
			}
			m.emit(step{location: l, Rule: "decompose"})
			for i, t := range *a.Args {
				if w := m.unify(t, (*b.Args)[i], l.arg(i)); w != nil {
					return w
				}
			}
			return nil
		}
	}
}
func (m *state) normalize() subst {
	out := subst{}
	for n, a := range m.sub {
		out[n] = binding{a.Arity, applyMetaSubst(a.Body, m.sub, &m.budget)}
	}
	return out
}
func solve(s spec) (c certificate, err error) {
	defer trap(&err)
	v := validate(s)
	m := start(s, v)
	w := v.dup
	for i, e := range s.Equations {
		if w != nil {
			break
		}
		w = m.unify(e.L, e.R, location{Index: i})
	}
	c = certificate{Spec: s, Status: no, Trace: m.trace, Ref: w}
	if w == nil {
		c.Status = yes
		c.Sub = ptr(m.normalize())
		verifySolution(s, *c.Sub)
	}
	return c, nil
}
