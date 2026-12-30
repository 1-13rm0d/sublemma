package main

import (
	"reflect"
	"slices"
	"strconv"
	"strings"
)

func verifySolution(s spec, sub subst) {
	v := validate(s)
	require(v.dup == nil, "non-pattern solution")
	for n, a := range sub {
		k, ok := v.arity[n]
		require(name(n) && a.Arity >= 0 && a.Arity <= maxArity && (!ok || k == a.Arity), "bad binding")
		v.arity[n] = a.Arity
	}
	rhs := validation{arity: map[string]int{}}
	for _, a := range sub {
		rhs.visit(a.Body, a.Arity, 1, location{})
	}
	require(rhs.dup == nil, "non-pattern body")
	for n, k := range rhs.arity {
		_, bound := sub[n]
		arity, known := v.arity[n]
		require(!bound && (!known || k == arity), "non-idempotent or inconsistent substitution")
	}
	var b budget
	for _, e := range s.Equations {
		require(reflect.DeepEqual(applyMetaSubst(e.L, sub, &b), applyMetaSubst(e.R, sub, &b)), "unsolved equation")
	}
}

// Inspect support without constructing an inverse. If support fits, applying
// the claimed abstraction to a distinct spine uniquely determines its body.
func (m *state) support(f, t *term, d int, l location) (bool, *witness) {
	allowed := func(j int) bool { return j < d || slices.Contains(*f.Spine, j-d) }
	if t.Body != nil {
		return m.support(f, t.Body, d+1, l.at("/body"))
	}
	if t.Meta != "" {
		if t.Meta == f.Meta {
			return false, &witness{location: l, Code: "OCCURS_CHECK", Meta: t.Meta}
		}
		keep := slices.DeleteFunc(slices.Clone(*t.Spine), func(j int) bool { return !allowed(j) })
		if len(keep) != len(*t.Spine) {
			return false, m.project(l, "prune", keep, t)
		}
		return true, nil
	}
	if t.Bvar != nil && !allowed(*t.Bvar) {
		return false, &witness{location: l, Code: "SCOPE_ESCAPE", Meta: f.Meta, Escape: ptr(*t.Bvar - d)}
	}
	for i, a := range *t.Args {
		if ok, w := m.support(f, a, d, l.arg(i)); !ok {
			return false, w
		}
	}
	return true, nil
}

func (m *state) replayEquation(e equation, l location) *witness {
	for {
		a := applyMetaSubst(e.L, m.sub, &m.budget)
		b := applyMetaSubst(e.R, m.sub, &m.budget)
		if a.kind() != b.kind() && (a.Body != nil || b.Body != nil) {
			return &witness{location: l, Code: "TYPE_SHAPE_MISMATCH", LK: a.kind(), RK: b.kind()}
		}
		if a.Body != nil {
			m.emit(step{location: l, Rule: "strip"})
			return m.replayEquation(equation{a.Body, b.Body}, l.at("/body"))
		}
		if a.Args != nil && b.Args != nil {
			p, q := len(*a.Args), len(*b.Args)
			if p != q || a.Const != b.Const || !reflect.DeepEqual(a.Bvar, b.Bvar) {
				return &witness{location: l, Code: "HEAD_CLASH", LH: a.head(), RH: b.head(), LA: &p, RA: &q}
			}
			m.emit(step{location: l, Rule: "decompose"})
			for i, u := range *a.Args {
				if w := m.replayEquation(equation{u, (*b.Args)[i]}, l.arg(i)); w != nil {
					return w
				}
			}
			return nil
		}
		if a.Spine != nil && b.Spine != nil {
			x, y := *a.Spine, *b.Spine
			if a.Meta == b.Meta {
				if slices.Equal(x, y) {
					m.emit(step{location: l, Rule: "identity"})
					return nil
				}
				var keep []int
				for i, j := range y {
					if x[i] == j {
						keep = append(keep, j)
					}
				}
				return m.project(l, "agreement", keep, a)
			}
			common := slices.DeleteFunc(slices.Clone(x), func(j int) bool { return slices.Index(y, j) < 0 })
			return m.project(l, "intersection", common, a, b)
		}
		// Retry projections on the already expanded pair in its original orientation.
		e = equation{a, b}
		side := "/rhs"
		if a.Meta == "" {
			a, b = b, a
			side = "/lhs"
		}
		ok, w := m.support(a, b, 0, l.at(side))
		if w != nil {
			return w
		}
		if !ok {
			continue
		}
		require(len(m.pending) > 0, "missing inversion")
		claim, found := m.pending[0].Bind[a.Meta]
		require(found && claim.Arity == len(*a.Spine), "wrong inversion")
		v := validation{arity: map[string]int{}}
		v.visit(claim.Body, claim.Arity, 1, l)
		require(v.dup == nil && reflect.DeepEqual(renameBvarsSim(claim.Body, *a.Spine, 0, 1, &budget{}), b), "invalid inverse")
		m.emit(step{location: l, Rule: "invert", Bind: subst{a.Meta: claim}})
		return nil
	}
}
func check(c certificate) (err error) {
	defer trap(&err)
	v := validate(c.Spec)
	m := start(c.Spec, v)
	require(c.Trace != nil && len(c.Trace) <= maxSteps, "invalid trace length")
	m.replay = true
	m.pending = c.Trace
	if c.Status == yes {
		require(c.Sub != nil && c.Ref == nil, "invalid success")
		verifySolution(c.Spec, *c.Sub)
	} else {
		require(c.Status == no && c.Sub == nil && c.Ref != nil, "invalid failure")
	}
	if c.Ref != nil && c.Ref.Code == "NON_PATTERN" {
		checkDuplicate(c.Spec, c.Ref)
	}
	w := v.dup
	for i, e := range c.Spec.Equations {
		if w != nil {
			break
		}
		w = m.replayEquation(e, location{Index: i})
	}
	require(len(m.pending) == 0 && reflect.DeepEqual(w, c.Ref), "incorrect refutation or trailing steps")
	if w == nil {
		require(c.Sub != nil && reflect.DeepEqual(m.normalize(), *c.Sub), "not the derived MGU")
	}
	return nil
}

// Navigate the claimed input path independently of the pattern scan.
func checkDuplicate(s spec, w *witness) {
	require(w.Index >= 0 && w.Index < len(s.Equations) && w.Duplicate != nil, "invalid duplicate witness")
	e := s.Equations[w.Index]
	path := strings.Split(w.Path, "/")
	require(len(path) >= 2 && path[0] == "" && (path[1] == "lhs" || path[1] == "rhs"), "bad side")
	t := e.L
	if path[1] == "rhs" {
		t = e.R
	}
	for i := 2; i < len(path); i++ {
		if path[i] == "body" && t.Body != nil {
			t = t.Body
			continue
		}
		require(path[i] == "args" && t.Args != nil && i+1 < len(path), "bad path")
		i++
		j, err := strconv.Atoi(path[i])
		require(err == nil && j >= 0 && j < len(*t.Args), "bad argument")
		t = (*t.Args)[j]
	}
	require(t.Spine != nil && t.Meta == w.Meta, "wrong metavariable")
	count := 0
	for _, j := range *t.Spine {
		if j == *w.Duplicate {
			count++
		}
	}
	require(count >= 2, "no duplicate")
}
