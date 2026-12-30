package main

import (
	"errors"
	"fmt"
	"slices"
	"strings"
	"unicode"
)

const (
	maxDepth   = 128
	maxNodes   = 20000
	maxArity   = 64
	maxContext = 4096
	maxSteps   = 30000
	yes        = "UNIFIABLE"
	no         = "NON_UNIFIABLE"
)

type term struct {
	Body  *term    `json:"body,omitempty"`
	Const string   `json:"const,omitempty"`
	Bvar  *int     `json:"bvar,omitempty"`
	Args  *[]*term `json:"args,omitempty"`
	Meta  string   `json:"meta,omitempty"`
	Spine *[]int   `json:"spine,omitempty"`
}
type equation struct {
	L *term `json:"lhs"`
	R *term `json:"rhs"`
}
type param struct {
	Name string   `json:"name"`
	Deps []string `json:"deps"`
}
type telescope struct {
	Params []param  `json:"params"`
	Target []string `json:"target_deps"`
}
type spec struct {
	Equations []equation            `json:"equations"`
	Context   *int                  `json:"context_depth,omitempty"`
	Tel       *map[string]telescope `json:"telescopes,omitempty"`
}
type binding struct {
	Arity int   `json:"arity"`
	Body  *term `json:"body"`
}
type subst map[string]binding
type location struct {
	Index int    `json:"equation_index"`
	Path  string `json:"path"`
}

func (l location) at(s string) location { return location{l.Index, l.Path + s} }
func (l location) arg(i int) location   { return l.at(fmt.Sprintf("/args/%d", i)) }

type witness struct {
	location
	Code      string   `json:"code"`
	Meta      string   `json:"meta,omitempty"`
	Duplicate *int     `json:"duplicate_bvar,omitempty"`
	Escape    *int     `json:"escaped_bvar,omitempty"`
	LH        string   `json:"lhs_head,omitempty"`
	RH        string   `json:"rhs_head,omitempty"`
	LA        *int     `json:"lhs_arity,omitempty"`
	RA        *int     `json:"rhs_arity,omitempty"`
	LK        string   `json:"lhs_kind,omitempty"`
	RK        string   `json:"rhs_kind,omitempty"`
	Blocked   string   `json:"blocked_var,omitempty"`
	Missing   []string `json:"missing_deps,omitempty"`
}
type step struct {
	location
	Rule  string `json:"rule"`
	Fresh string `json:"fresh,omitempty"`
	Bind  subst  `json:"bindings,omitempty"`
}
type certificate struct {
	Spec   spec     `json:"spec"`
	Status string   `json:"status"`
	Sub    *subst   `json:"substitution,omitempty"`
	Trace  []step   `json:"trace"`
	Ref    *witness `json:"refutation,omitempty"`
}

func ptr[T any](v T) *T { return &v }
func (t *term) kind() string {
	if t.Body != nil {
		return "Lam"
	}
	if t.Meta != "" {
		return "Flex"
	}
	return "Rigid"
}
func (t *term) head() string {
	if t.Bvar != nil {
		return fmt.Sprintf("bvar:%d", *t.Bvar)
	}
	return "const:" + t.Const
}

// Abort only a bounded computation, leaving programming errors visible.
type invalid string

func require(ok bool, msg string) {
	if !ok {
		panic(invalid(msg))
	}
}
func trap(err *error) {
	if r := recover(); r != nil {
		if m, ok := r.(invalid); ok {
			*err = errors.New(string(m))
			return
		}
		panic(r)
	}
}
func name(n string) bool { return len(n) <= 128 && strings.TrimSpace(n) != "" }

// Canonicalize each Unicode simple-fold cycle, matching strictjson's
// equivalence relation for JSON object keys.
func metaKey(n string) string {
	return strings.Map(func(r rune) rune {
		key := r
		for next := unicode.SimpleFold(r); next != r; next = unicode.SimpleFold(next) {
			key = min(key, next)
		}
		return key
	}, n)
}

type validation struct {
	used  map[string]bool
	arity map[string]int
	nodes int
	dup   *witness
}

func (v *validation) visit(t *term, d, level int, l location) {
	v.nodes++
	require(t != nil && level <= maxDepth && v.nodes <= maxNodes, "invalid term size")
	switch {
	case t.Body != nil:
		require(*t == (term{Body: t.Body}), "mixed lambda")
		v.visit(t.Body, d+1, level+1, l.at("/body"))
	case t.Spine != nil:
		x := *t.Spine
		require(*t == (term{Meta: t.Meta, Spine: t.Spine}) && name(t.Meta) && len(x) <= maxArity, "invalid flex")
		k, ok := v.arity[t.Meta]
		require(!ok || k == len(x), "inconsistent arity")
		v.arity[t.Meta] = len(x)
		for i, j := range x {
			require(j >= 0 && j < d, "spine outside context")
			if v.dup == nil && slices.Contains(x[:i], j) {
				v.dup = &witness{location: l, Code: "NON_PATTERN", Meta: t.Meta, Duplicate: ptr(j)}
			}
		}
	default:
		require(t.Args != nil && t.Meta == "" && ((t.Bvar == nil && name(t.Const)) || (t.Const == "" && t.Bvar != nil && *t.Bvar >= 0 && *t.Bvar < d)), "invalid rigid")
		for i, a := range *t.Args {
			v.visit(a, d, level+1, l.arg(i))
		}
	}
}
func validate(s spec) *validation {
	d := 0
	if s.Context != nil {
		d = *s.Context
	}
	require(d >= 0 && d <= maxContext && len(s.Equations) > 0 && len(s.Equations) <= 1024, "invalid problem size")
	v := &validation{arity: map[string]int{}}
	for i, e := range s.Equations {
		v.visit(e.L, d, 1, location{i, "/lhs"})
		v.visit(e.R, d, 1, location{i, "/rhs"})
	}
	v.used = make(map[string]bool, len(v.arity))
	for n := range v.arity {
		key := metaKey(n)
		require(!v.used[key], "case-colliding metavariable names")
		v.used[key] = true
	}
	return v
}

type budget struct{ work int }

func (b *budget) charge(n int) { b.work += n; require(b.work <= 1000000, "work limit exceeded") }

// Substitute all formals in one traversal. Local binders shield smaller indices.
func renameBvarsSim(t *term, x []int, local, depth int, b *budget) *term {
	return transform(t, nil, x, local, depth, 0, b)
}
func applyMetaSubst(t *term, s subst, b *budget) *term { return transform(t, s, nil, 0, 1, 0, b) }
func transform(t *term, s subst, x []int, local, depth, hops int, b *budget) *term {
	b.charge(1 + len(t.Const) + len(t.Meta))
	require(depth <= maxDepth && hops <= 256, "expansion depth exceeded")
	rename := func(j int) int {
		if x == nil || j < local {
			return j
		}
		p := len(x) - 1 - (j - local)
		require(p >= 0, "unbound formal")
		return x[p] + local
	}
	u := *t
	switch {
	case t.Body != nil:
		u.Body = transform(t.Body, s, x, local+1, depth+1, hops, b)
	case t.Meta != "":
		y := slices.Clone(*t.Spine)
		b.charge(len(y))
		for i, j := range y {
			y[i] = rename(j)
		}
		if a, ok := s[t.Meta]; ok {
			require(a.Arity == len(y), "bad application")
			r := renameBvarsSim(a.Body, y, 0, depth, b)
			return transform(r, s, nil, 0, depth, hops+1, b)
		}
		u.Spine = &y
	default:
		if t.Bvar != nil {
			u.Bvar = ptr(rename(*t.Bvar))
		}
		b.charge(len(*t.Args))
		args := make([]*term, len(*t.Args))
		for i, a := range *t.Args {
			args[i] = transform(a, s, x, local, depth+1, hops, b)
		}
		u.Args = &args
	}
	return &u
}
