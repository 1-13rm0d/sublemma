package main

import (
	"bytes"
	"fmt"
	"math/bits"
	"math/rand"
	"reflect"
	"slices"
	"strings"
	"testing"
)

var alphabet = map[string]int{"c0": 0, "c1": 0, "f": 2, "u": 1, "v": 1}

func app(fn string, args ...*term) *term { return &term{Fn: fn, Args: args} }

var x, y, c0, c1 = &term{Var: "x"}, &term{Var: "y"}, app("c0"), app("c1")

func f(l, r *term) *term { return app("f", l, r) }
func u(a *term) *term    { return app("u", a) }
func flat(t *testing.T, a *term) []string {
	s, err := flatten(a, alphabet)
	if err != nil {
		t.Fatal(err)
	}
	return s
}

func checkAVL(t *testing.T, a *avl, lo, hi string) (int, int) {
	if a == nil {
		return 0, 0
	}
	key := a.child.edge[0]
	if key <= lo || hi != "" && key >= hi {
		t.Fatal("key order")
	}
	lh, ls := checkAVL(t, a.left, lo, key)
	rh, rs := checkAVL(t, a.right, key, hi)
	if lh-rh > 1 || rh-lh > 1 || a.height != 1+max(lh, rh) || a.size != ls+rs+1 {
		t.Fatal("invalid AVL")
	}
	checkAVL(t, a.child.children, "", "")
	return a.height, a.size
}

func TestVersions(t *testing.T) {
	e := engine{version{&RadixNode{}, nil}, make(map[string]version, 100)}
	var history [][]entry
	for i := 0; i < 96; i++ {
		id := fmt.Sprint(i)
		var m allocations
		e.root, m = Insert(e.root, []string{id}, id, 97)
		factor := 3 * bits.Len(98)
		if m.Radix != 2 || m.Shared != i || m.AVL > 6*factor || m.Steps > 4*factor {
			t.Fatal(i, m)
		}
		checkAVL(t, e.root.children, "", "")
		if err := e.Snapshot(id); err != nil {
			t.Fatal(err)
		}
		history = append(history, Enumerate(e.root))
	}
	for i, want := range history {
		name := fmt.Sprint(i)
		if err := e.Rollback(name); err != nil {
			t.Fatal(err)
		}
		if !reflect.DeepEqual(Enumerate(e.root), want) {
			t.Fatal(i)
		}
	}
	if n := testing.AllocsPerRun(100, func() {
		if e.Rollback("0") != nil {
			panic("rollback")
		}
	}); n != 0 {
		t.Fatal(n)
	}
	e.saved["slot"] = version{}
	if n := testing.AllocsPerRun(100, func() {
		e.saved["slot"] = version{}
		if e.Snapshot("slot") != nil {
			panic("snapshot")
		}
	}); n != 0 {
		t.Fatal(n)
	}
	base := e.root
	a, _ := Insert(base, []string{"0"}, "A", 97)
	e.root = a
	if err := e.Rollback("0"); err != nil || e.root != base {
		t.Fatal(err)
	}
	b, _ := Insert(e.root, []string{"0"}, "B", 97)
	for root, want := range map[*RadixNode][]string{base: {"0"}, a: {"0", "A"}, b: {"0", "B"}} {
		got, _ := Retrieve(root, []string{"0"}, map[string]int{"0": 0}, "exact")
		if !slices.Equal(got, want) {
			t.Fatal(got)
		}
	}
}

func TestRandomCorpora(t *testing.T) {
	rng := rand.New(rand.NewSource(163))
	var gen func(int) *term
	gen = func(d int) *term {
		if d > 0 {
			switch rng.Intn(5) {
			case 0, 1:
				return f(gen(d-1), gen(d-1))
			case 2:
				return u(gen(d - 1))
			case 3:
				return app("v", gen(d-1))
			}
		}
		return []*term{x, y, c0, c1}[rng.Intn(4)]
	}
	for trial := range 128 {
		root := &RadixNode{}
		corpus := map[string]*term{}
		var want []entry
		for i := range 24 {
			id := fmt.Sprint(i)
			a := gen(4)
			s := flat(t, a)
			corpus[id] = a
			want = append(want, entry{id, s})
			var m allocations
			root, m = Insert(root, s, id, 6)
			factor := (len(s) + 2) * 3
			if m.Radix > len(s)+3 || m.AVL > 6*factor || m.Steps > 4*factor {
				t.Fatal(m)
			}
		}
		checkAVL(t, root.children, "", "")
		slices.SortFunc(want, func(a, b entry) int {
			if d := slices.Compare(a.Seq, b.Seq); d != 0 {
				return d
			}
			return strings.Compare(a.ID, b.ID)
		})
		if !reflect.DeepEqual(Enumerate(root), want) {
			t.Fatal(trial)
		}
		for range 8 {
			q := gen(4)
			for _, mode := range []string{"unify", "exact", "generalization"} {
				ids, _ := Retrieve(root, flat(t, q), alphabet, mode)
				if !slices.IsSorted(ids) {
					t.Fatal(ids)
				}
				for id, a := range corpus {
					hit := slices.Contains(ids, id)
					if hit != compatible(a, q, mode) || mode == "unify" && !hit && IsUnifiable(a, q) {
						t.Fatal(trial, id, mode)
					}
				}
			}
		}
	}
}

func TestOracle(t *testing.T) {
	for _, tc := range []struct {
		a, b *term
		want bool
	}{
		{x, u(x), true}, {f(x, x), f(c0, c1), false}, {f(x, x), f(y, u(y)), false},
		{f(x, u(x)), f(u(y), y), false}, {f(x, x), f(y, c1), true},
	} {
		if IsUnifiable(tc.a, tc.b) != tc.want {
			t.Fatal(tc)
		}
	}
}

func TestBroadTraversal(t *testing.T) {
	for _, h := range []int{4, 6, 8} {
		root := &RadixNode{}
		q := f(x, c1)
		count := 1 << h
		for i := range count {
			w := c0
			for j := range h {
				if i&(1<<j) == 0 {
					w = u(w)
				} else {
					w = app("v", w)
				}
			}
			a := f(w, c0)
			if IsUnifiable(a, q) {
				t.Fatal(i)
			}
			root, _ = Insert(root, flat(t, a), fmt.Sprint(i), 6)
		}
		ids, m := Retrieve(root, flat(t, q), alphabet, "unify")
		if len(ids) != 0 || m.Positions < 2*count {
			t.Fatal(h, ids, m)
		}
	}
	root := &RadixNode{}
	l, r := c0, c1
	q := f(x, x)
	for i := range 32 {
		a := f(l, r)
		if IsUnifiable(a, q) {
			t.Fatal(i)
		}
		root, _ = Insert(root, flat(t, a), fmt.Sprint(i), 6)
		l, r = u(l), u(r)
	}
	ids, _ := Retrieve(root, flat(t, q), alphabet, "unify")
	if len(ids) != 32 {
		t.Fatal(ids)
	}
}

func TestAblations(t *testing.T) {
	for _, tc := range []struct {
		stored, query *term
		disabled      string
	}{
		{f(x, c0), f(c1, c0), "exact"}, {f(u(c0), c1), f(x, c1), "generalization"},
	} {
		root, _ := Insert(&RadixNode{}, flat(t, tc.stored), "a", 6)
		for _, mode := range []string{"unify", "generalization", "exact"} {
			ids, _ := Retrieve(root, flat(t, tc.query), alphabet, mode)
			want := mode == "unify" || mode == "generalization" && tc.disabled == "exact"
			if (len(ids) == 1) != want {
				t.Fatal(tc.disabled, mode)
			}
		}
	}
}

const ops = `{"alphabet":{"c":0,"u":1},"operations":[`
const insert = `{"op":"insert","term_id":"i","term":{"fn":"c"}}`
const save = `{"op":"snapshot","name":"s"}`

func TestCLI(t *testing.T) {
	input := ops + save + "," + insert + `,{"op":"query","term":{"var":"x"}},{"op":"rollback","name":"s"},{"op":"insert","term_id":"i","term":{"fn":"u","args":[{"fn":"c","args":[]}]}},{"op":"enumerate"}]}`
	var b bytes.Buffer
	if err := run(nil, strings.NewReader(input), &b); err != nil {
		t.Fatal(err)
	}
	data := b.String()
	b.Reset()
	verify := func(s string) error { return run([]string{"-mode", "verify"}, strings.NewReader(s), &b) }
	if err := verify(data); err != nil || b.String() != "{\"status\":\"verified\"}\n" {
		t.Fatal(err, b.String())
	}
	for _, change := range [][2]string{{`"radix_allocs":2`, `"radix_allocs":1`}, {`"avl_steps":0,`, ""}, {`"candidates":["i"]`, `"candidates":[]`}, {`"flattened_seq":["u","c"]`, `"flattened_seq":[]`}, {"passed", "failed"}} {
		bad := strings.Replace(data, change[0], change[1], 1)
		if bad == data || verify(bad) == nil {
			t.Fatal(change)
		}
	}
}
func TestReject(t *testing.T) {
	valid := ops + insert + "]}"
	for _, s := range []string{
		valid + "{}", valid + " null", `{}`, ops + "null]}", ops + save + "," + save + "]}", ops + insert + "," + insert + "]}",
		strings.Replace(valid, `"c":0`, `"c":-1`, 1),
		strings.Replace(valid, `"c":0`, `"c":0,"c":0`, 1),
		strings.Replace(valid, `"c":0`, `"c":0,"*":0`, 1),
		strings.Replace(valid, `"c":0`, `"c":0," ":1`, 1),
		strings.Replace(valid, `"fn"`, `"FN"`, 1),
		strings.Replace(valid, `"fn"`, `"other"`, 1),
		strings.Replace(valid, `"fn"`, `"fn":"c","fn"`, 1),
		ops + `{"op":"rollback","name":"bad"}]}`, ops + `{"op":"bad"}]}`,
		ops + `{"op":"query","mode":"bad","term":{"var":"x"}}]}`,
	} {
		if run(nil, strings.NewReader(s), &bytes.Buffer{}) == nil {
			t.Fatal(s)
		}
	}
	for _, bad := range []string{`"fn":"u"`, `"fn":"z"`, `"var":""`, `"var":"x","fn":"c"`, `"var":"x","args":[]`, `"fn":"c","args":[null]`, ""} {
		s := strings.Replace(valid, `"fn":"c"`, bad, 1)
		if run(nil, strings.NewReader(s), &bytes.Buffer{}) == nil {
			t.Fatal(s)
		}
	}
}
