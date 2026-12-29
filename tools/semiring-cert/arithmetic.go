package main

import (
	"container/heap"
	"math/big"
	"math/bits"
	"slices"
)

const (
	maxVars     = 12
	maxTerms    = 4096
	maxDegree   = 256
	maxBits     = 4096
	maxSteps    = 65536
	maxProducts = 1000000
	maxWork     = 20000000
)

type failure string

func require(ok bool, msg string) {
	if !ok {
		panic(failure(msg))
	}
}

// In B only coordinate zero is used (the mask), and c is implicitly one.
type mon [maxVars]uint16
type term struct {
	m mon
	c *big.Int
}
type poly []term

func compare(a, b mon) int { return slices.Compare(a[:], b[:]) }
func equal(a, b poly) bool {
	return slices.EqualFunc(a, b, func(x, y term) bool {
		return x.m == y.m && (x.c == y.c || x.c != nil && y.c != nil && x.c.Cmp(y.c) == 0)
	})
}
func checked(c *big.Int) *big.Int { require(c.BitLen() <= maxBits, "coefficient too wide"); return c }

type budget struct{ work, products int }

func (b *budget) charge(count, cost int) {
	require(count == 0 || cost <= (maxWork-b.work)/count, "work limit")
	b.work += count * cost
}
func (b *budget) reserve(r, s, n int, witness bool) int {
	require(r == 0 || s <= (maxProducts-b.products)/r, "product limit")
	p := r * s
	b.products += p
	if witness {
		b.charge(p, 5)
	} else {
		b.charge(p, 7*bits.Len(uint(min(r, s)))+2*n)
	}
	return p
}

// Replay prepays the declared length. Producers pay both term charges on emission.
type output struct {
	*budget
	prepaid bool
	terms   poly
}

func (o *output) emit(t term) {
	require(len(o.terms) < maxTerms, "support limit")
	if !o.prepaid {
		o.charge(1, 2)
	}
	o.terms = append(o.terms, t)
}
func (o *output) add(a, b poly) {
	o.charge(len(a), 1)
	o.charge(len(b), 1)
	for len(a) > 0 && len(b) > 0 {
		switch compare(a[0].m, b[0].m) {
		case 1:
			o.emit(a[0])
			a = a[1:]
		case -1:
			o.emit(b[0])
			b = b[1:]
		default:
			if a[0].c != nil {
				o.emit(term{a[0].m, checked(new(big.Int).Add(a[0].c, b[0].c))})
			}
			a, b = a[1:], b[1:]
		}
	}
	for _, t := range a {
		o.emit(t)
	}
	for _, t := range b {
		o.emit(t)
	}
}

func product(a, b term) term {
	if a.c == nil {
		return term{m: mon{a.m[0] | b.m[0]}}
	}
	var m mon
	degree := 0
	for i, x := range a.m {
		v := int(x) + int(b.m[i])
		degree += v
		if v < 0 || v > maxDegree || degree > maxDegree {
			panic(failure("degree limit"))
		}
		m[i] = uint16(v)
	}
	return term{m, checked(new(big.Int).Mul(a.c, b.c))}
}

// Stable LSD passes restore row order after OR, which is not monotone.
func radix(row, tmp []uint16, n int) {
	for k := 0; k < n; k++ {
		bit := uint16(1) << k
		i := 0
		for _, x := range row {
			if x&bit != 0 {
				tmp[i] = x
				i++
			}
		}
		for _, x := range row {
			if x&bit == 0 {
				tmp[i] = x
				i++
			}
		}
		copy(row, tmp)
	}
}

type row struct {
	head, factor term
	tail         poly
	masks        []uint16
}
type rows []row

func (h rows) Len() int           { return len(h) }
func (h rows) Less(i, j int) bool { return compare(h[i].head.m, h[j].head.m) > 0 }
func (h rows) Swap(i, j int)      { h[i], h[j] = h[j], h[i] }
func (h *rows) Push(x any)        { *h = append(*h, x.(row)) }
func (h *rows) Pop() any          { i := len(*h) - 1; x := (*h)[i]; *h = (*h)[:i]; return x }

func mergeRows(a, b poly, n int, visit func(term)) {
	if len(a) > len(b) {
		a, b = b, a
	}
	h := make(rows, len(a))
	tmp := make([]uint16, len(b))
	for i, t := range a {
		if t.c != nil {
			h[i] = row{head: product(t, b[0]), factor: t, tail: b[1:]}
			continue
		}
		masks := make([]uint16, len(b))
		for j, u := range b {
			masks[j] = t.m[0] | u.m[0]
		}
		radix(masks, tmp, n)
		h[i] = row{head: term{m: mon{masks[0]}}, masks: masks[1:]}
	}
	heap.Init(&h)
	for len(h) > 0 {
		r := &h[0]
		visit(r.head)
		switch {
		case len(r.tail) > 0:
			r.head = product(r.factor, r.tail[0])
			r.tail = r.tail[1:]
		case len(r.masks) > 0:
			r.head.m[0] = r.masks[0]
			r.masks = r.masks[1:]
		default:
			heap.Pop(&h)
			continue
		}
		heap.Fix(&h, 0)
	}
}

// radixBits is zero for N. Keep the run key even after an even B prefix.
func (o *output) mul(a, b poly, radixBits int, pairs any) {
	p := o.reserve(len(a), len(b), radixBits, pairs != nil)
	var run term
	started, odd := false, false
	flush := func() {
		if started && (run.c != nil || odd) {
			o.emit(run)
		}
	}
	visit := func(t term) {
		if started {
			cmp := compare(run.m, t.m)
			require(cmp >= 0, "unsorted pairs")
			if cmp == 0 {
				if t.c == nil {
					odd = !odd
				} else {
					run.c = checked(new(big.Int).Add(run.c, t.c))
				}
				return
			}
		}
		flush()
		run, started, odd = t, true, true
	}
	if pairs != nil {
		list := tuple(pairs, p)
		seen := make([]bool, p)
		for _, raw := range list {
			pair := tuple(raw, 2)
			i, j := unsigned(pair[0], len(a)-1), unsigned(pair[1], len(b)-1)
			k := i*len(b) + j
			require(!seen[k], "duplicate pair")
			seen[k] = true
			visit(product(a[i], b[j]))
		}
	} else if p > 0 {
		mergeRows(a, b, radixBits, visit)
	}
	flush()
}
