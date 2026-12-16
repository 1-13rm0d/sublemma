package certkern

import (
	"math/big"
	"math/bits"
	"sync"
)

// W mirrors `structure W` (s a b c r d).
type W struct{ S, A, B, C, R, D N }

// X mirrors `structure X` (w s q u i).
type X struct {
	W          W
	S, Q, U, I N
}

// Pair is a (Z, bound) table entry.
type Pair struct {
	Z int64
	L int
}

// Row is one `((Z, bound), hints)` row of an r-table.
type Row struct {
	E     Pair
	Hints []int64
}

// Gt is `Bool × ℕ × ℕ` (gate op, input i, input j); d=true is OR.
type Gt struct {
	D    bool
	I, J int
}

// K holds the per-certificate data and every derived constant.
type K struct {
	NN   uint
	AA   N
	HX   N
	HY   N
	TG   N
	RawP []N

	FM2, R16, MM16, GG16, MD16, U16 N
	LNN, LN2, LN4, LM1, LM2, LM4    uint
	RL, PLN, AAR, HXR, HYR, MRR     N
	TOPR, GMD, FPM, FULL, FF        N
	G13, G12                        N
	MM                              uint

	// Optional search-node counter / budget (nil = off).  Use Counted().
	cnt *int64
	lim int64
}

func laneL(w uint, L []N) N {
	r := new(big.Int)
	for i := len(L) - 1; i >= 0; i-- {
		r = add(shl(r, w), L[i])
	}
	return r
}

func rep(n int, x N) []N {
	L := make([]N, n)
	for i := range L {
		L[i] = x
	}
	return L
}

func geo(w uint, n int) N {
	r := new(big.Int)
	for i := 0; i < n; i++ {
		r = add(shl(r, w), one)
	}
	return r
}

// NewK derives all constants from the per-graph data.
func NewK(NN uint, AA, HX, HY, TG N, rawP []N) *K {
	k := &K{NN: NN, AA: AA, HX: HX, HY: HY, TG: TG, RawP: rawP, MM: 214}
	WL := 2*NN + 1
	k.FM2 = sub(pow2(2*NN), one)
	k.R16 = laneL(WL, rep(16, one))
	k.MM16 = laneL(WL, rep(16, k.FM2))
	k.GG16 = laneL(WL, rep(16, pow2(2*NN)))
	k.MD16 = sub(pow2(WL), nat(32))
	k.U16 = laneL(5, rep(16, one))
	k.LNN, k.LN2, k.LN4 = 12*NN, 24*NN, 48*NN
	k.LM1, k.LM2, k.LM4 = 13*NN, 26*NN, 52*NN
	k.RL = geo(NN, 12)
	k.PLN = pow2(k.LNN)
	k.AAR = mul(AA, k.RL)
	k.HXR = mul(HX, geo(NN, 84))
	k.HYR = mul(HY, geo(NN, 84))
	k.MRR = mul(sub(pow2(NN), pow2(64)), geo(NN, 84))
	k.TOPR = shl(geo(NN, 72), k.LM1)
	if NN > 0 {
		k.GMD = sub(pow2(NN-1), one)
	} else {
		k.GMD = zero
	}
	k.FPM = sub(pow2(64), one)
	k.FULL = sub(pow2(NN), one)
	k.FF = sub(pow2(k.MM), one)
	k.G13 = geo(13, 7)
	k.G12 = geo(12, 7)
	return k
}

// ---------------------------------------------------------------- hz4

func (k *K) spInto(dst, tmp *big.Int, d bool, l, s N) {
	tmp.Rsh(s, k.NN)
	tmp.And(tmp, l)
	dst.Xor(s, tmp)
	if d {
		dst.And(dst, l)
		return
	}
	tmp.And(s, l)
	dst.And(dst, tmp)
}

func (k *K) sp(d bool, l, s N) N {
	var tmp big.Int
	dst := new(big.Int)
	k.spInto(dst, &tmp, d, l, s)
	if dst.Sign() == 0 {
		return zero
	}
	return dst
}

func (k *K) cov(d bool, l N, v []W) N {
	if len(v) == 0 {
		return zero
	}
	r := new(big.Int)
	var spBuf, tmp big.Int
	for _, w := range v {
		k.spInto(&spBuf, &tmp, d, l, w.S)
		r.Or(r, &spBuf)
	}
	if r.Sign() == 0 {
		return zero
	}
	return r
}

func (k *K) twice(d bool, l N, v []W) N {
	if len(v) < 2 {
		return zero
	}
	r := new(big.Int)
	var c, spBuf, tmp big.Int
	for i := len(v) - 1; i >= 0; i-- {
		k.spInto(&spBuf, &tmp, d, l, v[i].S)
		tmp.And(&spBuf, &c)
		r.Or(r, &tmp)
		c.Or(&c, &spBuf)
	}
	if r.Sign() == 0 {
		return zero
	}
	return r
}

func (k *K) hit(f, e N) bool {
	return and3NonZero(f, e, k.HX) && and3NonZero(f, e, k.HY)
}

func (k *K) hits(f N, m []N) bool {
	for _, e := range m {
		if k.hit(f, e) {
			return true
		}
	}
	return false
}

func (k *K) flag(d bool, l, o N, w W) N { return add(and(k.sp(d, l, w.S), o), k.AA) }

// rect: is there a "rectangle" between two flagged members of v.
func (k *K) rect(d bool, l, o N, v []W, m []N) bool {
	for _, w := range v {
		f := k.flag(d, l, o, w)
		if k.hits(f, m) {
			return true
		}
		m = append([]N{f}, m...)
	}
	return false
}

// Cm mirrors `structure Cm` (a b : List Nat).
type Cm struct{ A, B []N }

func app(x, y []N) []N { return append(append([]N{}, x...), y...) }

func (k *K) join(kk func([]Cm) bool, f N, cs []Cm, S, O []N, R []Cm) bool {
	if len(cs) == 0 {
		return kk(append([]Cm{{S, O}}, R...))
	}
	c, ih := cs[0], cs[1:]
	if k.hits(f, c.A) {
		if k.hits(f, c.B) {
			return true
		}
		return k.join(kk, f, ih, app(c.B, S), app(c.A, O), R)
	}
	if k.hits(f, c.B) {
		return k.join(kk, f, ih, app(c.A, S), app(c.B, O), R)
	}
	return k.join(kk, f, ih, S, O, append([]Cm{c}, R...))
}

func (k *K) bip(l, o N, v []W, cs []Cm) bool {
	if len(v) == 0 {
		return false
	}
	f := k.flag(false, l, o, v[0])
	ih := func(cs []Cm) bool { return k.bip(l, o, v[1:], cs) }
	return k.join(ih, f, cs, []N{f}, nil, nil)
}

type H = func([]W) bool
type MK = func(H) bool

func wd(w W, d N) W { return W{w.S, w.A, w.B, w.C, w.R, d} }

// ins: insert o into v (sorted strictly descending by s); fail on duplicate.
func ins(o W, v []W, h H) bool {
	for i, w := range v {
		if le(w.S, o.S) {
			if eq(o.S, w.S) {
				return false
			}
			r := make([]W, 0, len(v)+1)
			r = append(r, v[:i]...)
			r = append(r, o)
			r = append(r, v[i:]...)
			return h(r)
		}
	}
	r := make([]W, 0, len(v)+1)
	r = append(r, v...)
	r = append(r, o)
	return h(r)
}

func child(f func(z N, v []W) bool, g N, kb bool, mk MK, z N) bool {
	if !hasAllBits(z, g) {
		return false
	}
	if kb {
		return false
	}
	return mk(func(v []W) bool { return f(z, v) })
}

func (k *K) zfl(np, q, nc N) N {
	if nc.Sign() == 0 {
		return zero
	}
	t := new(big.Int)
	t.And(q, k.FM2)
	t.Mul(t, k.R16)
	t.And(t, np)
	t.Add(t, k.MM16)
	t.And(t, k.GG16)
	t.Rsh(t, 2*k.NN)
	tMod := mod(t, k.MD16)
	if k.U16.Cmp(tMod) <= 0 {
		return zero
	}
	t.Sub(k.U16, tMod)
	t.And(t, nc)
	if t.Sign() == 0 {
		return zero
	}
	return t
}

func mu(f N) N {
	if f.Sign() == 0 {
		return zero
	}
	r := new(big.Int).Lsh(f, 5)
	return r.Sub(r, f)
}

func rmkL(sa N, ka bool, da N, sc N, kc bool, dc N, v []W) []W {
	r := make([]W, 0, len(v))
	for _, w := range v {
		switch {
		case eq(w.S, sa):
			if ka {
				r = append(r, wd(w, da))
			}
		case eq(w.S, sc):
			if kc {
				r = append(r, wd(w, dc))
			}
		default:
			r = append(r, w)
		}
	}
	return r
}

func rmk(sa N, ka bool, da N, sc N, kc bool, dc N, v []W) MK {
	return func(h H) bool { return h(rmkL(sa, ka, da, sc, kc, dc, v)) }
}

func rmkB(sa, da, sc, dc, d0 N, v []W, h H) bool {
	if isZ(d0) {
		return h(v)
	}
	return h(rmkL(sa, true, da, sc, true, dc, v))
}

func put(m, s, x, y N, v []W, d N, h H) bool {
	if isZ(s) || eq(s, m) {
		return false
	}
	return ins(W{s, x, y, or(x, y), zero, d}, v, h)
}

type CF = func(kb bool, mk MK, z N) bool
type PutF = func(d N, h H) bool

func kids(c CF, e, n int, z, u, w, fA, fC N, a, c2 W, oa, oc, ka, kc, kb bool, mk PutF) bool {
	fN := sub(sub(sub(u, w), fA), fC)
	sA := mu(add(w, fA))
	sC := mu(add(w, fC))
	if oa && oc {
		d := add(add(fN, and(mu(add(fN, fA)), a.D)), and(mu(add(fN, fC)), c2.D))
		if c(false, func(h H) bool {
			return mk(d, func(r []W) bool { return h(rmkL(a.S, false, zero, c2.S, false, zero, r)) })
		}, sub(sub(z, and(sC, a.D)), and(sA, c2.D))) {
			return true
		}
	}
	if n+1 <= e {
		if oc {
			d := add(fN, and(mu(add(fN, fC)), c2.D))
			if c(ka, func(h H) bool {
				return mk(d, func(r []W) bool { return h(rmkL(a.S, true, and(sC, a.D), c2.S, false, zero, r)) })
			}, sub(sub(z, a.C), and(sA, c2.D))) {
				return true
			}
		}
		if oa {
			d := add(fN, and(mu(add(fN, fA)), a.D))
			if c(kc, func(h H) bool {
				return mk(d, func(r []W) bool { return h(rmkL(a.S, false, zero, c2.S, true, and(sA, c2.D), r)) })
			}, sub(sub(z, and(sC, a.D)), c2.C)) {
				return true
			}
		}
	}
	if n+2 <= e {
		if c(kb, func(h H) bool {
			return mk(fN, func(r []W) bool { return rmkB(a.S, and(sC, a.D), c2.S, and(sA, c2.D), add(a.D, c2.D), r, h) })
		}, sub(sub(z, a.C), c2.C)) {
			return true
		}
	}
	return false
}

// HF is the `h : W → W → Bool⁵ → Nat³ → Bool` continuation built by mid.
type HF = func(a, c W, oa, oc, ka, kc, kb bool, s, x, y N) bool

type FZ = func(z N, v []W) bool

func (k *K) mid(f FZ, m, g, np N, e, n int, z N, v []W) HF {
	return func(a, c W, oa, oc, ka, kc, kb bool, s, x, y N) bool {
		zz := add(z, and(a.C, c.C))
		w := or(x, y)
		zzw := sub(zz, w)
		if !hasAllBits(zzw, g) {
			return false
		}
		u := shr(g, 4)
		nc := sub(u, or(or(a.C, c.C), w))
		eA := k.zfl(np, xor(a.S, s), nc)
		eC := k.zfl(np, xor(c.S, s), sub(nc, eA))
		z2 := sub(zzw, add(eA, eC))
		if !hasAllBits(z2, g) {
			return false
		}
		fA := add(eA, sub(c.C, and(c.C, w)))
		fC := add(eC, sub(a.C, and(a.C, w)))
		cf := func(kb bool, mk MK, z N) bool { return child(f, g, kb, mk, z) }
		mk := func(d N, h H) bool { return put(m, s, x, y, v, d, h) }
		return kids(cf, e, n, z2, u, w, fA, fC, a, c, oa, oc, ka, kc, kb, mk)
	}
}

func (k *K) nck(d bool, l, C, T N, kp bool, a, o N) bool {
	if d {
		return true
	}
	var x N
	if kp {
		x = C
	} else {
		x = or(T, xor(C, and(C, k.sp(false, l, a))))
	}
	var spBuf, tmp big.Int
	k.spInto(&spBuf, &tmp, false, l, o)
	return orEquals(x, &spBuf, l)
}

type KF = func(kp bool, a, o N) bool
type FQ = func(q, z N, v []W) bool

func (k *K) nots(f FQ, K KF, m, g N, e, n int, z, q, lo N, v, r []W) bool {
	for _, a := range r {
		as1 := add(a.S, one)
		if eq(as1, q) || le(as1, lo) {
			continue
		}
		z1 := sub(z, a.C)
		u := sub(shr(g, 4), a.C)
		// keep-case (Y2) is the major premise, evaluated first
		if n <= e && hasAllBits(z1, g) {
			s := xor(a.S, m)
			if K(false, a.S, s) {
				if ins(W{s, a.B, a.A, a.C, zero, add(u, a.D)}, v, func(v2 []W) bool {
					return child(func(z N, v []W) bool { return f(s, z, v) }, g, false,
						rmk(a.S, false, zero, a.S, false, zero, v2), z1)
				}) {
					return true
				}
			}
		}
		z2 := sub(z1, a.C)
		if n+1 <= e && hasAllBits(z2, g) {
			s := xor(a.S, m)
			if K(true, a.S, s) {
				if ins(W{s, a.B, a.A, a.C, zero, u}, v, func(v2 []W) bool {
					return child(func(z N, v []W) bool { return f(s, z, v) }, g, false,
						rmk(a.S, true, zero, a.S, true, zero, v2), z2)
				}) {
					return true
				}
			}
		}
	}
	return false
}

func pos(t int) bool { return t > 0 }

func (k *K) wst(d bool, l N, v []W) N { return xor(l, k.twice(d, l, v)) }

func (k *K) cv(d bool, l N, v []W, b func() bool) bool {
	if d {
		return b()
	}
	if eq(k.cov(d, l, v), l) {
		return b()
	}
	return false
}

// ---------------------------------------------------------------- hz6

type edgScratch struct {
	a, b, c, tmp big.Int
}

var edgPool = sync.Pool{
	New: func() any { return new(edgScratch) },
}

func modInto(dst, a, b *big.Int) {
	if b.Sign() == 0 {
		dst.Set(a)
		return
	}
	if a.Sign() == 0 {
		dst.SetUint64(0)
		return
	}
	if a.Sign() < 0 || b.Sign() < 0 {
		dst.Mod(a, b)
		return
	}
	if a.Cmp(b) < 0 {
		dst.Set(a)
		return
	}
	bl := uint(b.BitLen())
	if bl > 0 && b.TrailingZeroBits() == bl-1 {
		k := bl - 1
		if k == 0 {
			dst.SetUint64(0)
			return
		}
		if uint(a.BitLen()) <= k {
			dst.Set(a)
			return
		}
		ws := a.Bits()
		wordBits := uint(bits.UintSize)
		nWords := (k + wordBits - 1) / wordBits
		if int(nWords) > len(ws) {
			dst.Set(a)
			return
		}
		out := dst.Bits()
		if cap(out) < int(nWords) {
			out = make([]big.Word, nWords)
		} else {
			out = out[:nWords]
		}
		copy(out, ws[:nWords])
		if rem := k % wordBits; rem != 0 {
			out[nWords-1] &= (big.Word(1) << rem) - 1
		}
		dst.SetBits(out)
		return
	}
	if b.IsUint64() {
		dst.SetUint64(modUint64(a, b.Uint64()))
		return
	}
	dst.Mod(a, b)
}

func dblInPlace(dst, tmp *big.Int, m uint) {
	if dst.Sign() == 0 || m == 0 {
		return
	}
	tmp.Lsh(dst, m)
	dst.Or(dst, tmp)
}

func (k *K) edg(d bool, l, o N, v []W) N {
	sc := edgPool.Get().(*edgScratch)
	defer edgPool.Put(sc)

	// 1. pkd(d, l, v) -> sc.a
	sc.a.SetUint64(0)
	for i, w := range v {
		k.spInto(&sc.b, &sc.tmp, d, l, w.S)
		if sc.b.Sign() == 0 {
			continue
		}
		sc.tmp.Lsh(&sc.b, k.NN*uint(len(v)-1-i))
		sc.a.Or(&sc.a, &sc.tmp)
	}

	// 2. F = mod(add(and(pkd, mul(o, k.RL)), k.AAR), k.PLN) -> sc.c
	if sc.a.Sign() != 0 && o.Sign() != 0 && k.RL.Sign() != 0 {
		sc.b.Mul(o, k.RL)
		sc.a.And(&sc.a, &sc.b)
	} else {
		sc.a.SetUint64(0)
	}
	sc.a.Add(&sc.a, k.AAR)
	modInto(&sc.c, &sc.a, k.PLN)

	// 3. G = eg1(F) -> sc.a
	if sc.c.Sign() == 0 {
		sc.a.SetUint64(0)
	} else {
		sc.a.Set(&sc.c)
		dblInPlace(&sc.a, &sc.tmp, k.LNN)
		dblInPlace(&sc.a, &sc.tmp, k.LN2)
		dblInPlace(&sc.a, &sc.tmp, k.LN4)
		sc.b.Set(&sc.c)
		dblInPlace(&sc.b, &sc.tmp, k.LM1)
		dblInPlace(&sc.b, &sc.tmp, k.LM2)
		dblInPlace(&sc.b, &sc.tmp, k.LM4)
		sc.a.And(&sc.a, &sc.b)
	}

	// 4. eg2(G) -> fresh immutable N (shr(..., 1) never aliases &sc.a)
	sc.b.And(&sc.a, k.HXR)
	sc.b.Add(&sc.b, k.MRR)
	sc.c.And(&sc.a, k.HYR)
	sc.c.Add(&sc.c, k.MRR)
	sc.b.And(&sc.b, &sc.c)
	sc.b.And(&sc.b, k.TOPR)
	modInto(&sc.a, &sc.b, k.GMD)
	return shr(&sc.a, 1)
}

func f12(w N) N {
	lo, hi := low128(w)
	const mask48 = (uint64(1) << 48) - 1
	a := (lo & mask48) | (lo >> 48) | ((hi & 0xffffffff) << 16)
	b := (a | (a >> 24)) & 0xffffff
	c := (b | (b >> 12)) & 0xfff
	return nat(int64(c))
}

func f13(w N) N {
	lo, hi := low128(w)
	const mask52 = (uint64(1) << 52) - 1
	const mask40 = (uint64(1) << 40) - 1
	const mask26 = (uint64(1) << 26) - 1
	a := (lo & mask52) | (lo >> 52) | ((hi & mask40) << 12)
	b := (a | (a >> 26)) & mask26
	c := (b | (b >> 13)) & 0xfff
	return nat(int64(c))
}

func (k *K) nbr(e, S N) N {
	return or(f12(and(e, mul(S, k.G13))), f13(and(e, mul(S, k.G12))))
}

func (k *K) bfs(e N, fuel int, A, B N, kk func(N) bool) bool {
	for ; fuel > 0; fuel-- {
		a := or(A, k.nbr(e, B))
		b := or(B, k.nbr(e, a))
		if !andIsZero(a, b) {
			return true
		}
		if orEqualsOr(A, B, a, b) {
			return kk(or(a, b))
		}
		A, B = a, b
	}
	return false
}

func (k *K) nonb(e N, fuel int, r N) bool {
	if fuel == 0 || isZ(r) {
		return false
	}
	return k.bfs(e, 12, gcdPow2(r, 11), zero, func(c N) bool {
		return k.nonb(e, fuel-1, sub(r, and(r, c)))
	})
}

func (k *K) nonbip(e N) bool { return k.nonb(e, 12, or(f12(e), f13(e))) }

func (k *K) tch(i N) N { return or(mul(i, k.G13), mul(i, k.G12)) }
func (k *K) del(e, i N) N {
	t := k.tch(i)
	return xor(or(e, t), t)
}

type Kap = func(N) bool
type Kap2 = func(N, N) bool
type TF = func(Kap, Kap2) bool

func kF(N) bool     { return false }
func kF2(N, N) bool { return false }
func kT2(N, N) bool { return true }

func (k *K) tst1(h N, F TF) bool {
	if k.nonbip(h) {
		return false
	}
	return F(func(i N) bool { return !isZ(k.del(h, i)) }, kT2)
}

func (k *K) tri(h N, fuel int, r N) N {
	if fuel == 0 || isZ(r) {
		return new(big.Int)
	}
	i := gcdPow2(r, 11)
	rr := k.tri(h, fuel-1, sub(r, i))
	// tri1 h i rr
	Nn := k.nbr(h, i)
	M := and(k.nbr(h, Nn), Nn)
	if isZ(M) {
		return rr
	}
	kk := gcdPow2(M, 12)
	L := and(k.nbr(h, kk), Nn)
	if isZ(L) {
		return rr
	}
	return or(or(i, kk), gcdPow2(L, 12))
}

func (k *K) tst2(h N, F TF) bool {
	T := k.tri(h, 12, f12(h))
	if isZ(T) {
		return F(func(i N) bool { return k.nonbip(k.del(h, i)) },
			func(i, j N) bool { return !isZ(k.del(k.del(h, i), j)) })
	}
	return F(func(i N) bool {
		if isZ(and(i, T)) {
			return true
		}
		return k.nonbip(k.del(h, i))
	}, func(i, j N) bool {
		ij := or(i, j)
		if eq(and(ij, T), ij) {
			return !isZ(k.del(k.del(h, i), j))
		}
		return true
	})
}

func (k *K) tsn(d bool, l N, e int, v []W, F TF) bool {
	n := len(v)
	o := k.wst(d, l, v)
	switch {
	case n == e:
		if isZ(k.edg(d, l, o, v)) {
			return F(kF, kF2)
		}
		return false
	case n+1 == e:
		return k.tst1(k.edg(false, l, o, v), F)
	case n+2 == e:
		return k.tst2(k.edg(false, l, o, v), F)
	default:
		return F(kF, kF2)
	}
}

// ---------------------------------------------------------------- hz8

func (k *K) mkX(d bool, l, o N, v []W) []X {
	xs := make([]X, len(v))
	for i, w := range v {
		xs[i] = X{w, w.S, shr(w.S, k.NN), and(k.sp(d, l, w.S), o), pow2(uint(len(v) - 1 - i))}
	}
	return xs
}

// PF is `W → W → Nat⁷ → Bool` (ia ic da dc s x y).
type PF = func(a, c W, ia, ic, da, dc, s, x, y N) bool

func f0(h HF) PF {
	return func(a, c W, ia, ic, da, dc, s, x, y N) bool {
		if !isZ(or(da, dc)) {
			return false
		}
		return h(a, c, true, true, true, true, true, s, x, y)
	}
}

func f1(κ Kap, κ2 Kap2, h HF) PF {
	return func(a, c W, ia, ic, da, dc, s, x, y N) bool {
		a1 := func() bool {
			if κ2(ia, ic) {
				return false
			}
			return h(a, c, false, false, true, true, false, s, x, y)
		}
		if !isZ(da) {
			if !isZ(dc) {
				return a1()
			}
			if κ(ia) {
				return a1()
			}
			return h(a, c, false, true, false, true, κ2(ia, ic), s, x, y)
		}
		if !isZ(dc) {
			if κ(ic) {
				return a1()
			}
			return h(a, c, true, false, true, false, κ2(ia, ic), s, x, y)
		}
		return h(a, c, true, true, κ(ia), κ(ic), κ2(ia, ic), s, x, y)
	}
}

func f2(h HF) PF {
	return func(a, c W, ia, ic, da, dc, s, x, y N) bool {
		return h(a, c, isZ(da), isZ(dc), false, false, false, s, x, y)
	}
}

func pair(h PF, a, c X) bool {
	if h(a.W, c.W, a.I, c.I, xor(and(a.U, c.S), a.U), xor(and(c.U, a.S), c.U), and(a.S, c.S), or(a.W.A, c.W.A), and(a.W.B, c.W.B)) {
		return true
	}
	return h(a.W, c.W, a.I, c.I, and(a.U, c.Q), and(c.U, a.Q), or(a.S, c.S), and(a.W.A, c.W.A), or(a.W.B, c.W.B))
}

type P2 = func(a, c X) bool
type GO = func(h P2, xs []X) bool

func scan(p func(X) bool, xs []X) bool {
	for _, c := range xs {
		if p(c) {
			return true
		}
	}
	return false
}

func pairs(h P2, xs []X) bool {
	for i, a := range xs {
		for _, c := range xs[i+1:] {
			if h(a, c) {
				return true
			}
		}
	}
	return false
}

func pairsP(q N) GO {
	return func(h P2, xs []X) bool {
		for _, a := range xs {
			if !eq(a.S, q) {
				continue
			}
			for _, c := range xs {
				if !eq(c.S, q) && h(a, c) {
					return true
				}
			}
		}
		return false
	}
}

func pairsQ(q, q2 N) GO {
	return func(h P2, xs []X) bool {
		for _, a := range xs {
			if !eq(a.S, q) {
				continue
			}
			for _, c := range xs {
				if eq(c.S, q2) && h(a, c) {
					return true
				}
			}
		}
		return false
	}
}

func fr(xs []X) []X {
	var r []X
	for _, a := range xs {
		if isZ(a.W.R) {
			r = append(r, a)
		}
	}
	return r
}

func fs(xs []X) []X {
	var r []X
	for _, a := range xs {
		if !isZ(a.W.R) {
			r = append(r, a)
		}
	}
	return r
}

func pairsN(h P2, xs []X) bool {
	R := fr(xs)
	if pairs(h, R) {
		return true
	}
	S := fs(xs)
	for _, a := range R {
		for _, c := range S {
			if h(a, c) {
				return true
			}
		}
	}
	return false
}

func pairsS(h P2, xs []X) bool { return pairs(h, fs(xs)) }

func (k *K) nodeH(h HF, d bool, l N, e, n int, v []W, κ Kap, κ2 Kap2, gof GO) bool {
	if k.cnt != nil {
		*k.cnt++
		if k.lim > 0 && *k.cnt > k.lim {
			panic(errBudget{})
		}
	}
	xs := k.mkX(d, l, k.wst(d, l, v), v)
	var pf PF
	if n <= e {
		if n+2 <= e {
			pf = f2(h)
		} else {
			pf = f1(κ, κ2, h)
		}
	} else {
		pf = f0(h)
	}
	return gof(func(a, c X) bool { return pair(pf, a, c) }, xs)
}

func (k *K) node(f FZ, d bool, l, m, g, np N, e, n int, z N, v []W, κ Kap, κ2 Kap2, gof GO) bool {
	return k.nodeH(k.mid(f, m, g, np, e, tsub(n, 1), z, v), d, l, e, n, v, κ, κ2, gof)
}

func forb(fm, fh, s N) bool {
	if fm != nil && fm.Sign() > 0 && fm.IsUint64() && s != nil && s.Sign() >= 0 && fh != nil {
		u := modUint64(s, fm.Uint64())
		if u >= uint64(fh.BitLen()) {
			return false
		}
		return fh.Bit(int(u)) == 1
	}
	return bitBig(fh, mod(s, fm))
}

func lof(v []W) N {
	for _, w := range v {
		if isZ(w.R) {
			return w.S
		}
	}
	return new(big.Int)
}

func mid1(lo, fm, fh N, h HF) HF {
	return func(a, c W, oa, oc, ka, kc, kb bool, s, x, y N) bool {
		if le(s, lo) || forb(fm, fh, s) {
			return false
		}
		return h(a, c, oa, oc, ka, kc, kb, s, x, y)
	}
}

func (k *K) node1(f FZ, d bool, l, m, g, np, fm, fh, lo N, e, n int, z N, v []W, κ Kap, κ2 Kap2, gof GO) bool {
	return k.nodeH(mid1(lo, fm, fh, k.mid(f, m, g, np, e, tsub(n, 1), z, v)), d, l, e, n, v, κ, κ2, gof)
}

// FK is `F : Nat → Nat → Nat → List W → Bool` (k t z v).
type FK = func(kk, t int, z N, v []W) bool

func (k *K) mv(F FK, l, m, g, np N, kk, t int, z N, v []W, κ Kap, κ2 Kap2) bool {
	n := len(v)
	k1 := tsub(kk, 1)
	if k.node(func(z N, v []W) bool { return F(k1, t, z, v) }, pos(t), l, m, g, np, tsub(kk, t), n, z, v, κ, κ2, pairsN) {
		return true
	}
	if t == 0 {
		return false
	}
	s := t - 1
	cov0, tw0 := k.cov(false, l, v), k.twice(false, l, v)
	K0 := func(kp bool, a, o N) bool { return k.nck(pos(s), l, cov0, tw0, kp, a, o) }
	outer := func(q, z N, v []W) bool {
		return k.cv(pos(s), l, v, func() bool {
			return k.tsn(pos(s), l, tsub(kk, s), v, func(κ Kap, κ2 Kap2) bool {
				k2 := tsub(kk, 2)
				if k.node(func(z N, v []W) bool { return F(k2, s, z, v) }, pos(s), l, m, g, np, tsub(tsub(kk, 1), s), len(v), z, v, κ, κ2, pairsP(q)) {
					return true
				}
				if s == 0 {
					return false
				}
				s2 := s - 1
				cov1, tw1 := k.cov(false, l, v), k.twice(false, l, v)
				K1 := func(kp bool, a, o N) bool { return k.nck(pos(s2), l, cov1, tw1, kp, a, o) }
				inner := func(q2, z N, v []W) bool {
					return k.cv(pos(s2), l, v, func() bool {
						return k.tsn(pos(s2), l, tsub(tsub(kk, 1), s2), v, func(κ Kap, κ2 Kap2) bool {
							k3 := tsub(kk, 3)
							return k.node(func(z N, v []W) bool { return F(k3, s2, z, v) }, pos(s2), l, m, g, np, tsub(tsub(kk, 2), s2), len(v), z, v, κ, κ2, pairsQ(q, q2))
						})
					})
				}
				return k.nots(inner, K1, m, g, tsub(tsub(kk, 1), s2), len(v), z, add(q, one), xor(q, m), v, v)
			})
		})
	}
	return k.nots(outer, K0, m, g, tsub(kk, s), n, z, zero, zero, v, v)
}

func (k *K) look(l, m, g, np N, fuel int) FK {
	if fuel <= 0 {
		return func(int, int, N, []W) bool { return true }
	}
	ih := k.look(l, m, g, np, fuel-1)
	return func(kk, t int, z N, v []W) bool {
		if len(v) <= 1 {
			return true
		}
		return k.tsn(pos(t), l, tsub(kk+1, t), v, func(κ Kap, κ2 Kap2) bool {
			return k.mv(ih, l, m, g, np, kk, t, z, v, κ, κ2)
		})
	}
}

func (k *K) look1(l, m, g, np, fm, fh N, K, fuel int) FK {
	if fuel <= 0 {
		return func(int, int, N, []W) bool { return true }
	}
	ih := k.look1(l, m, g, np, fm, fh, K, fuel-1)
	return func(kk, t int, z N, v []W) bool {
		if len(v) <= 1 {
			return true
		}
		return k.tsn(pos(t), l, tsub(kk+1, t), v, func(κ Kap, κ2 Kap2) bool {
			k1 := tsub(kk, 1)
			if k.node1(func(z N, v []W) bool { return ih(k1, t, z, v) }, pos(t), l, m, g, np, fm, fh, lof(v), tsub(kk, t), len(v), z, v, κ, κ2, pairsS) {
				return true
			}
			return k.mv(k.look(l, m, g, np, kk), l, m, g, np, kk, t, z, v, κ, κ2)
		})
	}
}

// ---------------------------------------------------------------- hz9

func (k *K) raw(i int) N {
	if i >= 0 && i < len(k.RawP) {
		return k.RawP[i]
	}
	return zero
}

func (k *K) kz(Z int64) N {
	x := new(big.Int)
	for i := 0; i < 10; i++ {
		r := k.raw(i)
		if Z>>uint(i)&1 == 1 {
			x = or(x, and(or(r, shr(r, k.NN)), k.FULL))
		} else if Z>>uint(i+10)&1 == 1 {
			x = or(x, xor(k.FULL, and(r, or(shr(r, k.NN), k.FPM))))
		}
	}
	return x
}

func (k *K) Lz(Z int64) N { return and(k.AA, xor(k.kz(Z), k.FULL)) }
func (k *K) fz(Z int64) N { return and(k.FPM, xor(k.kz(Z), k.FULL)) }
func (k *K) Mz(Z int64) N {
	lz := k.Lz(Z)
	return or(or(lz, k.fz(Z)), shl(lz, k.NN))
}
func (k *K) Tz(Z int64) N { return and(k.TG, k.Mz(Z)) }

func (k *K) tw(e Gt) N {
	a, b := k.raw(e.I), k.raw(e.J)
	if e.D {
		return or(a, b)
	}
	return and(a, b)
}

func (k *K) rawL(E []Gt) []N {
	r := append([]N{}, k.RawP...)
	for _, e := range E {
		r = append(r, k.tw(e))
	}
	return r
}

func (k *K) POk(Z int64, Q []Pair) bool {
	m, t := k.Mz(Z), k.Tz(Z)
	if isZ(t) || eq(t, m) {
		return false
	}
	for _, e := range Q {
		me, te := k.Mz(e.Z), k.Tz(e.Z)
		if !eq(and(me, m), me) || isZ(te) || eq(te, me) {
			return false
		}
	}
	return true
}

func (k *K) npOf(P []N) N {
	L := make([]N, 16)
	for j := range L {
		if j < len(P) {
			L[j] = P[j]
		} else {
			L[j] = zero
		}
	}
	return laneL(2*k.NN+1, L)
}

func pL(L []N) N { return laneL(5, L) }

func bit01(b bool) N {
	if b {
		return one
	}
	return zero
}

func fl0(s N, P []N) N {
	L := make([]N, len(P))
	for j, n := range P {
		L[j] = bit01(isZ(and(s, n)))
	}
	return pL(L)
}

func fl1(s N, P []N) N {
	L := make([]N, len(P))
	for j, n := range P {
		L[j] = bit01(eq(and(s, n), n))
	}
	return pL(L)
}

func addN(o N, v []N) []N {
	for i, w := range v {
		if le(w, o) {
			if eq(o, w) {
				return v
			}
			r := append([]N{}, v[:i]...)
			r = append(r, o)
			return append(r, v[i:]...)
		}
	}
	return append(append([]N{}, v...), o)
}

func avl(m N, L []N) []N {
	var r []N
	for i := len(L) - 1; i >= 0; i-- {
		x := and(L[i], m)
		if isZ(x) || eq(x, m) {
			continue
		}
		r = addN(x, r)
	}
	return r
}

var three = nat(3)

func mkA(P []N, L []N) []W {
	v := make([]W, len(L))
	for i, s := range L {
		a, b := fl0(s, P), fl1(s, P)
		v[i] = W{s, a, b, or(a, b), three, zero}
	}
	return v
}

func (k *K) anySub(d bool, l N, v []W, c N, h H) bool {
	n := len(v)
	if n == 0 {
		return h(nil)
	}
	sps := make([]N, n)
	for i, w := range v {
		sps[i] = k.sp(d, l, w.S)
	}
	suf := make([]N, n+1)
	suf[n] = zero
	for i := n - 1; i >= 0; i-- {
		suf[i] = or(sps[i], suf[i+1])
	}
	chosen := make([]W, 0, n)
	var rec func(idx int, cur N) bool
	rec = func(idx int, cur N) bool {
		if idx == n {
			var out []W
			if len(chosen) > 0 {
				out = make([]W, len(chosen))
				copy(out, chosen)
			}
			return h(out)
		}
		chosen = append(chosen, v[idx])
		if rec(idx+1, or(cur, sps[idx])) {
			return true
		}
		chosen = chosen[:len(chosen)-1]
		if orEquals(cur, suf[idx+1], l) {
			return rec(idx+1, cur)
		}
		return false
	}
	return rec(0, c)
}

func sumc(v []W) N {
	if len(v) == 0 {
		return zero
	}
	r := new(big.Int)
	for _, w := range v {
		r.Add(r, w.C)
	}
	if r.Sign() == 0 {
		return zero
	}
	return r
}

func hb(H N, x N, MM uint) bool {
	if MM > 0 && x != nil && x.Sign() >= 0 && H != nil {
		u := modUint64(x, uint64(MM))
		if u >= uint64(H.BitLen()) {
			return false
		}
		return H.Bit(int(u)) == 1
	}
	return bitBig(H, mod(x, nat(int64(MM))))
}

func hasP(p N, v []W) bool {
	if isZ(p) {
		return true
	}
	for _, w := range v {
		if eq(w.S, p) {
			return true
		}
	}
	return false
}

func (k *K) pwr(E []Gt, Z int64) N {
	if len(E) == 0 {
		return new(big.Int)
	}
	return and(k.tw(E[0]), k.Mz(Z))
}

// TopT is `ℕ¹² → List W → Bool` (l m g np fm fh K H ph k t z v).
type TopT = func(l, m, g, np, fm, fh N, K int, H N, ph int, kk, t int, z N, v []W) bool

type preH = func(l, m, np, g, B, p N, v []W) bool

func (k *K) pre(E []Gt, Q []Pair, Z int64, K int, h preH) bool {
	P := make([]N, len(Q))
	G := make([]N, len(Q))
	BB := make([]N, len(Q))
	for i, e := range Q {
		P[i] = k.Mz(e.Z)
		G[i] = nat(16)
		BB[i] = nat(int64(16 + tsub(K, e.L)))
	}
	l, m := k.Lz(Z), k.Mz(Z)
	np := k.npOf(P)
	g, B := pL(G), pL(BB)
	p := k.pwr(E, Z)
	v := mkA(P, avl(m, k.rawL(E)))
	return h(l, m, np, g, B, p, v)
}

func (k *K) startG(f FZ, g, B N, K, t int, p N, v []W) bool {
	if !hasP(p, v) {
		return false
	}
	if len(v) > tsub(K+1, t) {
		return false
	}
	return child(f, g, false, func(h H) bool { return h(v) }, sub(B, sumc(v)))
}

func (k *K) ChkG(top TopT, E []Gt, Q []Pair, fb [2]N, Z int64, K, t int, H N, ph int) bool {
	fm, fh := fb[0], fb[1]
	return k.pre(E, Q, Z, K, func(l, m, np, g, B, p N, v []W) bool {
		return k.anySub(pos(t), l, v, zero, func(r []W) bool {
			return k.startG(func(z N, r []W) bool { return top(l, m, g, np, fm, fh, K, H, ph, K, t, z, r) }, g, B, K, t, p, r)
		})
	})
}

func (k *K) ChkT(top TopT, E []Gt, Q []Pair, fb [2]N, Z int64, K int, ts []int, H N, ph int) bool {
	fm, fh := fb[0], fb[1]
	return k.pre(E, Q, Z, K, func(l, m, np, g, B, p N, v []W) bool {
		for _, t := range ts {
			if k.anySub(pos(t), l, v, zero, func(r []W) bool {
				return k.startG(func(z N, r []W) bool { return top(l, m, g, np, fm, fh, K, H, ph, K, t, z, r) }, g, B, K, t, p, r)
			}) {
				return true
			}
		}
		return false
	})
}

// ---------------------------------------------------------------- hz16

func (k *K) pairsC(H N) GO {
	return func(h P2, xs []X) bool {
		for i, a := range xs {
			for _, x := range xs[i+1:] {
				if hb(H, add(a.S, x.S), k.MM) && h(a, x) {
					return true
				}
			}
		}
		return false
	}
}

// TopC is the `topC` driver.
func (k *K) TopC(l, m, g, np, fm, fh N, K int, H N, ph int, kk, t int, z N, v []W) bool {
	if len(v) <= 1 {
		return true
	}
	return k.tsn(pos(t), l, tsub(kk+1, t), v, func(κ Kap, κ2 Kap2) bool {
		k1 := tsub(kk, 1)
		lk := k.look1(l, m, g, np, fm, fh, K, K)
		pc := k.pairsC(H)
		if k.node1(func(z N, v []W) bool { return lk(k1, t, z, v) }, pos(t), l, m, g, np, fm, fh, zero, tsub(kk, t), len(v), z, v, κ, κ2,
			func(h P2, xs []X) bool { return pc(h, fs(xs)) }) {
			return true
		}
		if ph == 1 {
			return k.mv(k.look(l, m, g, np, kk), l, m, g, np, kk, t, z, v, κ, κ2)
		}
		return false
	})
}

// ---------------------------------------------------------------- hz17

var fb10 = [2]N{one, zero}

func (k *K) OkR(E []Gt, Q []Pair, x Pair) bool {
	if !k.POk(x.Z, Q) || x.L < 0 || x.L > 16 {
		return false
	}
	for _, y := range Q {
		if x.L <= y.L {
			return true
		}
	}
	ts := make([]int, x.L)
	for i := range ts {
		ts[i] = i
	}
	return !k.ChkT(k.TopC, E, Q, fb10, x.Z, tsub(x.L, 1), ts, k.FF, 1)
}

func Pick(T []Pair, cs []int64) []Pair {
	var r []Pair
	for _, c := range cs {
		for _, x := range T {
			if x.Z == c {
				r = append(r, x)
				break
			}
		}
	}
	return r
}

func (k *K) OkU(T []Pair, r Row) bool { return k.OkR(nil, Pick(T, r.Hints), r.E) }

func SubT(T, Q []Pair) bool {
	for _, y := range Q {
		ok := false
		for _, x := range T {
			if x == y {
				ok = true
				break
			}
		}
		if !ok {
			return false
		}
	}
	return true
}

// ---------------------------------------------------------------- segments

type Seg struct{ A, B uint }

func (k *K) SegOk(s Seg) bool {
	if !(s.A < s.B && s.B < k.NN) {
		return false
	}
	lhs := add(mod(k.AA, pow2(s.B)), pow2(s.A+1))
	rhs := add(pow2(s.B), mod(k.AA, pow2(s.A)))
	return eq(lhs, rhs) && !bit(k.AA, s.A) && !bit(k.AA, s.B)
}

func (k *K) SegOkR(s Seg) bool {
	if !(s.A < s.B && s.B < k.NN) {
		return false
	}
	for i := uint(0); i < 12; i++ {
		o := k.NN * i
		lhs := add(mod(k.AAR, pow2(o+s.B)), pow2(o+s.A+1))
		rhs := add(pow2(o+s.B), mod(k.AAR, pow2(o+s.A)))
		if !eq(lhs, rhs) || bit(k.AAR, o+s.B) {
			return false
		}
	}
	return true
}

func BitsOf(L []Seg) N {
	r := new(big.Int)
	for _, s := range L {
		r = or(r, pow2(s.B))
	}
	return r
}

func SegGood(w N, o uint, s Seg) bool {
	if s.B <= s.A {
		return false
	}
	x := mod(shr(w, o+s.A+1), pow2(s.B-s.A-1))
	return isZ(x) || eq(x, sub(pow2(s.B-s.A-1), one))
}

func (k *K) LaneOk(p uint) bool {
	o := k.NN * p
	lhs := add(mod(k.MRR, pow2(o+k.NN)), pow2(o+63+1))
	rhs := add(pow2(o+k.NN), mod(k.MRR, pow2(o+63)))
	return eq(lhs, rhs) && !bit(k.MRR, o+k.NN) && !bit(k.HXR, o+k.NN) && !bit(k.HXR, o+63) &&
		!bit(k.HYR, o+k.NN) && !bit(k.HYR, o+63)
}
