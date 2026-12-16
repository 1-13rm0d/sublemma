package certkern

import (
	"fmt"
	"math/big"
	"strconv"
	"strings"
)

// splitArgs splits on top-level spaces (respecting () and []).
func splitArgs(s string) []string {
	var out []string
	depth, start := 0, -1
	for i := 0; i < len(s); i++ {
		c := s[i]
		switch c {
		case '(', '[':
			depth++
		case ')', ']':
			depth--
		}
		if c == ' ' && depth == 0 {
			if start >= 0 {
				out = append(out, s[start:i])
				start = -1
			}
			continue
		}
		if start < 0 {
			start = i
		}
	}
	if start >= 0 {
		out = append(out, s[start:])
	}
	return out
}

func (c *Cert) num(s string) (N, error) {
	if s == "FF" {
		return c.K.FF, nil
	}
	if d, ok := c.Defs[s]; ok {
		s = d
	}
	v, err := ParseVal(s)
	if err != nil {
		return nil, err
	}
	if v.Kind != 'n' {
		return nil, fmt.Errorf("not a number: %q", s)
	}
	return v.Num, nil
}

func (c *Cert) pairLit(s string) ([2]N, error) {
	if d, ok := c.Defs[s]; ok {
		s = d
	}
	v, err := ParseVal(s)
	if err != nil {
		return [2]N{}, err
	}
	if v.Kind != 't' || len(v.Tuple) != 2 {
		return [2]N{}, fmt.Errorf("pairLit: expected 2-tuple, got kind %q len %d", v.Kind, len(v.Tuple))
	}
	a, err := v.Tuple[0].asNum()
	if err != nil {
		return [2]N{}, fmt.Errorf("pairLit[0]: %w", err)
	}
	b, err := v.Tuple[1].asNum()
	if err != nil {
		return [2]N{}, fmt.Errorf("pairLit[1]: %w", err)
	}
	return [2]N{a, b}, nil
}

func (c *Cert) gts(s string) ([]Gt, error) {
	if s == "gtypes" {
		s = c.Defs["gtypes"]
		if s == "" {
			s = "[]"
		}
	}
	v, err := ParseVal(s)
	if err != nil {
		return nil, err
	}
	if v.Kind != 'l' {
		return nil, fmt.Errorf("gts: expected list, got kind %q", v.Kind)
	}
	var r []Gt
	for i, e := range v.List {
		if e.Kind != 't' || len(e.Tuple) != 3 {
			return nil, fmt.Errorf("gts[%d]: expected 3-tuple, got kind %q len %d", i, e.Kind, len(e.Tuple))
		}
		d, err := e.Tuple[0].asNum()
		if err != nil {
			return nil, fmt.Errorf("gts[%d][0]: %w", i, err)
		}
		a, err := e.Tuple[1].asNonNegInt()
		if err != nil {
			return nil, fmt.Errorf("gts[%d][1]: %w", i, err)
		}
		b, err := e.Tuple[2].asNonNegInt()
		if err != nil {
			return nil, fmt.Errorf("gts[%d][2]: %w", i, err)
		}
		r = append(r, Gt{d.Sign() != 0, a, b})
	}
	return r, nil
}

func ints(s string) ([]int, error) {
	v, err := ParseVal(s)
	if err != nil {
		return nil, err
	}
	if v.Kind != 'l' {
		return nil, fmt.Errorf("ints: expected list, got kind %q", v.Kind)
	}
	r := make([]int, len(v.List))
	for i, e := range v.List {
		n, err := e.asNonNegInt()
		if err != nil {
			return nil, fmt.Errorf("ints[%d]: %w", i, err)
		}
		r[i] = n
	}
	return r, nil
}

// MsE is one `(t, [(H, ph)...])` entry of an MsT.
type MsE struct {
	T int
	M [][2]N
}

func msT(s string) ([]MsE, error) {
	v, err := ParseVal(s)
	if err != nil {
		return nil, err
	}
	if v.Kind != 'l' {
		return nil, fmt.Errorf("msT: expected list, got kind %q", v.Kind)
	}
	var r []MsE
	for i, e := range v.List {
		if e.Kind != 't' || len(e.Tuple) != 2 {
			return nil, fmt.Errorf("msT[%d]: expected 2-tuple, got kind %q len %d", i, e.Kind, len(e.Tuple))
		}
		tVal, err := e.Tuple[0].asNonNegInt()
		if err != nil {
			return nil, fmt.Errorf("msT[%d].t: %w", i, err)
		}
		if e.Tuple[1].Kind != 'l' {
			return nil, fmt.Errorf("msT[%d].m: expected list, got kind %q", i, e.Tuple[1].Kind)
		}
		x := MsE{T: tVal}
		for j, p := range e.Tuple[1].List {
			if p.Kind != 't' || len(p.Tuple) != 2 {
				return nil, fmt.Errorf("msT[%d].m[%d]: expected 2-tuple, got kind %q len %d", i, j, p.Kind, len(p.Tuple))
			}
			a, err := p.Tuple[0].asNum()
			if err != nil {
				return nil, fmt.Errorf("msT[%d].m[%d][0]: %w", i, j, err)
			}
			b, err := p.Tuple[1].asNum()
			if err != nil {
				return nil, fmt.Errorf("msT[%d].m[%d][1]: %w", i, j, err)
			}
			x.M = append(x.M, [2]N{a, b})
		}
		r = append(r, x)
	}
	return r, nil
}

func ttL(s string) ([][]int, error) {
	v, err := ParseVal(s)
	if err != nil {
		return nil, err
	}
	if v.Kind != 'l' {
		return nil, fmt.Errorf("ttL: expected list, got kind %q", v.Kind)
	}
	var r [][]int
	for i, e := range v.List {
		if e.Kind != 'l' {
			return nil, fmt.Errorf("ttL[%d]: expected list, got kind %q", i, e.Kind)
		}
		var x []int
		for j, n := range e.List {
			nv, err := n.asNonNegInt()
			if err != nil {
				return nil, fmt.Errorf("ttL[%d][%d]: %w", i, j, err)
			}
			x = append(x, nv)
		}
		r = append(r, x)
	}
	return r, nil
}

func (k *K) mFull(M [][2]N) bool {
	for r := uint(0); r < k.MM; r++ {
		ok := false
		for _, p := range M {
			if bit(p[0], r) {
				ok = true
				break
			}
		}
		if !ok {
			return false
		}
	}
	for _, p := range M {
		if p[1].Cmp(one) == 0 {
			return true
		}
	}
	return false
}

func (k *K) cvT(Nn int, Ms []MsE, tt [][]int) bool {
	for _, x := range Ms {
		if !k.mFull(x.M) {
			return false
		}
	}
	for t := 0; t < Nn; t++ {
		ok := false
		for _, ts := range tt {
			for _, u := range ts {
				if u == t {
					ok = true
				}
			}
		}
		for _, x := range Ms {
			if x.T == t {
				ok = true
			}
		}
		if !ok {
			return false
		}
	}
	return true
}

func (k *K) fbOk(E, F []Gt, fb [2]N) bool {
	m := k.Mz(0)
	var Wl, G []N
	for _, w := range k.rawL(E) {
		Wl = append(Wl, and(w, m))
	}
	for _, e := range F {
		G = append(G, and(k.tw(e), m))
	}
	inG := func(x N) bool {
		for _, g := range G {
			if eq(g, x) {
				return true
			}
		}
		return false
	}
	fbit := func(s N) bool { return forb(fb[0], fb[1], s) }
	for _, x := range Wl {
		for _, y := range Wl {
			if eq(x, y) {
				continue
			}
			a, o := and(x, y), or(x, y)
			if !((!fbit(a) || inG(a)) && (!fbit(o) || inG(o))) {
				return false
			}
		}
	}
	return true
}

// EvalZk evaluates the boolean expression of one zk theorem.
func (c *Cert) EvalZk(expr string) (bool, error) {
	k := c.K
	expr = strings.TrimSpace(expr)
	if strings.HasPrefix(expr, "(") && strings.HasSuffix(expr, ")") && len(splitArgs(expr)) == 1 {
		expr = expr[1 : len(expr)-1]
	}
	if strings.Contains(expr, " && ") && !strings.HasPrefix(expr, "chk") {
		// conjunction of top-level terms (pOk ... && Nat.ble a b && cvT ...)
		parts := strings.Split(expr, " && ")
		for _, p := range parts {
			v, err := c.EvalZk(p)
			if err != nil {
				return false, err
			}
			if !v {
				return false, nil
			}
		}
		return true, nil
	}
	a := splitArgs(expr)
	if len(a) == 0 {
		return false, fmt.Errorf("empty zk expression")
	}
	switch {
	case len(a) == 2 && strings.HasSuffix(a[0], ".all") && strings.HasPrefix(a[1], "(okU topC ") && strings.HasSuffix(a[1], ")"):
		rows, ok := c.Rows[strings.TrimSuffix(a[0], ".all")]
		if !ok {
			return false, fmt.Errorf("unknown rows %s", a[0])
		}
		T, err := c.Table(strings.TrimSuffix(strings.TrimPrefix(a[1], "(okU topC "), ")"))
		if err != nil {
			return false, err
		}
		for _, r := range rows {
			if !k.OkU(T, r) {
				return false, nil
			}
		}
		return true, nil
	case a[0] == "subT" && len(a) == 3:
		T, err := c.Table(a[1])
		if err != nil {
			return false, err
		}
		Q, err := c.Table(a[2])
		if err != nil {
			return false, err
		}
		return SubT(T, Q), nil
	case a[0] == "Nat.ble" && len(a) == 3:
		x, err := c.num(a[1])
		if err != nil {
			return false, err
		}
		y, err := c.num(a[2])
		if err != nil {
			return false, err
		}
		return le(x, y), nil
	case a[0] == "pOk" && len(a) == 3:
		z, err := c.num(a[1])
		if err != nil {
			return false, err
		}
		zi, err := natI64(z, "pOk z")
		if err != nil {
			return false, err
		}
		Q, err := c.Table(a[2])
		if err != nil {
			return false, err
		}
		return k.POk(zi, Q), nil
	case a[0] == "cvT" && len(a) == 4:
		nVal, err := parseNonNegInt(a[1], "cvT N")
		if err != nil {
			return false, err
		}
		Ms, err := msT(a[2])
		if err != nil {
			return false, err
		}
		tt, err := ttL(a[3])
		if err != nil {
			return false, err
		}
		return k.cvT(nVal, Ms, tt), nil
	case a[0] == "laC" && len(a) == 7:
		gs, err := c.gts(a[1])
		if err != nil {
			return false, err
		}
		Q, err := c.Table(a[2])
		if err != nil {
			return false, err
		}
		K, err := parseNonNegInt(a[3], "laC K")
		if err != nil {
			return false, err
		}
		fb, err := c.pairLit(a[4])
		if err != nil {
			return false, err
		}
		Ms, err := msT(a[5])
		if err != nil {
			return false, err
		}
		tt, err := ttL(a[6])
		if err != nil {
			return false, err
		}
		ok := K <= 20
		for _, x := range Q {
			ok = ok && x.L >= K-15
		}
		return ok && k.POk(0, Q) && k.fbOk(nil, gs, fb) && k.cvT(K+1, Ms, tt), nil
	case len(a) == 10 && (a[0] == "chkT" || a[0] == "chkG") && a[1] == "topC":
		E, err := c.gts(a[2])
		if err != nil {
			return false, err
		}
		Q, err := c.Table(a[3])
		if err != nil {
			return false, err
		}
		fb, err := c.pairLit(a[4])
		if err != nil {
			return false, err
		}
		Z, err := c.num(a[5])
		if err != nil {
			return false, err
		}
		zi, err := natI64(Z, a[0]+" Z")
		if err != nil {
			return false, err
		}
		K, err := parseNonNegInt(a[6], a[0]+" K")
		if err != nil {
			return false, err
		}
		if K > 64 {
			return false, fmt.Errorf("%s K: %d exceeds max supported budget 64", a[0], K)
		}
		H, err := c.num(a[len(a)-2])
		if err != nil {
			return false, err
		}
		ph, err := parseNonNegInt(a[len(a)-1], a[0]+" ph")
		if err != nil {
			return false, err
		}
		if a[0] == "chkT" {
			ts, err := ints(a[7])
			if err != nil {
				return false, err
			}
			return k.ChkT(k.TopC, E, Q, fb, zi, K, ts, H, ph), nil
		}
		tVal, err := parseNonNegInt(a[7], "chkG t")
		if err != nil {
			return false, err
		}
		return k.ChkG(k.TopC, E, Q, fb, zi, K, tVal, H, ph), nil
	}
	return false, fmt.Errorf("unsupported zk form: %.120s", expr)
}

func natI64(n N, label string) (int64, error) {
	if n == nil || n.Sign() < 0 || !n.IsInt64() {
		return 0, fmt.Errorf("%s: out of non-negative int64 range", label)
	}
	return n.Int64(), nil
}

func parseNonNegInt(s, label string) (int, error) {
	v, err := strconv.Atoi(strings.TrimSpace(s))
	if err != nil || v < 0 {
		return 0, fmt.Errorf("%s: invalid non-negative int %q", label, s)
	}
	return v, nil
}

// Structural checks (segOk, segOkR, HX/HY = bitsOf, raw_good, lanes_ok, AA&TG).
func (c *Cert) Structural() map[string]bool {
	k := c.K
	all := func(L []Seg, f func(Seg) bool) bool {
		for _, s := range L {
			if !f(s) {
				return false
			}
		}
		return true
	}
	r := map[string]bool{}
	r["segX_ok"] = all(c.SegsX, k.SegOk)
	r["segY_ok"] = all(c.SegsY, k.SegOk)
	r["HX_eq"] = eq(k.HX, BitsOf(c.SegsX))
	r["HY_eq"] = eq(k.HY, BitsOf(c.SegsY))
	r["segXR_ok"] = all(c.SegsX, k.SegOkR)
	r["segYR_ok"] = all(c.SegsY, k.SegOkR)
	lanes := true
	for p := uint(0); p < 84; p++ {
		lanes = lanes && k.LaneOk(p)
	}
	r["lanes_ok"] = lanes
	r["AA_TG"] = eq(and(k.AA, k.TG), k.AA)
	r["AA_lt"] = k.AA.Cmp(pow2(k.NN)) < 0
	r["TG_lt"] = k.TG.Cmp(pow2(k.NN)) < 0
	rg := true
	for _, w := range k.RawP {
		rg = rg && all(c.SegsX, func(s Seg) bool { return SegGood(w, 0, s) }) &&
			all(c.SegsY, func(s Seg) bool { return SegGood(w, k.NN, s) })
	}
	r["raw_good"] = rg
	r["geo13"] = geo(13, 7).Cmp(mustBig("302268352895954163081217")) == 0
	r["geo12"] = geo(12, 7).Cmp(mustBig("4723519685917965029377")) == 0
	return r
}

func mustBig(s string) N {
	n, _ := new(big.Int).SetString(s, 10)
	return n
}
