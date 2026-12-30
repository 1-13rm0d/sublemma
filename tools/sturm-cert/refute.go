package main

import (
	"encoding/json"
	"errors"
	"fmt"
)

func refute(in object) (object, error) {
	for k := range in {
		if k != "version" && k != "poly" && k != "interval" {
			return nil, fmt.Errorf("unexpected field %q", k)
		}
	}
	if in["version"] != json.Number("1") {
		return nil, errors.New("invalid version")
	}
	original, err := parse(in["poly"])
	if err != nil || len(original) == 0 {
		return nil, errors.New("expected nonempty rational polynomial")
	}
	var ab poly
	if raw, ok := in["interval"]; ok {
		ab, err = parse(raw)
		if err != nil || len(ab) != 2 || ab[0].Cmp(ab[1]) > 0 {
			return nil, errors.New("expected closed interval [lo,hi]")
		}
	}
	q := negativePoint(trim(original), ab)
	if q == nil {
		return object{"status": "NO_WITNESS"}, nil
	}
	value := new(rat)
	for i := len(original) - 1; i >= 0; i-- {
		value.Mul(value, q).Add(value, original[i])
	}
	if value.Sign() >= 0 || ab != nil && (q.Cmp(ab[0]) < 0 || q.Cmp(ab[1]) > 0) {
		return nil, errors.New("invalid negativity witness")
	}
	return object{"status": "REFUTED", "witness": q.RatString(), "value": value.RatString()}, nil
}

func midpoint(a, b *rat) *rat {
	m := new(rat).Add(a, b)
	return m.Quo(m, integer(2))
}

func negativePoint(p, ab poly) *rat {
	if len(p) == 0 {
		return nil
	}
	// Cap evaluation size before forming powers of large endpoints.
	if len(p) > 257 {
		return nil
	}
	bits := 0
	for _, c := range p {
		bits += c.Num().BitLen() + c.Denom().BitLen()
	}
	for _, c := range ab {
		bits += c.Num().BitLen() + c.Denom().BitLen()
	}
	if bits > 65536/len(p) {
		return nil
	}
	if ab == nil {
		// Strict Cauchy bounds also sample both unbounded sign regions.
		b := bound(p)
		ab = poly{new(rat).Neg(b), b}
	}
	a, b := ab[0], ab[1]
	for _, x := range (poly{a, b, midpoint(a, b)}) {
		if p.sign(x) < 0 {
			return x
		}
	}
	if len(p) < 3 || a.Cmp(b) == 0 {
		return nil
	}
	for i := -8; i <= 8; i++ {
		x := integer(i)
		if x.Cmp(a) >= 0 && x.Cmp(b) <= 0 && p.sign(x) < 0 {
			return x
		}
	}
	// Bound PRS construction as well as the subdivision tree.
	if len(p) > 25 || bits*len(p) > 8192 {
		return nil
	}
	s := sturm(p)
	budget := 256
	// V(l)-V(r) counts roots in (l,r]. A negative component between
	// nonnegative samples needs two distinct bounding roots, including
	// l if it is itself a root. Each separating split samples the gap.
	var visit func(*rat, *rat, int, int) *rat
	visit = func(l, r *rat, vl, vr int) *rat {
		if budget == 0 || vl == vr || vl-vr == 1 && p.sign(l) != 0 {
			return nil
		}
		budget--
		m := midpoint(l, r)
		if p.sign(m) < 0 {
			return m
		}
		vm := s.variations(m)
		if x := visit(l, m, vl, vm); x != nil {
			return x
		}
		return visit(m, r, vm, vr)
	}
	return visit(a, b, s.variations(a), s.variations(b))
}
