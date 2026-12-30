package main

import (
	"encoding/json"
	"fmt"
	"math/big"
	"strconv"
)

type line struct {
	A map[string]string `json:"a"`
	B string            `json:"b"`
}
type node struct {
	Kind string  `json:"kind"`
	Ax   *line   `json:"ax,omitempty"`
	J    *int    `json:"j,omitempty"`
	J1   *int    `json:"j1,omitempty"`
	J2   *int    `json:"j2,omitempty"`
	M1   *string `json:"m1,omitempty"`
	M2   *string `json:"m2,omitempty"`
	Div  *string `json:"div,omitempty"`
}
type spec struct {
	Axioms []line `json:"axioms"`
	Nodes  []node `json:"nodes"`
}

// Slot 0 stores the RHS. Variable IDs start at 1.
type row map[int]*big.Int

func integer(s string) *big.Int {
	if len(s) > 79 {
		return nil
	}
	x, ok := new(big.Int).SetString(s, 10)
	if !ok || x.String() != s || x.BitLen() > 256 {
		return nil
	}
	return x
}

func key(l line) (string, row, error) {
	r := row{0: integer(l.B)}
	if r[0] == nil || len(l.A) > 128 {
		return "", nil, fmt.Errorf("invalid RHS or width")
	}
	for k, v := range l.A {
		i, e := strconv.Atoi(k)
		x := integer(v)
		if e != nil || i < 1 || i > 128 || strconv.Itoa(i) != k || x == nil {
			return "", nil, fmt.Errorf("invalid variable or coefficient")
		}
		if x.Sign() != 0 {
			r[i] = x
		}
	}
	b, _ := json.Marshal(r)
	return string(b), r, nil
}

func verify(s spec) (map[string]any, error) {
	if len(s.Nodes) == 0 || len(s.Nodes) > 4096 || len(s.Axioms) > 4096 {
		return nil, fmt.Errorf("invalid proof size")
	}
	axioms := map[string]row{}
	for _, l := range s.Axioms {
		k, r, e := key(l)
		if e != nil {
			return nil, e
		}
		axioms[k] = r
	}
	rows := make([]row, len(s.Nodes))
	used := make([]bool, len(rows))
	internal, width, entries := 0, 0, 0
	for i, n := range s.Nodes {
		premise := func(j *int) row {
			if j == nil || *j < 0 || *j >= i || used[*j] {
				return nil
			}
			used[*j] = s.Nodes[*j].Kind != "ax"
			return rows[*j]
		}
		bad := fmt.Errorf("line %d: invalid %q fields, premise or arithmetic", i, n.Kind)
		ax, comb, div := n.Ax != nil, n.J1 != nil || n.J2 != nil || n.M1 != nil || n.M2 != nil, n.J != nil || n.Div != nil
		r := row{}
		switch n.Kind {
		case "ax":
			if !ax || comb || div {
				return nil, bad
			}
			k, _, e := key(*n.Ax)
			if e != nil || axioms[k] == nil {
				return nil, bad
			}
			r = axioms[k]
		case "comb":
			if ax || div {
				return nil, bad
			}
			for _, p := range []struct {
				j *int
				m *string
			}{{n.J1, n.M1}, {n.J2, n.M2}} {
				a := premise(p.j)
				if a == nil || p.m == nil {
					return nil, bad
				}
				m := integer(*p.m)
				if m == nil || m.Sign() < 0 {
					return nil, bad
				}
				for v, c := range a {
					x := new(big.Int).Mul(c, m)
					if r[v] != nil {
						x.Add(x, r[v])
					}
					if v != 0 && x.Sign() == 0 {
						delete(r, v)
					} else {
						r[v] = x
					}
				}
			}
			internal++
		case "div":
			a := premise(n.J)
			if ax || comb || a == nil || n.Div == nil {
				return nil, bad
			}
			d := integer(*n.Div)
			if d == nil || d.Sign() <= 0 {
				return nil, bad
			}
			for v, c := range a {
				if v != 0 && new(big.Int).Rem(c, d).Sign() != 0 {
					return nil, bad
				}
				r[v] = new(big.Int).Div(c, d)
			}
			internal++
		default:
			return nil, bad
		}
		entries += len(r)
		if entries > 65536 {
			return nil, fmt.Errorf("proof too wide")
		}
		for _, x := range r {
			if x.BitLen() > 4096 {
				return nil, bad
			}
		}
		rows[i] = r
		width = max(width, len(r)-1)
	}
	last := rows[len(rows)-1]
	if len(last) != 1 || last[0].Sign() >= 0 {
		return nil, fmt.Errorf("expected final contradiction")
	}
	return map[string]any{"lines": len(rows), "internal_nodes": internal, "max_width": width}, nil
}
