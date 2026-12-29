package main

import (
	"encoding/json"
	"errors"
	"fmt"

	"github.com/1-13rm0d/sublemma/tools/internal/strictjson"
)

type pair [2]int

// encoding/json silently pads or truncates fixed-length arrays.
func (p *pair) UnmarshalJSON(data []byte) error {
	var a []int
	if err := json.Unmarshal(data, &a); err != nil || len(a) != 2 {
		return errors.New("expected two indices")
	}
	*p = pair(a)
	return nil
}

type acTerm struct {
	Op       int
	Children []int
}

func (a acTerm) MarshalJSON() ([]byte, error) {
	return json.Marshal([2]any{a.Op, a.Children})
}

type node struct {
	Name string  `json:"const,omitempty"`
	Comm []int   `json:"comm,omitempty"`
	AC   *acTerm `json:"ac,omitempty"`
	App  *pair   `json:"app,omitempty"`
}

func (n *node) UnmarshalJSON(data []byte) error {
	var fields map[string]json.RawMessage
	if err := json.Unmarshal(data, &fields); err != nil || len(fields) != 1 {
		return errors.New("expected one node constructor")
	}
	if v, ok := fields["const"]; ok {
		return json.Unmarshal(v, &n.Name)
	}
	if v, ok := fields["app"]; ok {
		return json.Unmarshal(v, &n.App)
	}
	if v, ok := fields["comm"]; ok {
		if err := json.Unmarshal(v, &n.Comm); err != nil || len(n.Comm) != 3 {
			return errors.New("expected comm [op,x,y]")
		}
		return nil
	}
	if v, ok := fields["ac"]; ok {
		var parts []json.RawMessage
		if err := json.Unmarshal(v, &parts); err != nil || len(parts) != 2 {
			return errors.New("expected ac [op,children]")
		}
		n.AC = &acTerm{}
		if err := json.Unmarshal(parts[0], &n.AC.Op); err != nil {
			return err
		}
		return json.Unmarshal(parts[1], &n.AC.Children)
	}
	return errors.New("unknown node")
}

// The rule tag separates the three operator namespaces.
type head struct {
	rule string
	op   int
}

func (n node) term() (head, []int) {
	switch {
	case n.App != nil:
		return head{"Cong", 0}, n.App[:]
	case n.Comm != nil:
		return head{"Comm", n.Comm[0]}, n.Comm[1:]
	case n.AC != nil:
		return head{"ACPerm", n.AC.Op}, n.AC.Children
	default:
		return head{}, nil
	}
}

type step map[string][]int
type problem struct {
	Nodes       []node `json:"nodes"`
	Assumptions []pair `json:"assumptions"`
	Goal        pair   `json:"goal"`
}
type certificate struct {
	problem
	Steps []step `json:"proof_steps"`
	Root  int    `json:"root"`
}

// Declaration bounds are checked on input. Closure and replay only
// need the tagged operators occurring in the terms.
type document struct {
	certificate
	CommOps *int `json:"comm_ops,omitempty"`
	ACOps   *int `json:"ac_ops,omitempty"`
}

func decode(data []byte, verify bool) (document, error) {
	var c document
	var obj map[string]json.RawMessage
	opts := strictjson.Options{DisallowUnknownFields: true, RejectNulls: true}
	if err := strictjson.DecodeBytes(data, &obj, opts); err != nil {
		return c, err
	}
	fields := map[string]any{"nodes": &c.Nodes, "assumptions": &c.Assumptions, "goal": &c.Goal}
	if obj["comm_ops"] != nil || obj["ac_ops"] != nil {
		fields["comm_ops"] = &c.CommOps
		fields["ac_ops"] = &c.ACOps
	}
	if verify {
		fields["proof_steps"] = &c.Steps
		fields["root"] = &c.Root
	}
	if len(fields) != len(obj) {
		return c, errors.New("unexpected or missing fields")
	}
	for k, dst := range fields {
		if err := json.Unmarshal(obj[k], dst); err != nil {
			return c, fmt.Errorf("%s: %w", k, err)
		}
	}
	if c.CommOps != nil && (*c.CommOps < 0 || *c.ACOps < 0) {
		return c, errors.New("negative operator count")
	}
	for i, n := range c.Nodes {
		if n.Comm != nil && (c.CommOps == nil || !in(n.Comm[0], *c.CommOps)) ||
			n.AC != nil && (c.ACOps == nil || !in(n.AC.Op, *c.ACOps)) {
			return c, fmt.Errorf("undeclared operator at node %d", i)
		}
	}
	return c, nil
}

func in(i, n int) bool           { return i >= 0 && i < n }
func (p pair) within(n int) bool { return in(p[0], n) && in(p[1], n) }
func (p problem) validate() error {
	names := map[string]bool{}
	for i, t := range p.Nodes {
		h, children := t.term()
		if h.rule != "" {
			if len(children) < 2 || t.Name != "" {
				return fmt.Errorf("invalid application %d", i)
			}
			for _, x := range children {
				if !in(x, i) {
					return fmt.Errorf("invalid child at node %d", i)
				}
				if a := p.Nodes[x].AC; t.AC != nil && a != nil && a.Op == h.op {
					return fmt.Errorf("non-flat AC node %d", i)
				}
			}
		} else {
			if t.Name == "" || names[t.Name] {
				return fmt.Errorf("empty or duplicate constant at %d", i)
			}
			names[t.Name] = true
		}
	}
	for i, a := range p.Assumptions {
		if !a.within(len(p.Nodes)) {
			return fmt.Errorf("invalid assumption %d", i)
		}
	}
	if !p.Goal.within(len(p.Nodes)) {
		return errors.New("invalid goal")
	}
	return nil
}

func (p problem) infer(s step, prev []pair) (pair, bool) {
	if len(s) != 1 {
		return pair{}, false
	}
	for rule, a := range s {
		switch rule {
		case "Refl":
			if len(a) == 1 && in(a[0], len(p.Nodes)) {
				return pair{a[0], a[0]}, true
			}
		case "Assump":
			if len(a) == 1 && in(a[0], len(p.Assumptions)) {
				return p.Assumptions[a[0]], true
			}
		case "Symm":
			if len(a) == 1 && in(a[0], len(prev)) {
				q := prev[a[0]]
				return pair{q[1], q[0]}, true
			}
		case "Trans":
			if len(a) == 2 && pair(a).within(len(prev)) {
				l, r := prev[a[0]], prev[a[1]]
				return pair{l[0], r[1]}, l[1] == r[0]
			}
		case "Comm", "ACPerm":
			if len(a) < 2 || !pair(a).within(len(p.Nodes)) {
				return pair{}, false
			}
			h, x := p.Nodes[a[0]].term()
			g, y := p.Nodes[a[1]].term()
			k := len(x)
			if h.rule != rule || h != g || k < 2 || k != len(y) || len(a) != 2+2*k {
				return pair{}, false
			}
			seen := make([]bool, k)
			for i, j := range a[2 : 2+k] {
				proof := a[2+k+i]
				if !in(j, k) || seen[j] || !in(proof, len(prev)) || prev[proof] != (pair{x[i], y[j]}) {
					return pair{}, false
				}
				seen[j] = true
			}
			return pair(a), true
		case "Cong":
			if len(a) == 4 && pair(a).within(len(p.Nodes)) && pair(a[2:]).within(len(prev)) {
				f, x := prev[a[2]], prev[a[3]]
				for i, u := range a[:2] {
					t := p.Nodes[u].App
					if t == nil || *t != (pair{f[i], x[i]}) {
						return pair{}, false
					}
				}
				return pair(a), true
			}
		}
	}
	return pair{}, false
}

func (c certificate) verify() error {
	if err := c.problem.validate(); err != nil {
		return err
	}
	prev := make([]pair, 0, len(c.Steps))
	for i, s := range c.Steps {
		q, ok := c.infer(s, prev)
		if !ok {
			return fmt.Errorf("invalid step %d", i)
		}
		prev = append(prev, q)
	}
	if !in(c.Root, len(prev)) || prev[c.Root] != c.Goal {
		return errors.New("root does not prove goal")
	}
	return nil
}
