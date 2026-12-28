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

type node struct {
	Name string `json:"const,omitempty"`
	App  *pair  `json:"app,omitempty"`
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
	return errors.New("unknown node")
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

func decode(data []byte, verify bool) (certificate, error) {
	var c certificate
	var obj map[string]json.RawMessage
	opts := strictjson.Options{DisallowUnknownFields: true, RejectNulls: true}
	if err := strictjson.DecodeBytes(data, &obj, opts); err != nil {
		return c, err
	}
	fields := map[string]any{"nodes": &c.Nodes, "assumptions": &c.Assumptions, "goal": &c.Goal}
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
	return c, nil
}

func in(i, n int) bool           { return i >= 0 && i < n }
func (p pair) within(n int) bool { return in(p[0], n) && in(p[1], n) }
func (p problem) validate() error {
	names := map[string]bool{}
	for i, t := range p.Nodes {
		if t.App != nil {
			if !t.App.within(i) || t.Name != "" {
				return fmt.Errorf("invalid application %d", i)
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
