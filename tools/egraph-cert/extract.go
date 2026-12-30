package main

import (
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"math/big"
	"slices"
	"strings"

	"github.com/1-13rm0d/sublemma/tools/internal/strictjson"
)

const (
	maxBagSize   = 8
	maxNodes     = 256
	maxBags      = 4096
	maxCostBytes = 4096
)

type enode struct {
	ID       string   `json:"id"`
	Class    string   `json:"class"`
	Children []string `json:"children"`
	Cost     string   `json:"cost"`
}
type niceBag struct {
	ID       string   `json:"id"`
	Kind     string   `json:"kind"`
	Bag      []string `json:"bag"`
	Children []string `json:"children"`
	Vertex   string   `json:"vertex,omitempty"`
}
type decomposition struct {
	Root string    `json:"root"`
	Bags []niceBag `json:"bags"`
}
type extractionProblem struct {
	Classes []string      `json:"classes"`
	Nodes   []enode       `json:"nodes"`
	Root    string        `json:"root"`
	TD      decomposition `json:"td"`
}
type extractionCert struct {
	extractionProblem
	Selected []string `json:"selected_nodes"`
	Total    string   `json:"total_cost"`
}

func rational(s string) (*big.Rat, error) {
	a, b, frac := strings.Cut(s, "/")
	digits := func(t string) bool { return t != "" && strings.Trim(t, "0123456789") == "" }
	if len(s) <= 2*maxCostBytes+16 && digits(a) && (!frac || digits(b)) {
		// Both parts are decimal even when prefixed by zeros.
		num, _ := new(big.Int).SetString(a, 10)
		if !frac {
			return new(big.Rat).SetInt(num), nil
		}
		den, _ := new(big.Int).SetString(b, 10)
		if den.Sign() > 0 {
			return new(big.Rat).SetFrac(num, den), nil
		}
	}
	return nil, errors.New("expected nonnegative rational with positive denominator")
}

type incidence struct {
	nodes    map[string]int
	costs    []*big.Rat
	children map[string]map[string]bool
	bags     map[string]niceBag
	order    []niceBag // parent before children
	slot     map[string]int
}

func (p extractionProblem) validate() (*incidence, error) {
	if len(p.Classes) == 0 || len(p.Classes) > 256 || p.Nodes == nil || len(p.Nodes) > maxNodes || len(p.TD.Bags) > maxBags {
		return nil, errors.New("invalid class, node or bag count")
	}
	g := &incidence{nodes: map[string]int{}, children: map[string]map[string]bool{}, bags: map[string]niceBag{}, slot: map[string]int{}}
	classes := map[string]bool{}
	for _, c := range p.Classes {
		if c == "" || classes[c] {
			return nil, errors.New("empty or duplicate class")
		}
		classes[c] = true
	}
	if !classes[p.Root] {
		return nil, errors.New("unknown root class")
	}
	size := 0
	for i, u := range p.Nodes {
		if _, dup := g.nodes[u.ID]; dup || u.ID == "" || classes[u.ID] || !classes[u.Class] || u.Children == nil {
			return nil, fmt.Errorf("invalid node %q", u.ID)
		}
		size += len(u.Cost)
		if size > maxCostBytes {
			return nil, errors.New("node cost byte limit exceeded")
		}
		cost, err := rational(u.Cost)
		if err != nil {
			return nil, err
		}
		g.costs = append(g.costs, cost)
		g.nodes[u.ID] = i
		g.children[u.ID] = map[string]bool{}
		for _, c := range u.Children {
			if !classes[c] {
				return nil, fmt.Errorf("unknown child %q", c)
			}
			g.children[u.ID][c] = true
		}
	}
	for _, b := range p.TD.Bags {
		if b.ID == "" || g.bags[b.ID].ID != "" || b.Bag == nil || b.Children == nil || len(b.Bag) > maxBagSize {
			return nil, fmt.Errorf("invalid bag %q (maximum size %d)", b.ID, maxBagSize)
		}
		for i, v := range b.Bag {
			if (!classes[v] && g.children[v] == nil) || slices.Contains(b.Bag[:i], v) {
				return nil, fmt.Errorf("invalid vertex %q", v)
			}
		}
		g.bags[b.ID] = b
	}
	root := g.bags[p.TD.Root]
	if !slices.Contains(root.Bag, p.Root) {
		return nil, errors.New("missing TD root or root class")
	}
	g.order = []niceBag{root}
	seen := map[string]bool{root.ID: true}
	for i, v := range root.Bag {
		g.slot[v] = i
	}
	covered := map[[2]string]bool{}
	for i := 0; i < len(g.order); i++ {
		b := g.order[i]
		if !g.nice(b) {
			return nil, fmt.Errorf("invalid nice transition at %q", b.ID)
		}
		for _, v := range b.Bag {
			if g.children[v] != nil {
				for _, c := range b.Bag {
					if classes[c] {
						covered[[2]string{v, c}] = true
					}
				}
			}
		}
		for _, id := range b.Children {
			child, ok := g.bags[id]
			if !ok || seen[id] {
				return nil, errors.New("invalid TD child or repeated parent")
			}
			seen[id] = true
			g.order = append(g.order, child)
			// A connected occurrence subtree has exactly one highest bag.
			// Reuse slots only for vertices that cannot coexist in a bag.
			if b.Kind == "forget" {
				if _, exists := g.slot[b.Vertex]; exists {
					return nil, errors.New("running intersection violation")
				}
				var used [maxBagSize]bool
				for _, v := range b.Bag {
					used[g.slot[v]] = true
				}
				g.slot[b.Vertex] = slices.Index(used[:], false)
			}
		}
	}
	if len(seen) != len(g.bags) {
		return nil, errors.New("disconnected TD")
	}
	for _, u := range p.Nodes {
		if !covered[[2]string{u.ID, u.Class}] {
			return nil, errors.New("uncovered owner incidence")
		}
		for c := range g.children[u.ID] {
			if !covered[[2]string{u.ID, c}] {
				return nil, errors.New("uncovered child incidence")
			}
		}
	}
	return g, nil
}

func (g *incidence) nice(b niceBag) bool {
	subset := func(a, z []string) bool {
		for _, v := range a {
			if !slices.Contains(z, v) {
				return false
			}
		}
		return true
	}
	switch b.Kind {
	case "leaf":
		return len(b.Children) == 0 && len(b.Bag) == 0 && b.Vertex == ""
	case "intro", "forget":
		if len(b.Children) != 1 || b.Vertex == "" {
			return false
		}
		small, large := g.bags[b.Children[0]].Bag, b.Bag
		if b.Kind == "forget" {
			small, large = large, small
		}
		return len(large) == len(small)+1 && slices.Contains(large, b.Vertex) && !slices.Contains(small, b.Vertex) && subset(small, large)
	case "join":
		if len(b.Children) != 2 || b.Vertex != "" {
			return false
		}
		for _, id := range b.Children {
			a := g.bags[id].Bag
			if len(a) != len(b.Bag) || !subset(a, b.Bag) {
				return false
			}
		}
		return true
	}
	return false
}

func (c extractionCert) verifyExtraction() error {
	g, err := c.validate()
	if err != nil {
		return err
	}
	claimed, err := rational(c.Total)
	if err != nil {
		return err
	}
	sum := new(big.Rat)
	edges := map[string][]string{}
	degree := map[string]int{}
	for _, id := range c.Selected {
		i, ok := g.nodes[id]
		if !ok || degree[id] != 0 {
			return errors.New("unknown or duplicate selected node")
		}
		u := c.Nodes[i]
		sum.Add(sum, g.costs[i])
		edges[u.Class] = append(edges[u.Class], id)
		if _, exists := degree[u.Class]; !exists {
			degree[u.Class] = 0
		}
		degree[id] = 1
		edges[id] = u.Children
		for _, v := range u.Children {
			degree[v]++
		}
	}
	if len(edges[c.Root]) == 0 {
		return errors.New("root not covered")
	}
	var queue []string
	for v, d := range degree {
		if _, ok := edges[v]; !ok {
			return errors.New("child not covered")
		}
		if d == 0 {
			queue = append(queue, v)
		}
	}
	for i := 0; i < len(queue); i++ {
		for _, v := range edges[queue[i]] {
			degree[v]--
			if degree[v] == 0 {
				queue = append(queue, v)
			}
		}
	}
	if len(queue) != len(degree) {
		return errors.New("cyclic extraction")
	}
	if sum.Cmp(claimed) != 0 {
		return errors.New("incorrect total cost")
	}
	return nil
}

// encoding/json also accepts case variants of struct tags.
func exactKeys(x any) bool {
	switch v := x.(type) {
	case map[string]any:
		for k, item := range v {
			if strings.Trim(k, "abcdefghijklmnopqrstuvwxyz_") != "" || !exactKeys(item) {
				return false
			}
		}
	case []any:
		for _, item := range v {
			if !exactKeys(item) {
				return false
			}
		}
	}
	return true
}

func runExtraction(data []byte, verify bool, out io.Writer) error {
	var c extractionCert
	var dst any = &c.extractionProblem
	if verify {
		dst = &c
	}
	opts := strictjson.Options{DisallowUnknownFields: true, RejectNulls: true}
	if err := strictjson.DecodeBytes(data, dst, opts); err != nil {
		return err
	}
	var raw any
	if err := json.Unmarshal(data, &raw); err != nil || !exactKeys(raw) {
		return errors.New("invalid field name")
	}
	if !verify {
		var err error
		c, err = c.extractionProblem.extract(true)
		if err != nil {
			return err
		}
	}
	if err := c.verifyExtraction(); err != nil {
		return err
	}
	if verify {
		_, err := fmt.Fprintln(out, `{"status":"verified"}`)
		return err
	}
	encoded, err := json.Marshal(c)
	if err != nil {
		return err
	}
	if int64(len(encoded)) >= strictjson.DefaultMaxBytes {
		return errors.New("certificate exceeds verification input limit")
	}
	_, err = out.Write(append(encoded, '\n'))
	return err
}
