package main

import (
	"encoding/json"
	"errors"
	"fmt"
	"math/big"
	"slices"
)

type rowHeavyPair [2]int64

func (p *rowHeavyPair) UnmarshalJSON(raw []byte) error {
	var labels []int64
	if err := json.Unmarshal(raw, &labels); err != nil {
		return err
	}
	if len(labels) != 2 || labels[0] < 0 || labels[1] < 0 || labels[0] == labels[1] {
		return errors.New("heavy pair must contain two distinct nonnegative int64 labels")
	}
	*p = rowHeavyPair{labels[0], labels[1]}
	return nil
}

func (p rowHeavyPair) intersects(q rowHeavyPair) bool {
	return p[0] == q[0] || p[0] == q[1] || p[1] == q[0] || p[1] == q[1]
}

func (p rowHeavyPair) exceedsBits(bits int) bool {
	return big.NewInt(p[0]).BitLen() > bits || big.NewInt(p[1]).BitLen() > bits
}

type rowPin struct {
	HeavyPair rowHeavyPair `json:"heavy_pair"`
	Rows      [][]int      `json:"rows"`
}

type rowChoicesSpec struct {
	HeavyPairs []rowHeavyPair `json:"heavy_pairs"`
	Target     rowHeavyPair   `json:"target"`
	Requested  []int          `json:"requested"`
	Pins       []rowPin       `json:"pins"`
}

type rowExclusion struct {
	Reason string `json:"reason"`
	Pin    *int   `json:"pin,omitempty"`
}

type rowChoice struct {
	Index      int                  `json:"index"`
	Candidates []int                `json:"candidates"`
	Exclusions map[int]rowExclusion `json:"exclusions"`
}

func (p *rowPin) UnmarshalJSON(raw []byte) error {
	// Decode through a distinct type to avoid recursively calling this method.
	type plainPin rowPin
	fields, err := object(raw, (*plainPin)(p), "heavy_pair", "rows")
	if err != nil {
		return err
	}
	if _, ok := fields["heavy_pair"]; !ok {
		return errors.New("pin requires heavy_pair")
	}
	if _, ok := fields["rows"]; !ok {
		return errors.New("pin requires rows")
	}
	return nil
}

func parseRowChoices(raw []byte) (*rowChoicesSpec, error) {
	c := &rowChoicesSpec{Pins: []rowPin{}}
	fields, err := object(raw, c, "heavy_pairs", "target", "requested", "pins")
	if err != nil {
		return nil, err
	}
	for _, key := range []string{"heavy_pairs", "target", "requested"} {
		if _, ok := fields[key]; !ok {
			return nil, fmt.Errorf("row_choices requires %s", key)
		}
	}
	n := len(c.HeavyPairs)
	if n == 0 {
		return nil, errors.New("heavy_pairs must be nonempty")
	}
	if len(c.Requested) == 0 {
		return nil, errors.New("requested must be nonempty")
	}
	seen := make(map[int]bool, len(c.Requested))
	for _, i := range c.Requested {
		if i < 0 || i >= n {
			return nil, fmt.Errorf("requested coordinate %d out of range", i)
		}
		if seen[i] {
			return nil, fmt.Errorf("duplicate requested coordinate %d", i)
		}
		if c.HeavyPairs[i].intersects(c.Target) {
			return nil, fmt.Errorf("requested coordinate %d intersects target", i)
		}
		seen[i] = true
	}
	for p, pin := range c.Pins {
		used := make(map[int]bool)
		for k, row := range pin.Rows {
			if len(row) != 2 {
				return nil, fmt.Errorf("pin %d row %d must contain two coordinates", p, k)
			}
			u, v := row[0], row[1]
			if u < 0 || u >= n || v < 0 || v >= n {
				return nil, fmt.Errorf("pin %d row %d coordinate out of range", p, k)
			}
			if u == v {
				return nil, fmt.Errorf("pin %d row %d repeats a coordinate", p, k)
			}
			if used[u] || used[v] {
				return nil, fmt.Errorf("pin %d row %d reuses a coordinate", p, k)
			}
			a, b := c.HeavyPairs[u], c.HeavyPairs[v]
			if a.intersects(b) {
				return nil, fmt.Errorf("pin %d row %d has overlapping endpoint heavy pairs", p, k)
			}
			if a.intersects(pin.HeavyPair) || b.intersects(pin.HeavyPair) {
				return nil, fmt.Errorf("pin %d row %d intersects pin heavy_pair", p, k)
			}
			used[u], used[v] = true, true
		}
	}
	return c, nil
}

func (c *rowChoicesSpec) run(r *result, b *budget, bits int) error {
	if big.NewInt(int64(len(c.HeavyPairs)-1)).BitLen() > bits || c.Target.exceedsBits(bits) {
		return errBudget
	}
	for _, pair := range c.HeavyPairs {
		if pair.exceedsBits(bits) {
			return errBudget
		}
	}
	for _, pin := range c.Pins {
		if pin.HeavyPair.exceedsBits(bits) {
			return errBudget
		}
	}

	requested := slices.Clone(c.Requested)
	slices.Sort(requested)
	records := make([]rowChoice, 0, len(requested))
	for _, i := range requested {
		candidates := []int{}
		exclusions := make(map[int]rowExclusion)
	partners:
		for j, pair := range c.HeavyPairs {
			if err := b.take(); err != nil {
				return err
			}
			switch {
			case i == j:
				exclusions[j] = rowExclusion{Reason: "self"}
			case pair.intersects(c.Target):
				exclusions[j] = rowExclusion{Reason: "target"}
			case c.HeavyPairs[i].intersects(pair):
				exclusions[j] = rowExclusion{Reason: "overlap"}
			default:
				for p, pin := range c.Pins {
					if !pin.HeavyPair.intersects(c.Target) {
						continue
					}
					for _, row := range pin.Rows {
						if err := b.take(); err != nil {
							return err
						}
						if (row[0] == i && row[1] == j) || (row[0] == j && row[1] == i) {
							pinIdx := p
							exclusions[j] = rowExclusion{Reason: "pinned", Pin: &pinIdx}
							continue partners
						}
					}
				}
				candidates = append(candidates, j)
			}
		}
		records = append(records, rowChoice{
			Index:      i,
			Candidates: candidates,
			Exclusions: exclusions,
		})
	}
	r.RowChoices = records
	r.Status = "computed"
	return nil
}
