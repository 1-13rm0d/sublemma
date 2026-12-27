package main

import (
	"encoding/binary"
	"errors"
	"fmt"
	"math/big"
	"slices"
)

type design struct {
	V          int     `json:"v"`
	K          int     `json:"k"`
	T          int     `json:"t"`
	BlockCount *int64  `json:"block_count"`
	Blocks     [][]int `json:"blocks"`
	Candidates [][]int `json:"candidates"`
}

func parseDesign(raw []byte) (*design, error) {
	var d design
	if _, err := object(raw, &d, "v", "k", "t", "block_count", "blocks", "candidates"); err != nil {
		return nil, err
	}
	if d.T < 1 || d.K < d.T || d.V < d.K || d.V > decisionCap {
		return nil, fmt.Errorf("require 1 <= t <= k <= v <= %d", decisionCap)
	}
	if (d.Blocks != nil && d.Candidates != nil) || (d.BlockCount != nil && *d.BlockCount < 0) {
		return nil, errors.New("blocks and candidates are mutually exclusive, and block_count must be nonnegative")
	}
	return &d, nil
}

// binomial stops as soon as the increasing multiplicative formula passes limit.
func binomial(n, k, limit int) int {
	k = min(k, n-k)
	value := int64(1)
	for i := 1; i <= k; i++ {
		value = value * int64(n-k+i) / int64(i)
		if value > int64(limit) {
			return limit + 1
		}
	}
	return int(value)
}

func subsets(n, k int, visit func([]int) error) error {
	current := make([]int, k)
	for i := range current {
		current[i] = i
	}
	for {
		if err := visit(current); err != nil {
			return err
		}
		i := k - 1
		for i >= 0 && current[i] == n-k+i {
			i--
		}
		if i < 0 {
			return nil
		}
		current[i]++
		for j := i + 1; j < k; j++ {
			current[j] = current[j-1] + 1
		}
	}
}

func subsetKey(values []int, block []int) string {
	var key []byte
	for _, i := range values {
		k := i
		if block != nil {
			k = block[i]
		}
		key = binary.AppendUvarint(key, uint64(k))
	}
	return string(key)
}

func normalizeBlocks(blocks [][]int, d *design) error {
	for i, block := range blocks {
		if len(block) != d.K {
			return fmt.Errorf("block %d must have %d elements", i, d.K)
		}
		slices.Sort(block)
		for j, point := range block {
			if point < 0 || point >= d.V {
				return fmt.Errorf("point %d in block %d is outside 0..%d", point, i, d.V-1)
			}
			if j > 0 && point == block[j-1] {
				return fmt.Errorf("duplicate point %d in block %d", point, i)
			}
		}
	}
	slices.SortFunc(blocks, slices.Compare)
	for i := 1; i < len(blocks); i++ {
		if slices.Equal(blocks[i-1], blocks[i]) {
			return fmt.Errorf("duplicate block %v", blocks[i])
		}
	}
	return nil
}

func (d *design) run(r *result, b *budget, bits int) error {
	if big.NewInt(int64(d.V-1)).BitLen() > bits {
		return errBudget
	}
	mismatch := func(reason string) error {
		r.Status, r.Error = "mismatch", reason
		return nil
	}
	blocks := d.Blocks
	if blocks == nil {
		blocks = d.Candidates
	}
	// Work on copies so running a parsed spec twice has the same diagnostics.
	if blocks != nil {
		if len(blocks) > b.limit {
			return errBudget
		}
		copyOfBlocks := make([][]int, len(blocks))
		for i, block := range blocks {
			copyOfBlocks[i] = slices.Clone(block)
		}
		blocks = copyOfBlocks
		if err := normalizeBlocks(blocks, d); err != nil {
			return mismatch(err.Error())
		}
	}

	required := binomial(d.V, d.T, b.limit)
	if required > b.limit {
		return errBudget
	}
	perBlock := binomial(d.K, d.T, b.limit)
	if required%perBlock != 0 {
		return mismatch("the required incidences cannot be partitioned into blocks of this size")
	}
	requiredBlocks := required / perBlock
	if d.BlockCount != nil && *d.BlockCount != int64(requiredBlocks) {
		return mismatch(fmt.Sprintf("complete coverage requires %d blocks", requiredBlocks))
	}
	if d.Blocks != nil {
		covered := make(map[string]bool)
		for _, block := range blocks {
			var duplicate bool
			err := subsets(d.K, d.T, func(subset []int) error {
				if err := b.spend(d.T); err != nil {
					return err
				}
				key := subsetKey(subset, block)
				if covered[key] {
					duplicate = true
					return errors.New("duplicate incidence")
				}
				covered[key] = true
				return nil
			})
			if duplicate {
				return mismatch(fmt.Sprintf("duplicate incidence in block %v", block))
			}
			if err != nil {
				return err
			}
		}
		if len(covered) != required {
			return mismatch(fmt.Sprintf("missing incidence: covered %d of %d", len(covered), required))
		}
		r.Blocks, r.Status = blocks, "verified"
		return nil
	}

	if blocks == nil {
		if binomial(d.V, d.K, b.limit) > b.limit/d.K {
			return errBudget
		}
		if err := subsets(d.V, d.K, func(block []int) error {
			if err := b.spend(d.K); err != nil {
				return err
			}
			blocks = append(blocks, slices.Clone(block))
			return nil
		}); err != nil {
			return err
		}
	}
	incidenceBudget := (b.limit - b.used) / d.T
	if required > incidenceBudget || len(blocks) > (incidenceBudget-required)/perBlock {
		return errBudget
	}
	indices := make(map[string]int, required)
	byColumn := make([][]int, required)
	if err := subsets(d.V, d.T, func(subset []int) error {
		if err := b.spend(d.T); err != nil {
			return err
		}
		indices[subsetKey(subset, nil)] = len(indices)
		return nil
	}); err != nil {
		return err
	}
	rows := make([][]int, len(blocks))
	for i, block := range blocks {
		if err := subsets(d.K, d.T, func(subset []int) error {
			if err := b.spend(d.T); err != nil {
				return err
			}
			column := indices[subsetKey(subset, block)]
			rows[i] = append(rows[i], column)
			byColumn[column] = append(byColumn[column], i)
			return nil
		}); err != nil {
			return err
		}
	}
	cover := exactCover{rows: rows, columns: byColumn, covered: make([]bool, required), budget: b}
	found, err := cover.search(required)
	if err != nil {
		return err
	}
	if !found {
		return mismatch("no exact cover")
	}
	slices.Sort(cover.chosen)
	for _, i := range cover.chosen {
		r.Blocks = append(r.Blocks, blocks[i])
	}
	r.Status = "found"
	return nil
}

type exactCover struct {
	rows, columns [][]int
	covered       []bool
	chosen        []int
	budget        *budget
}

func (c *exactCover) search(remaining int) (bool, error) {
	if remaining == 0 {
		return true, nil
	}
	var best []int
	for column, rows := range c.columns {
		if err := c.budget.take(); err != nil {
			return false, err
		}
		if c.covered[column] {
			continue
		}
		var choices []int
		for _, row := range rows {
			compatible := true
			for _, j := range c.rows[row] {
				if err := c.budget.take(); err != nil {
					return false, err
				}
				if c.covered[j] {
					compatible = false
					break
				}
			}
			if compatible {
				choices = append(choices, row)
			}
		}
		if len(choices) == 0 {
			return false, nil
		}
		if best == nil || len(choices) < len(best) {
			best = choices
		}
	}
	for _, row := range best {
		c.chosen = append(c.chosen, row)
		for _, j := range c.rows[row] {
			c.covered[j] = true
		}
		if found, err := c.search(remaining - len(c.rows[row])); found || err != nil {
			return found, err
		}
		for _, j := range c.rows[row] {
			c.covered[j] = false
		}
		c.chosen = c.chosen[:len(c.chosen)-1]
	}
	return false, nil
}
