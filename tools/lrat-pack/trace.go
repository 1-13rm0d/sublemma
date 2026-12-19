package main

import (
	"bufio"
	"encoding/binary"
	"fmt"
	"io"
	"math/bits"
	"os"
	"sort"
)

type plan struct {
	hints, kept  int
	starts       []int // indices into records
	width, chunk int
	spool        *os.File
}
type marks struct {
	dense  []uint32
	epoch  uint32
	sparse map[uint32]bool
}

func (m *marks) next() {
	m.epoch++
	if m.epoch == 0 {
		clear(m.dense)
		m.epoch++
	}
	clear(m.sparse)
}
func (m *marks) has(l uint32) bool {
	if uint64(l) < uint64(len(m.dense)) {
		return m.dense[l] == m.epoch
	}
	return m.sparse[l]
}
func (m *marks) add(l uint32) {
	if uint64(l) < uint64(len(m.dense)) {
		m.dense[l] = m.epoch
	} else {
		m.sparse[l] = true
	}
}

// The spool contains pairs of dense clause indices (plus one) and propagated
// literals, with zero in the second position identifying the conflict.
func (d *database) prepare(spool *os.File, segmentHints, chunk int, rank bool) (*plan, error) {
	p := &plan{spool: spool, chunk: chunk}
	w := bufio.NewWriterSize(spool, 1<<20)
	marks := marks{dense: make([]uint32, min(uint64(d.maxToken)+2, 1<<20)), sparse: map[uint32]bool{}}
	var bytes []byte
	fresh := true
	segmentCount := 0
	for i := d.formula; i < len(d.records); i++ {
		r := &d.records[i]
		if !r.keep {
			continue
		}
		if fresh {
			p.starts = append(p.starts, i)
			segmentCount = 0
			fresh = false
		}
		r.segment = len(p.starts) - 1
		marks.next()
		for _, l := range d.clause(i) {
			marks.add(l)
			d.maxToken = max(d.maxToken, l)
		}
		bytes = bytes[:0]
		conflict := false
		err := d.visit(i, func(k int) error {
			if conflict {
				return nil
			}
			unit := uint32(0)
			for _, l := range d.clause(k) {
				if marks.has(l) {
					continue
				}
				if unit != 0 && l != unit {
					return fmt.Errorf("step %d: hint %d leaves multiple literals", r.id, d.records[k].id)
				}
				unit = l
			}
			p.hints++
			segmentCount++
			h := &d.records[k]
			if h.uses == 0 {
				h.firstUse = p.hints
			}
			h.uses++
			h.lastUse = r.segment
			bytes = binary.AppendUvarint(bytes, uint64(k+1))
			bytes = binary.AppendUvarint(bytes, uint64(unit))
			if unit == 0 {
				conflict = true
			} else {
				marks.add(unit ^ 1)
				d.maxToken = max(d.maxToken, unit)
			}
			return nil
		})
		if err != nil {
			return nil, err
		}
		if !conflict {
			return nil, fmt.Errorf("step %d has no conflict", r.id)
		}
		if _, err = w.Write(bytes); err != nil {
			return nil, err
		}
		p.kept++
		fresh = segmentHints > 0 && segmentCount >= segmentHints
	}
	if err := w.Flush(); err != nil {
		return nil, err
	}
	if _, err := spool.Seek(0, 0); err != nil {
		return nil, err
	}
	var order []int
	for k := range d.records {
		r := &d.records[k]
		if r.uses > 0 || (!rank && k >= d.formula && r.keep) {
			order = append(order, k)
		}
	}
	if rank {
		sort.Slice(order, func(i, j int) bool {
			a, b := d.records[order[i]], d.records[order[j]]
			if a.uses != b.uses {
				return a.uses > b.uses
			}
			return a.firstUse < b.firstUse
		})
		for k := d.formula; k < len(d.records); k++ {
			if d.records[k].keep && d.records[k].uses == 0 {
				order = append(order, k)
			}
		}
	}
	maxToken := uint64(d.maxToken)
	for key, k := range order {
		r := &d.records[k]
		r.key = key
		largest := uint64(key)
		if k < d.formula || (r.lastUse > r.segment && r.lastUse > 0) {
			largest++
		}
		maxToken = max(maxToken, largest)
	}
	p.width = bits.Len64(maxToken)
	if p.width == 0 {
		return nil, fmt.Errorf("zero field width in proof")
	}
	return p, nil
}

type checkpoints struct {
	add, drop [][]int
	live      map[int]bool
}

func newCuts(d *database, n int) *checkpoints {
	c := &checkpoints{add: make([][]int, n), drop: make([][]int, n), live: make(map[int]bool)}
	for k, r := range d.records {
		// Boundary b is immediately before segment b, starting at b=1.
		first := max(1, r.segment+1)
		if first > r.lastUse {
			continue
		}
		c.add[first] = append(c.add[first], k)
		if r.lastUse+1 < n {
			c.drop[r.lastUse+1] = append(c.drop[r.lastUse+1], k)
		}
	}
	return c
}
func (c *checkpoints) at(d *database, b int) []int {
	for _, k := range c.drop[b] {
		delete(c.live, k)
	}
	for _, k := range c.add[b] {
		c.live[k] = true
	}
	live := make([]int, 0, len(c.live))
	for k := range c.live {
		live = append(live, k)
	}
	sort.Slice(live, func(i, j int) bool { return d.records[live[i]].key < d.records[live[j]].key })
	return live
}
func (p *plan) steps(d *database, rd io.ByteReader, from, to int, put func(uint64)) error {
	for i := from; i < to; i++ {
		r := d.records[i]
		if !r.keep {
			continue
		}
		put(uint64(r.key))
		for _, l := range d.clause(i) {
			put(uint64(l))
		}
		put(0)
		for {
			ref, err := binary.ReadUvarint(rd)
			if err != nil {
				return err
			}
			u, err := binary.ReadUvarint(rd)
			if err != nil {
				return err
			}
			put(uint64(d.records[ref-1].key))
			if u == 0 {
				break
			}
			put(u)
		}
	}
	return nil
}
