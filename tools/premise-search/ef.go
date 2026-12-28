package main

import (
	"fmt"
	"math/bits"
	"sort"
)

const (
	efBlockSize  = 32
	efHeaderBits = 128 // packed base/end uint32 pair and uint64 payload bit offset
	rankStride   = 512
)

// EF stores all headers followed by concatenated (low, high) streams.
// Only the final word has padding. Global lists rebuild a sparse rank
// directory on load to bound select scans without storing another ID list.
type EF struct {
	N           int
	U           uint32
	Partitioned bool
	Words       []uint64
	ranks       []uint32
}

type efBlock struct {
	base                      uint32
	n, low, high, width, size uint64
}

func layout(base, u uint32, n int, off uint64) efBlock {
	b := efBlock{base: base, n: uint64(n), low: off}
	if n == 0 {
		return b
	}
	b.width = uint64(max(0, bits.Len64(uint64(u)/b.n)-1))
	b.high = off + b.n*b.width
	b.size = b.n + ((uint64(u) + (1 << b.width) - 1) >> b.width)
	return b
}

func (b efBlock) end() uint64 { return b.high + b.size }

func encodeEF(ids []uint32, u uint32) (*EF, error) {
	for i, x := range ids {
		if x >= u || i > 0 && ids[i-1] >= x {
			return nil, fmt.Errorf("invalid posting %d at %d (U=%d)", x, i, u)
		}
	}
	e := &EF{N: len(ids), U: u}
	global := layout(0, u, e.N, 0).end()
	var payload uint64
	for i := 0; i < e.N; i += efBlockSize {
		j := min(i+efBlockSize, e.N)
		payload += layout(0, ids[j-1]-ids[i]+1, j-i, 0).end()
	}
	headers := uint64(e.blocks()) * efHeaderBits
	size := global
	if payload+headers < global {
		e.Partitioned = true
		size = payload + headers
	}
	e.Words = make([]uint64, (size+63)/64)
	off := headers
	for i := 0; i < e.N; {
		if e.Partitioned {
			j := min(i+efBlockSize, e.N)
			h := 2 * (i / efBlockSize)
			e.Words[h] = uint64(ids[i]) | uint64(ids[j-1])<<32
			e.Words[h+1] = off
		}
		b := e.block(i / efBlockSize)
		for k, x := range ids[i : i+int(b.n)] {
			v := uint64(x - b.base)
			e.put(b.low+uint64(k)*b.width, v&((1<<b.width)-1))
			e.put(b.high+(v>>b.width)+uint64(k), 1)
		}
		off = b.end()
		i += int(b.n)
	}
	e.buildRanks()
	return e, nil
}

func (e *EF) blocks() int { return (e.N + efBlockSize - 1) / efBlockSize }
func (e *EF) block(j int) efBlock {
	if !e.Partitioned {
		return layout(0, e.U, e.N, 0)
	}
	pair := e.Words[2*j]
	base := uint32(pair)
	return layout(base, uint32(pair>>32)-base+1, min(efBlockSize, e.N-j*efBlockSize), e.Words[2*j+1])
}

func (e *EF) put(pos, v uint64) {
	if v == 0 {
		return
	}
	i, s := pos/64, pos%64
	e.Words[i] |= v << s
	if rest := v >> (64 - s); rest != 0 {
		e.Words[i+1] |= rest
	}
}

// window reads up to 64 bits starting at an arbitrary bit boundary.
func (e *EF) window(pos uint64) uint64 {
	i, s := pos/64, pos%64
	v := e.Words[i] >> s
	if s != 0 && i+1 < uint64(len(e.Words)) {
		v |= e.Words[i+1] << (64 - s)
	}
	return v
}

func (e *EF) buildRanks() {
	e.ranks = nil
	if e.Partitioned {
		return
	}
	b := e.block(0)
	var ones uint32
	for pos := uint64(0); pos+rankStride < b.size; pos += rankStride {
		for j := uint64(0); j < rankStride; j += 64 {
			ones += uint32(bits.OnesCount64(e.window(b.high + pos + j)))
		}
		e.ranks = append(e.ranks, ones)
	}
}

// selectBit returns the zero-based position of occurrence k in H.
// The caller supplies a valid rank, so padding cannot win a selection.
func (e *EF) selectBit(b efBlock, k uint64, one bool) uint64 {
	var pos uint64
	if len(e.ranks) > 0 {
		rank := func(i int) uint64 {
			n := uint64(e.ranks[i])
			if one {
				return n
			}
			return uint64(i+1)*rankStride - n
		}
		i := sort.Search(len(e.ranks), func(i int) bool { return rank(i) > k })
		if i > 0 {
			pos = uint64(i) * rankStride
			k -= rank(i - 1)
		}
	}
	for ; ; pos += 64 {
		w := e.window(b.high + pos)
		if !one {
			w = ^w
		}
		count := uint64(bits.OnesCount64(w))
		if k < count {
			for ; k > 0; k-- {
				w &= w - 1
			}
			return pos + uint64(bits.TrailingZeros64(w))
		}
		k -= count
	}
}

func (e *EF) value(b efBlock, i, p uint64) uint64 {
	if b.width == 0 {
		return uint64(b.base) + p - i
	}
	low := e.window(b.low+i*b.width) & ((1 << b.width) - 1)
	return uint64(b.base) + ((p - i) << b.width) + low
}

// Access requires 0 <= i < N.
func (e *EF) Access(i int) uint32 {
	b := e.block(i / efBlockSize)
	if e.Partitioned {
		i %= efBlockSize
	}
	k := uint64(i)
	return uint32(e.value(b, k, e.selectBit(b, k, true)))
}

// efCursor remembers the next posting and where to resume scanning H.
type efCursor struct {
	index int
	pos   uint64
}

// NextGEQ returns the first posting index whose ID is >= x, or N.
// Zero q-1 ends the preceding bucket. Only bucket q needs low comparisons.
func (e *EF) NextGEQ(x uint32) int {
	return e.seekGEQ(x).index
}

func (e *EF) seekGEQ(x uint32) efCursor {
	if x >= e.U || e.N == 0 {
		return efCursor{index: e.N}
	}
	start := 0
	if e.Partitioned {
		j := sort.Search(e.blocks(), func(j int) bool { return uint32(e.Words[2*j]>>32) >= x })
		if j == e.blocks() {
			return efCursor{index: e.N}
		}
		start = j * efBlockSize
	}
	b := e.block(start / efBlockSize)
	if x <= b.base {
		return efCursor{index: start}
	}
	q := uint64(x-b.base) >> b.width
	var p uint64
	if q > 0 {
		p = e.selectBit(b, q-1, false) + 1
	}
	i := p - q
	for e.window(b.high+p)&1 != 0 && e.value(b, i, p) < uint64(x) {
		i++
		p++
	}
	return efCursor{start + int(i), p}
}

// scan streams a list without materializing IDs.
func (e *EF) scan(visit func(int, uint32)) {
	e.scanTo(efCursor{}, e.N, visit)
}

// scanTo reuses the high-bit position after a seek or the previous BMW block.
func (e *EF) scanTo(c efCursor, end int, visit func(int, uint32)) efCursor {
	for c.index < end {
		b := e.block(c.index / efBlockSize)
		k := c.index
		if e.Partitioned {
			k %= efBlockSize
		}
		i := uint64(k)
		for i < b.n && c.index < end {
			w := e.window(b.high + c.pos)
			var consumed uint64
			for w != 0 && i < b.n && c.index < end {
				p := c.pos + uint64(bits.TrailingZeros64(w))
				visit(c.index, uint32(e.value(b, i, p)))
				consumed = p + 1
				c.index++
				i++
				w &= w - 1
			}
			if w == 0 {
				c.pos += 64
			} else {
				c.pos = consumed
			}
		}
		if i == b.n {
			c.pos = 0
		}
	}
	return c
}

// Validate lengths and headers before reading any payload. Walk set bits
// independently of select so malformed ranks cannot drive an unchecked read.
func (e *EF) validate(u uint32) error {
	if e == nil || e.U != u || e.N < 0 || uint64(e.N) > uint64(u) {
		return fmt.Errorf("invalid EF dimensions")
	}
	off := uint64(0)
	count := 1
	if e.Partitioned {
		count = e.blocks()
		off = uint64(count) * efHeaderBits
	}
	capacity := uint64(len(e.Words)) * 64
	if off > capacity {
		return fmt.Errorf("short EF headers")
	}
	var prev uint64
	for j := 0; j < count; j++ {
		if e.Partitioned {
			pair := e.Words[2*j]
			if e.Words[2*j+1] != off || uint32(pair) > uint32(pair>>32) || pair>>32 >= uint64(u) {
				return fmt.Errorf("invalid EF header")
			}
		}
		b := e.block(j)
		if b.end() > capacity {
			return fmt.Errorf("short EF payload")
		}
		var i uint64
		for p := uint64(0); p < b.size; {
			w := e.window(b.high + p)
			if w == 0 {
				p += 64
				continue
			}
			p += uint64(bits.TrailingZeros64(w))
			if p >= b.size {
				break
			}
			if i >= b.n || p == b.size-1 {
				return fmt.Errorf("invalid EF high bits")
			}
			v := e.value(b, i, p)
			if v >= uint64(u) || (j > 0 || i > 0) && v <= prev || e.Partitioned && i == 0 && v != uint64(b.base) {
				return fmt.Errorf("invalid EF ID %d", v)
			}
			prev = v
			i++
			p++
		}
		if i != b.n || e.Partitioned && prev != e.Words[2*j]>>32 {
			return fmt.Errorf("invalid EF block")
		}
		off = b.end()
	}
	if (off+63)/64 != uint64(len(e.Words)) || off%64 != 0 && e.window(off) != 0 {
		return fmt.Errorf("invalid EF padding")
	}
	e.buildRanks()
	return nil
}
