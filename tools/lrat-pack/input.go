package main

import (
	"bufio"
	"bytes"
	"errors"
	"fmt"
	"io"
	"os"
	"strconv"
)

type record struct {
	id                               uint64
	start, end                       int // offsets in the literal arena
	rawStart                         int64
	rawLen                           int
	keep                             bool
	uses, firstUse, lastUse, segment int
	key                              int
}
type database struct {
	records  []record
	index    map[uint64]int
	literals []uint32
	formula  int
	maxToken uint32
	proof    *os.File
	buf      []byte
}

func (d *database) clause(i int) []uint32 {
	r := d.records[i]
	return d.literals[r.start:r.end]
}
func (d *database) add(id uint64, literals []uint32, pos int64, size int) error {
	if id == 0 {
		return errors.New("zero clause identifier")
	}
	if _, exists := d.index[id]; exists {
		return fmt.Errorf("duplicate clause %d", id)
	}
	d.index[id] = len(d.records)
	r := record{id: id, start: len(d.literals), rawStart: pos, rawLen: size, firstUse: -1, lastUse: -1, segment: -1, key: -1}
	d.literals = append(d.literals, literals...)
	r.end = len(d.literals)
	d.records = append(d.records, r)
	return nil
}

type tokens struct{ line []byte }

func asciiSpace(b byte) bool {
	return b == ' ' || (b >= '\t' && b <= '\r')
}

func (s *tokens) next() ([]byte, bool) {
	i := 0
	for i < len(s.line) && asciiSpace(s.line[i]) {
		i++
	}
	s.line = s.line[i:]
	if len(s.line) == 0 {
		return nil, false
	}
	i = 0
	for i < len(s.line) && !asciiSpace(s.line[i]) {
		i++
	}
	t := s.line[:i]
	s.line = s.line[i:]
	return t, true
}
func (s *tokens) integer() (int64, error) {
	t, ok := s.next()
	if !ok {
		return 0, io.ErrUnexpectedEOF
	}
	return strconv.ParseInt(string(t), 10, 32)
}
func readLits(t *tokens, dst []uint32) ([]uint32, error) {
	dst = dst[:0]
	for {
		v, err := t.integer()
		if err != nil {
			return nil, err
		}
		if v == 0 {
			return dst, nil
		}
		var l uint32
		if v < 0 {
			if v == -1<<31 {
				return nil, errors.New("literal out of range")
			}
			l = uint32(-2*v + 1)
		} else {
			l = uint32(2 * v)
		}
		dst = append(dst, l)
	}
}
func lines(f *os.File, fn func([]byte, int64) (bool, error)) error {
	rd := bufio.NewReaderSize(f, 1<<20)
	var offset int64
	var extra []byte
	for {
		part, readErr := rd.ReadSlice('\n')
		if readErr == bufio.ErrBufferFull {
			extra = append(extra, part...)
			continue
		}
		line := part
		if len(extra) > 0 {
			line = append(extra, part...)
		}
		if len(line) > 0 {
			stop, err := fn(line, offset)
			if err != nil {
				return fmt.Errorf("%s at byte %d: %w", f.Name(), offset, err)
			}
			if stop {
				return nil
			}
		}
		offset += int64(len(line))
		if readErr == io.EOF {
			return nil
		}
		if readErr != nil {
			return readErr
		}
		extra = extra[:0]
	}
}
func readDatabase(cnf, proof *os.File) (*database, error) {
	d := &database{index: make(map[uint64]int), proof: proof}
	var scratch []uint32
	count := -1
	var variables uint64
	err := lines(cnf, func(line []byte, pos int64) (bool, error) {
		t := tokens{line}
		first, ok := t.next()
		if !ok || bytes.Equal(first, []byte("c")) {
			return false, nil
		}
		if bytes.Equal(first, []byte("p")) {
			if count >= 0 || len(d.records) != 0 {
				return false, errors.New("misplaced DIMACS header")
			}
			format, _ := t.next()
			vars, _ := t.next()
			clauses, _ := t.next()
			if _, extra := t.next(); extra || string(format) != "cnf" {
				return false, errors.New("malformed DIMACS header")
			}
			var err error
			variables, err = strconv.ParseUint(string(vars), 10, 31)
			if err != nil {
				return false, fmt.Errorf("DIMACS variable count: %w", err)
			}
			count, err = strconv.Atoi(string(clauses))
			if err != nil || count < 0 {
				return false, errors.New("invalid DIMACS clause count")
			}
			return false, nil
		}
		t = tokens{line}
		var err error
		scratch, err = readLits(&t, scratch)
		if err != nil {
			return false, err
		}
		if _, ok := t.next(); ok {
			return false, errors.New("unexpected data after DIMACS clause")
		}
		for _, l := range scratch {
			if count >= 0 && uint64(l>>1) > variables {
				return false, fmt.Errorf("variable %d exceeds DIMACS header", l>>1)
			}
			d.maxToken = max(d.maxToken, l)
		}
		return false, d.add(uint64(len(d.records)+1), scratch, pos, len(line))
	})
	if err != nil {
		return nil, err
	}
	d.formula = len(d.records)
	if count >= 0 && count != d.formula {
		return nil, errors.New("DIMACS clause count disagrees with header")
	}
	empty := false
	err = lines(proof, func(line []byte, pos int64) (bool, error) {
		t := tokens{line}
		a, ok := t.next()
		if !ok {
			return false, nil
		}
		id, err := strconv.ParseUint(string(a), 10, 64)
		if err != nil {
			return false, err
		}
		body := t
		tag, ok := t.next()
		if !ok {
			return false, io.ErrUnexpectedEOF
		}
		if bytes.Equal(tag, []byte("d")) {
			return false, nil
		}
		scratch, err = readLits(&body, scratch)
		if err != nil {
			return false, err
		}
		if err = d.add(id, scratch, pos, len(line)); err != nil {
			return false, err
		}
		// Validate syntax even for unused additions, matching the input format.
		if err = visitHints(&body, func(uint64) error { return nil }); err != nil {
			return false, err
		}
		empty = len(scratch) == 0
		return empty, nil
	})
	if err != nil {
		return nil, err
	}
	if !empty {
		return nil, errors.New("no derived empty clause")
	}
	return d, nil
}
func visitHints(t *tokens, f func(uint64) error) error {
	for {
		tok, ok := t.next()
		if !ok {
			return io.ErrUnexpectedEOF
		}
		if len(tok) > 0 && tok[0] == '-' {
			return errors.New("RAT hints are unsupported")
		}
		id, err := strconv.ParseUint(string(tok), 10, 64)
		if err != nil {
			return err
		}
		if id == 0 {
			if _, more := t.next(); more {
				return errors.New("trailing LRAT fields")
			}
			return nil
		}
		if err := f(id); err != nil {
			return err
		}
	}
}
func (d *database) visit(i int, f func(int) error) error {
	r := d.records[i]
	if cap(d.buf) < r.rawLen {
		d.buf = make([]byte, r.rawLen)
	}
	line := d.buf[:r.rawLen]
	if _, err := d.proof.ReadAt(line, r.rawStart); err != nil {
		return err
	}
	t := tokens{line}
	t.next()
	for {
		v, err := t.integer()
		if err != nil {
			return err
		}
		if v == 0 {
			break
		}
	}
	return visitHints(&t, func(id uint64) error {
		k, ok := d.index[id]
		if !ok || k >= i {
			return fmt.Errorf("step %d references missing or later clause %d", r.id, id)
		}
		return f(k)
	})
}
func (d *database) trim() error {
	d.records[len(d.records)-1].keep = true
	for i := len(d.records) - 1; i >= d.formula; i-- {
		if !d.records[i].keep {
			continue
		}
		err := d.visit(i, func(k int) error { d.records[k].keep = true; return nil })
		if err != nil {
			return err
		}
	}
	return nil
}
