package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"math/big"
)

type interval struct {
	Name string `json:"name"`
	Min  string `json:"min"`
	Max  string `json:"max"`
}

type result struct {
	ID                 string            `json:"id"`
	Mode               string            `json:"mode"`
	SpecSHA256         string            `json:"spec_sha256"`
	Status             string            `json:"status"`
	Evaluated          uint64            `json:"evaluated"`
	PredicateEvaluated uint64            `json:"predicate_evaluated"`
	Visited            uint64            `json:"visited"`
	SearchedIntervals  []interval        `json:"searched_intervals"`
	ElapsedMS          int64             `json:"elapsed_ms"`
	Witness            map[string]string `json:"witness,omitempty"`
	Divisors           map[string]string `json:"divisors,omitempty"`
	Error              string            `json:"error,omitempty"`
	values             []*big.Int
	coverage           []bounds
}

type bounds struct{ lo, hi *big.Int }

func newEvaluation(s *spec, b *budget, values []*big.Int) *evaluation {
	return &evaluation{
		budget: b, spec: s, values: values,
		divisors: map[string]string{}, primality: map[string]bool{},
	}
}

func (e *evaluation) filters() (bool, error) {
	for i, v := range e.spec.Vars {
		if err := e.tick(); err != nil {
			return false, err
		}
		n := e.values[i]
		if n.Cmp(v.lo) < 0 || n.Cmp(v.hi) > 0 ||
			(v.mod != nil && new(big.Int).Mod(n, v.mod).Cmp(v.residue) != 0) {
			return false, nil
		}
		if v.Prime {
			prime, err := e.prime(n)
			if err != nil || !prime {
				return false, err
			}
		}
	}
	return e.all(e.spec.symmetry)
}

func (e *evaluation) all(exprs []*expr) (bool, error) {
	for _, x := range exprs {
		ok, err := e.truth(x)
		if err != nil || !ok {
			return false, err
		}
	}
	return true, nil
}

func (e *evaluation) goal(r *result) (bool, error) {
	ok, err := e.all(e.spec.guards)
	if err != nil || !ok {
		return false, err
	}
	r.PredicateEvaluated++
	ok, err = e.truth(e.spec.predicate)
	return ok == (e.spec.Mode == "exists"), err
}

func (r *result) track(values []*big.Int) {
	r.Evaluated++
	for i, n := range values {
		b := &r.coverage[i]
		if b.lo == nil || n.Cmp(b.lo) < 0 {
			b.lo = new(big.Int).Set(n)
		}
		if b.hi == nil || n.Cmp(b.hi) > 0 {
			b.hi = new(big.Int).Set(n)
		}
	}
}

func (r *result) found(e *evaluation) {
	r.Status = "found"
	r.values = append([]*big.Int(nil), e.values...)
	r.Witness = make(map[string]string, len(e.values))
	for i, v := range e.spec.Vars {
		r.Witness[v.Name] = e.values[i].String()
	}
	r.Divisors = e.divisors
}

func (v variable) first(lo *big.Int) *big.Int {
	if v.mod == nil {
		return lo
	}
	offset := new(big.Int).Sub(v.residue, lo)
	return offset.Mod(offset, v.mod).Add(offset, lo)
}

func (v variable) last(hi *big.Int) *big.Int {
	if v.mod == nil {
		return hi
	}
	offset := new(big.Int).Sub(hi, v.residue)
	return offset.Sub(hi, offset.Mod(offset, v.mod))
}

func smaller(a, b *big.Int) *big.Int {
	if a.Cmp(b) <= 0 {
		return a
	}
	return b
}

func larger(a, b *big.Int) *big.Int {
	if a.Cmp(b) >= 0 {
		return a
	}
	return b
}

// nextMagnitude returns the first available magnitude at least floor. It
// jumps empty ranges even for singleton domains far from zero.
func (v variable) nextMagnitude(floor *big.Int) *big.Int {
	pos := v.first(larger(v.lo, floor))
	neg := v.last(smaller(v.hi, new(big.Int).Neg(floor)))
	if pos.Cmp(v.hi) > 0 {
		if neg.Cmp(v.lo) < 0 {
			return nil
		}
		return new(big.Int).Neg(neg)
	}
	if neg.Cmp(v.lo) < 0 {
		return pos
	}
	return smaller(pos, new(big.Int).Neg(neg))
}

func search(s *spec, b *budget, limit uint64, r *result) error {
	radius := zero
	for _, v := range s.Vars {
		first := v.nextMagnitude(zero)
		if first == nil {
			r.Status = "exhausted"
			return nil
		}
		radius = larger(radius, first)
	}
	values := make([]*big.Int, len(s.Vars))
	for radius != nil {
		if err := b.tick(); err != nil {
			return err
		}
		neg := new(big.Int).Neg(radius)
		ranges := make([]bounds, len(values))
		suffixEdge := make([]bool, len(values)+1)
		for i := len(values) - 1; i >= 0; i-- {
			v := s.Vars[i]
			lo := v.first(larger(v.lo, neg))
			hi := v.last(smaller(v.hi, radius))
			ranges[i] = bounds{lo, hi}
			suffixEdge[i] = suffixEdge[i+1] || lo.Cmp(neg) == 0 || hi.Cmp(radius) == 0
		}
		var visit func(int, bool) (bool, error)
		visit = func(i int, onEdge bool) (bool, error) {
			if err := b.tick(); err != nil {
				return false, err
			}
			if i == len(values) {
				r.Visited++
				e := newEvaluation(s, b, values)
				ok, err := e.filters()
				if err != nil || !ok {
					return false, err
				}
				if r.Evaluated == limit {
					return false, errBudget
				}
				r.track(values)
				ok, err = e.goal(r)
				if ok && err == nil {
					r.found(e)
				}
				return ok, err
			}
			run := func(n *big.Int) (bool, error) {
				values[i] = n
				return visit(i+1, onEdge || n.Cmp(neg) == 0 || n.Cmp(radius) == 0)
			}
			box := ranges[i]
			if !onEdge && !suffixEdge[i+1] {
				if box.lo.Cmp(neg) == 0 {
					if found, err := run(box.lo); found || err != nil {
						return found, err
					}
				}
				if box.hi.Cmp(radius) == 0 && box.hi.Cmp(neg) != 0 {
					return run(box.hi)
				}
				return false, nil
			}
			step := s.Vars[i].mod
			if step == nil {
				step = one
			}
			for n := box.lo; n.Cmp(box.hi) <= 0; n = new(big.Int).Add(n, step) {
				if found, err := run(n); found || err != nil {
					return found, err
				}
			}
			return false, nil
		}
		if found, err := visit(0, false); found || err != nil {
			return err
		}
		floor := new(big.Int).Add(radius, one)
		radius = nil
		for _, v := range s.Vars {
			next := v.nextMagnitude(floor)
			if next != nil && (radius == nil || next.Cmp(radius) < 0) {
				radius = next
			}
		}
	}
	if b.ctx.Err() != nil {
		return errBudget
	}
	r.Status = "exhausted"
	return nil
}

func verify(s *spec, b *budget, raw []byte, r *result) error {
	r.Status = "invalid_witness"
	var fields map[string]json.RawMessage
	if err := decodeStrict(raw, &fields); err != nil {
		return err
	}
	var supplied map[string]json.RawMessage
	// A plain assignment and {"witness": {...}, "divisors": {...}} are
	// accepted. A variable named witness may appear in a plain assignment.
	if field := bytes.TrimSpace(fields["witness"]); len(field) > 0 && field[0] == '{' {
		if err := exactFields(raw, "witness", "divisors"); err != nil {
			return err
		}
		if fields["divisors"] != nil {
			if err := json.Unmarshal(fields["divisors"], &supplied); err != nil {
				return err
			}
		}
		// Unmarshal into a fresh map so envelope keys cannot become assignments.
		fields = nil
		if err := json.Unmarshal(field, &fields); err != nil {
			return err
		}
	}
	if len(fields) != len(s.Vars) {
		return fmt.Errorf("witness must assign exactly the declared variables")
	}
	values := make([]*big.Int, len(s.Vars))
	for i, v := range s.Vars {
		n, err := integer(fields[v.Name], s.MaxBits)
		if err != nil {
			return fmt.Errorf("witness %s: %w", v.Name, err)
		}
		values[i] = n
	}
	e := newEvaluation(s, b, values)
	e.supplied = map[string]*big.Int{}
	for key, raw := range supplied {
		n, errN := integer(json.RawMessage(key), s.MaxBits)
		d, errD := integer(raw, s.MaxBits)
		if errN != nil || errD != nil || n.String() != key || !properDivisor(n, d) {
			return fmt.Errorf("invalid supplied proper divisor for %q", key)
		}
		e.supplied[key] = d
	}
	r.Visited = 1
	ok, err := e.filters()
	if err != nil {
		return err
	}
	if !ok {
		return fmt.Errorf("witness fails a variable or symmetry constraint")
	}
	r.track(values)
	ok, err = e.goal(r)
	if err != nil {
		return err
	}
	if !ok {
		return fmt.Errorf("witness fails a guard or the requested predicate result")
	}
	for n := range e.supplied {
		if e.divisors[n] == "" {
			return fmt.Errorf("unused divisor for %s", n)
		}
	}
	r.found(e)
	return nil
}
