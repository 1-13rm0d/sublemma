package main

import (
	"errors"
	"fmt"
	"math/big"
)

type result struct {
	Mode          string      `json:"mode"`
	Status        string      `json:"status"`
	Decisions     int         `json:"decisions"`
	Error         string      `json:"error,omitempty"`
	OuterSize     int         `json:"domain_size,omitempty"`
	InnerSize     int         `json:"witness_domain_size,omitempty"`
	Count         *int        `json:"count,omitempty"`
	ExpectedCount *int64      `json:"expected_count,omitempty"`
	Truncated     bool        `json:"truncated,omitempty"`
	Blocks        [][]int     `json:"blocks,omitempty"`
	RowChoices    []rowChoice `json:"row_choices,omitempty"`

	counterexample int
	witnesses      []int
	satisfying     []int
	shown          int
}

type budget struct{ limit, used int }

func (b *budget) take() error { return b.spend(1) }

func (b *budget) spend(cost int) error {
	if cost > b.limit-b.used {
		return errBudget
	}
	b.used += cost
	return nil
}

func product(domains []domain, limit int) int {
	size := 1
	for _, d := range domains {
		if size > limit/d.length {
			return limit + 1
		}
		size *= d.length
	}
	return size
}

// decode uses the last variable as the least significant digit.
func decode(domains []domain, index int, values []value) {
	for i := len(domains) - 1; i >= 0; i-- {
		d := domains[i]
		digit := index % d.length
		index /= d.length
		switch d.Kind {
		case "bool":
			values[i] = value{b: digit == 1}
		case "icc":
			values[i] = value{n: big.NewInt(*d.Lo + int64(digit))}
		case "set":
			values[i] = value{n: big.NewInt(d.Values[digit])}
		default:
			values[i] = value{n: big.NewInt(int64(digit))}
		}
	}
}

func tuple(domains []domain, index int) []value {
	row := make([]value, len(domains))
	decode(domains, index, row)
	return row
}

func execute(s *spec, fullCount bool) *result {
	r := &result{Mode: s.Mode}
	b := &budget{limit: s.MaxDecisions}
	var err error
	if s.design != nil {
		err = s.design.run(r, b, s.MaxBits)
	} else if s.rowChoices != nil {
		err = s.rowChoices.run(r, b, s.MaxBits)
	} else {
		err = enumerate(s, r, b, fullCount)
	}
	r.Decisions = b.used
	switch {
	case errors.Is(err, errBudget):
		r.Status, r.Error = "budget_exceeded", err.Error()
	case err != nil:
		r.Status, r.Error = "error", err.Error()
	}
	if err != nil {
		r.witnesses, r.satisfying, r.Blocks = nil, nil, nil
		r.RowChoices = nil
	}
	return r
}

func enumerate(s *spec, r *result, b *budget, fullCount bool) error {
	outer := product(s.outer, b.limit)
	inner := product(s.inner, b.limit)
	if outer > b.limit/inner {
		return errBudget
	}
	if s.predicate.exceedsLiteralBudget(s.MaxBits) {
		return errBudget
	}
	for _, table := range s.Tables {
		for _, n := range table {
			if n.BitLen() > s.MaxBits {
				return errBudget
			}
		}
	}
	r.OuterSize = outer
	if s.Mode == "forall_exists" {
		r.InnerSize = inner
	}
	// Each domain is ordered numerically. The endpoints bound every magnitude.
	for _, domains := range [][]domain{s.outer, s.inner} {
		for _, d := range domains {
			for _, index := range []int{0, d.length - 1} {
				row := tuple([]domain{d}, index)
				if _, err := checkBits(row[0], s.MaxBits); err != nil {
					return err
				}
			}
		}
	}
	env := make([]value, len(s.outer)+len(s.inner))
	showLimit := 1000
	if s.MaxWitnesses != nil {
		showLimit = *s.MaxWitnesses
	}
	count := 0
	for a := 0; a < outer; a++ {
		decode(s.outer, a, env)
		witness := -1
		for j := 0; j < inner; j++ {
			decode(s.inner, j, env[len(s.outer):])
			if err := b.take(); err != nil {
				return err
			}
			matches, err := s.predicate.eval(env, s.MaxBits)
			if err != nil {
				return fmt.Errorf("predicate at outer index %d, inner index %d: %w", a, j, err)
			}
			if matches.b {
				witness = j
				break
			}
		}
		switch s.Mode {
		case "count":
			if witness >= 0 {
				if fullCount || count < showLimit {
					r.satisfying = append(r.satisfying, a)
				}
				count++
			}
		case "forall_check", "forall_exists":
			if witness < 0 {
				r.counterexample = a
				r.witnesses = nil
				r.Status = "counterexample"
				return nil
			}
			if s.Mode == "forall_exists" {
				r.witnesses = append(r.witnesses, witness)
			}
		}
	}
	r.Status = "proved"
	if s.Mode == "count" {
		r.shown = min(showLimit, count)
		r.Truncated = r.shown != count
		r.Count, r.ExpectedCount = &count, s.ExpectedCount
		if s.ExpectedCount == nil {
			r.Status = "counted"
		} else if *s.ExpectedCount != int64(count) {
			r.Status = "mismatch"
		}
	}
	return nil
}
