package main

import (
	"fmt"
	"math/big"
)

// Dual simplex with zero objective. Each dictionary row reads
// basic[i] + sum(table[i][j] * free[j]) = table[i][width].
// The first 2n variable IDs encode x = x+ - x-, followed by one slack
// per inequality. Only nonbasic columns need to be stored.
func (w *search) relax(s system) ([]big.Rat, *node, error) {
	width := 2 * s.n
	basic := make([]int, len(s.rows))
	free := make([]int, width)
	for j := range free {
		free[j] = j
	}
	table := make([][]big.Rat, len(s.rows))
	for i, r := range s.rows {
		basic[i] = width + i
		v := make([]big.Rat, width+1)
		for j, a := range r.a {
			v[j].SetInt(a)
			v[j+s.n].Neg(&v[j])
		}
		v[width].SetInt(r.b)
		table[i] = v
	}
	for {
		// Bland's rule on variable IDs for both choices prevents cycling.
		leave := -1
		for i, v := range table {
			if v[width].Sign() < 0 && (leave < 0 || basic[i] < basic[leave]) {
				leave = i
			}
		}
		if leave < 0 {
			x := make([]big.Rat, s.n)
			for i, id := range basic {
				if id < s.n {
					x[id].Add(&x[id], &table[i][width])
				} else if id < width {
					x[id-s.n].Sub(&x[id-s.n], &table[i][width])
				}
			}
			return x, nil, nil
		}
		v := table[leave]
		enter := -1
		for j, id := range free {
			if v[j].Sign() < 0 && (enter < 0 || id < free[enter]) {
				enter = j
			}
		}
		if enter < 0 {
			// Slack columns (including implicit basic columns) give the
			// combination of original rows. Nonnegative coefficients for
			// both x+ and x- force their opposite columns to vanish.
			k := make([]string, len(table))
			for i := range k {
				k[i] = "0"
			}
			if basic[leave] >= width {
				k[basic[leave]-width] = "1"
			}
			for j, id := range free {
				if id >= width {
					k[id-width] = v[j].RatString()
				}
			}
			return nil, &node{Kind: "farkas", Multipliers: k}, nil
		}
		w.cells -= len(table) * (width + 1)
		if w.cells < 0 {
			return nil, nil, fmt.Errorf("simplex pivot budget exhausted")
		}
		pivot := new(big.Rat).Set(&v[enter])
		v[enter].SetInt64(1)
		for j := range v {
			v[j].Quo(&v[j], pivot)
			if tooLarge(&v[j]) {
				return nil, nil, fmt.Errorf("simplex bit limit")
			}
		}
		for i, u := range table {
			if i == leave || u[enter].Sign() == 0 {
				continue
			}
			factor := new(big.Rat).Set(&u[enter])
			u[enter].SetInt64(0)
			var product big.Rat
			for j := range u {
				if v[j].Sign() == 0 {
					continue
				}
				u[j].Sub(&u[j], product.Mul(factor, &v[j]))
				if tooLarge(&u[j]) {
					return nil, nil, fmt.Errorf("simplex bit limit")
				}
			}
		}
		basic[leave], free[enter] = free[enter], basic[leave]
	}
}
