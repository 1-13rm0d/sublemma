package main

import (
	"fmt"
	"slices"
	"sort"
)

type step struct {
	Kind   string `json:"kind"`
	Clause []int  `json:"clause"`
	Pivot  *int   `json:"pivot,omitempty"`
}
type spec struct {
	Clauses    [][]int `json:"clauses"`
	Steps      []step  `json:"steps"`
	Allow      bool    `json:"allow_extensions"`
	Extensions []int   `json:"extension_vars,omitzero"`
}

func variable(l int) int {
	if l < 0 {
		return -l
	}
	return l
}

func clean(c []int) bool {
	if len(c) > 128 {
		return false
	}
	seen := map[int]bool{}
	for _, l := range c {
		if l == 0 || l < -4096 || l > 4096 || seen[l] || seen[-l] {
			return false
		}
		seen[l] = true
	}
	sort.Ints(c)
	return true
}

type database struct {
	clauses [][]int
	budget  int
}

func (db *database) rup(c []int) bool {
	// falseLit contains the literals falsified by assumptions or propagation.
	var falseLit [8193]bool
	for _, l := range c {
		falseLit[4096+l] = true
	}
	for {
		changed := false
	scan:
		for _, d := range db.clauses {
			db.budget -= 1 + len(d)
			if db.budget < 0 {
				return false
			}
			unit := 0
			for _, l := range d {
				if falseLit[4096-l] {
					continue scan
				}
				if !falseLit[4096+l] {
					if unit != 0 {
						continue scan
					}
					unit = l
				}
			}
			if unit == 0 {
				return true
			}
			falseLit[4096-unit] = true
			changed = true
		}
		if !changed {
			return false
		}
	}
}

func (db *database) rat(c []int, p int) bool {
	if !slices.Contains(c, p) {
		return false
	}
resolve:
	for _, d := range db.clauses {
		db.budget -= 1 + len(d)
		if db.budget < 0 {
			return false
		}
		if !slices.Contains(d, -p) {
			continue
		}
		// Both parents passed clean, so D cannot also contain p.
		seen := map[int]bool{}
		var r []int
		for _, parent := range [][]int{c, d} {
			for _, l := range parent {
				if l == p || l == -p || seen[l] {
					continue
				}
				if seen[-l] {
					continue resolve
				}
				seen[l] = true
				r = append(r, l)
			}
		}
		if !db.rup(r) {
			return false
		}
	}
	return true
}

func verify(s spec) (map[string]any, error) {
	if len(s.Clauses) > 4096 || len(s.Steps) > 4096 || len(s.Extensions) > 4096 {
		return nil, fmt.Errorf("size limit exceeded")
	}
	base, decl, used := map[int]bool{}, map[int]bool{}, map[int]bool{}
	db := database{s.Clauses, 20000000}
	for _, c := range db.clauses {
		if !clean(c) {
			return nil, fmt.Errorf("invalid initial clause")
		}
		for _, l := range c {
			base[variable(l)] = true
		}
	}
	for _, v := range s.Extensions {
		if !s.Allow || v < 1 || v > 4096 || base[v] || decl[v] {
			return nil, fmt.Errorf("invalid extension declaration")
		}
		decl[v] = true
	}
	rup, rat, ext, del := 0, 0, 0, 0
	empty := false
	for i, st := range s.Steps {
		c := st.Clause
		bad := fmt.Errorf("step %d: invalid %s or work limit exceeded", i, st.Kind)
		if !clean(c) || (st.Kind == "rat") != (st.Pivot != nil) {
			return nil, bad
		}
		if st.Kind == "del" {
			j := slices.IndexFunc(db.clauses, func(d []int) bool { db.budget -= 1 + len(d); return slices.Equal(c, d) })
			if j < 0 || db.budget < 0 {
				return nil, bad
			}
			db.clauses = slices.Delete(db.clauses, j, j+1)
			del++
			continue
		}
		hasExt := false
		for _, l := range c {
			v := variable(l)
			if !base[v] {
				if !s.Allow || len(decl) > 0 && !decl[v] {
					return nil, fmt.Errorf("step %d: forbidden extension %d", i, v)
				}
				used[v] = true
				hasExt = true
			}
		}
		switch st.Kind {
		case "rup":
			if !db.rup(c) {
				return nil, bad
			}
			rup++
			empty = empty || len(c) == 0
		case "rat":
			if !db.rat(c, *st.Pivot) {
				return nil, bad
			}
			rat++
			if hasExt {
				ext++
			}
		default:
			return nil, bad
		}
		db.clauses = append(db.clauses, c)
	}
	if !empty || len(decl) > 0 && len(decl) != len(used) {
		return nil, fmt.Errorf("missing derived empty clause or unused declaration")
	}
	vars := []int{}
	for v := range used {
		vars = append(vars, v)
	}
	sort.Ints(vars)
	class := "pure_rup"
	if rat > 0 {
		class = "rat_no_extensions"
	}
	if len(vars) > 0 {
		class = "rat_with_extensions"
	}
	return map[string]any{"rup_steps": rup, "rat_steps": rat, "rat_extension_steps": ext, "del_steps": del, "extension_vars_used": vars, "proof_class": class}, nil
}
