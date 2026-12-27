package main

import (
	"fmt"
	"math/big"
	"regexp"
	"slices"
)

type assignment struct {
	Tuple   []int `json:"tuple"`
	Residue int   `json:"residue"`
}

type searchSummary struct {
	MinModulus    int `json:"min_modulus"`
	MaxModulus    int `json:"max_modulus"`
	CheckedModuli int `json:"checked_moduli"`
	SkippedModuli int `json:"skipped_moduli"`
}

type obstructionResult struct {
	Modulus           int          `json:"modulus"`
	Variables         []string     `json:"variables"`
	Table             []assignment `json:"table"`
	Reached           []assignment `json:"reached"`
	Witness           *assignment  `json:"witness,omitempty"`
	CheckedModuli     *int         `json:"checked_moduli,omitempty"`
	SkippedModuli     *int         `json:"skipped_moduli,omitempty"`
	InertVariables    []string     `json:"inert_variables,omitempty"`
	domains           [][]int
	predicate         string
	targets           []int
	expr              expression
	intBridgeEligible bool
	inertSlots        []bool
	divisibleBy       [][]*big.Int
	notDivisibleBy    [][]*big.Int
}

var variableName = regexp.MustCompile(`^[a-zA-Z][a-zA-Z0-9_]{0,31}$`)

func checkObstruction(s *obstructionSpec) (report, error) {
	if s.Modulus <= 0 || s.MaxModulus <= 0 || len(s.Variables) == 0 {
		return report{}, invalid("obstruction needs positive modulus, positive max_modulus and nonempty variables")
	}
	if s.MaxAssignments != nil && *s.MaxAssignments <= 0 {
		return report{}, invalid("max_assignments must be positive")
	}
	if (s.Targets == nil) == (s.Predicate == nil) {
		return report{}, invalid("provide exactly one of targets and predicate")
	}
	p := predicate{Op: "in_set", Residues: s.Targets}
	if s.Predicate != nil {
		p = *s.Predicate
	}
	switch p.Op {
	case "in_set":
		if len(p.Residues) == 0 {
			return report{}, invalid("in_set needs at least one residue")
		}
	case "=", "!=":
		if len(p.Residues) != 1 {
			return report{}, invalid("%s needs exactly one residue", p.Op)
		}
	default:
		return report{}, invalid("predicate must be =, != or in_set")
	}

	if len(s.Variables) > maxVariables {
		return report{}, budget("variable count")
	}
	result := &obstructionResult{predicate: p.Op, expr: s.Expression}
	slots := make(map[string]int, len(s.Variables))
	for i, variable := range s.Variables {
		_, exists := slots[variable.Name]
		if !variableName.MatchString(variable.Name) || exists {
			return report{}, invalid("variable %d needs a unique identifier", i)
		}
		if variable.DivisibleBy != nil || variable.NotDivisibleBy != nil {
			return report{}, invalid("divisible_by and not_divisible_by are only supported in search_obstruction mode")
		}
		slots[variable.Name] = i
		result.Variables = append(result.Variables, variable.Name)
	}
	nodes := 0
	if err := bindExpression(&result.expr, slots, &nodes); err != nil {
		return report{}, err
	}
	if s.Modulus > s.MaxModulus || s.Modulus > maxTable {
		return report{}, budget("modulus exceeds max_modulus or table cap")
	}
	result.Modulus = int(s.Modulus)
	var err error
	result.targets, err = residueSet(p.Residues, s.Modulus)
	if err != nil {
		return report{}, err
	}

	limit := maxTable
	if s.MaxAssignments != nil && *s.MaxAssignments < int64(limit) {
		limit = int(*s.MaxAssignments)
	}
	limit = min(limit, maxEvaluationWork/nodes)
	count := 1
	for _, variable := range s.Variables {
		domain, err := residueSet(variable.Residues, s.Modulus)
		if err != nil {
			return report{}, err
		}
		size := len(domain)
		if domain == nil {
			size = result.Modulus
		}
		if size > 0 && count > limit/size {
			// A later explicitly empty domain makes the Cartesian product empty.
			count = limit + 1
		} else {
			count *= size
		}
		result.domains = append(result.domains, domain)
	}
	if count > limit {
		return report{}, budget("assignment count or expression evaluation work")
	}

	result.Table = make([]assignment, 0, count)
	result.Reached = make([]assignment, 0)
	first := make([]*assignment, result.Modulus)
	positions, tuple := make([]int, len(s.Variables)), make([]int, len(s.Variables))
	modulus := big.NewInt(s.Modulus)
	work := maxEvaluationWork
	for len(result.Table) < count {
		for i, pos := range positions {
			tuple[i] = pos
			if domain := result.domains[i]; domain != nil {
				tuple[i] = domain[pos]
			}
		}
		value, err := eval(result.expr, tuple, &work)
		if err != nil {
			return report{}, fmt.Errorf("tuple %v: %w", tuple, err)
		}
		r := int(value.Mod(value, modulus).Int64())
		result.Table = append(result.Table, assignment{slices.Clone(tuple), r})
		row := &result.Table[len(result.Table)-1]
		if first[r] == nil {
			first[r] = row
		}
		if result.Witness == nil && result.matches(r) {
			result.Witness = row
		}
		advance(positions, result.domains, result.Modulus)
	}
	for _, row := range first {
		if row != nil {
			result.Reached = append(result.Reached, *row)
		}
	}
	status := "obstructed"
	if result.Witness != nil {
		status = "reachable"
	}
	return report{Mode: s.Mode, Status: status, Obstruction: result}, nil
}

func searchObstruction(s *searchObstructionSpec) (report, error) {
	minMod := int64(2)
	if s.MinModulus != nil {
		minMod = *s.MinModulus
	}
	if minMod < 2 || s.MaxModulus < minMod || len(s.Variables) == 0 {
		return report{}, invalid("search_obstruction needs min_modulus >= 2, max_modulus >= min_modulus and nonempty variables")
	}
	if s.MaxAssignments != nil && *s.MaxAssignments <= 0 {
		return report{}, invalid("max_assignments must be positive")
	}
	if (s.Targets == nil) == (s.Predicate == nil) {
		return report{}, invalid("provide exactly one of targets and predicate")
	}
	p := predicate{Op: "in_set", Residues: s.Targets}
	if s.Predicate != nil {
		p = *s.Predicate
	}
	switch p.Op {
	case "in_set":
		if len(p.Residues) == 0 {
			return report{}, invalid("in_set needs at least one residue")
		}
	case "=", "!=":
		if len(p.Residues) != 1 {
			return report{}, invalid("%s needs exactly one residue", p.Op)
		}
	default:
		return report{}, invalid("predicate must be =, != or in_set")
	}
	for _, value := range p.Residues {
		if err := checkInteger(value, "residue"); err != nil {
			return report{}, err
		}
	}

	if len(s.Variables) > maxVariables {
		return report{}, budget("variable count")
	}
	slots := make(map[string]int, len(s.Variables))
	varNames := make([]string, 0, len(s.Variables))
	divBy := make([][]*big.Int, len(s.Variables))
	notDivBy := make([][]*big.Int, len(s.Variables))
	hasExplicitResidues := false
	for i, v := range s.Variables {
		_, exists := slots[v.Name]
		if !variableName.MatchString(v.Name) || exists {
			return report{}, invalid("variable %d needs a unique identifier", i)
		}
		if v.Residues != nil && (v.DivisibleBy != nil || v.NotDivisibleBy != nil) {
			return report{}, invalid("variable %q cannot combine residues with divisible_by or not_divisible_by", v.Name)
		}
		if v.Residues != nil {
			hasExplicitResidues = true
			for _, value := range v.Residues {
				if err := checkInteger(value, "residue"); err != nil {
					return report{}, err
				}
			}
		}
		if v.DivisibleBy != nil {
			if len(v.DivisibleBy) == 0 {
				return report{}, invalid("variable %q divisible_by must be nonempty", v.Name)
			}
			for _, d := range v.DivisibleBy {
				if d == nil {
					return report{}, invalid("divisible_by is required")
				}
				if d.Sign() <= 0 {
					return report{}, invalid("variable %q divisible_by must be positive", v.Name)
				}
				if err := checkInteger(d, "divisible_by"); err != nil {
					return report{}, err
				}
			}
			divBy[i] = v.DivisibleBy
		}
		if v.NotDivisibleBy != nil {
			if len(v.NotDivisibleBy) == 0 {
				return report{}, invalid("variable %q not_divisible_by must be nonempty", v.Name)
			}
			for _, d := range v.NotDivisibleBy {
				if d == nil {
					return report{}, invalid("not_divisible_by is required")
				}
				if d.Sign() <= 0 {
					return report{}, invalid("variable %q not_divisible_by must be positive", v.Name)
				}
				if err := checkInteger(d, "not_divisible_by"); err != nil {
					return report{}, err
				}
			}
			notDivBy[i] = v.NotDivisibleBy
		}
		slots[v.Name] = i
		varNames = append(varNames, v.Name)
	}
	expr := s.Expression
	nodes := 0
	if err := bindExpression(&expr, slots, &nodes); err != nil {
		return report{}, err
	}
	if s.MaxModulus > maxTable {
		return report{}, budget("max_modulus exceeds table cap")
	}

	limit := maxTable
	if s.MaxAssignments != nil && *s.MaxAssignments < int64(limit) {
		limit = int(*s.MaxAssignments)
	}
	limit = min(limit, maxEvaluationWork/nodes)

	work := maxEvaluationWork
	canEarlyExit := !hasDynamicDomainOp(expr)
	checkedModuli := 0
	skippedModuli := 0
	for m := minMod; m <= s.MaxModulus; m++ {
		domains := make([][]int, len(s.Variables))
		count := 1
		hasEmptyDomain := false
		for i, v := range s.Variables {
			var domain []int
			var exceeded bool
			var err error
			if v.Residues != nil {
				work -= len(v.Residues) + 1
				if work < 0 {
					return report{}, budget("domain preparation work")
				}
				domain, err = residueSet(v.Residues, m)
				if err != nil {
					return report{}, err
				}
			} else if v.DivisibleBy != nil || v.NotDivisibleBy != nil {
				domain, exceeded, err = divisibilityDomain(v.DivisibleBy, v.NotDivisibleBy, m, limit, &work)
				if err != nil {
					return report{}, err
				}
			}
			if exceeded {
				if !hasEmptyDomain {
					count = limit + 1
				}
				continue
			}
			size := len(domain)
			if domain == nil {
				size = int(m)
			}
			if size == 0 {
				hasEmptyDomain = true
				count = 0
			} else if !hasEmptyDomain {
				if count > limit/size {
					count = limit + 1
				} else {
					count *= size
				}
			}
			domains[i] = domain
		}
		if hasEmptyDomain {
			count = 0
		}
		if count > limit {
			skippedModuli++
			continue
		}
		checkedModuli++
		work -= len(p.Residues) + 1
		if work < 0 {
			return report{}, budget("target preparation work")
		}
		targets, err := residueSet(p.Residues, m)
		if err != nil {
			return report{}, err
		}
		candidate := &obstructionResult{
			Modulus:        int(m),
			Variables:      slices.Clone(varNames),
			Table:          make([]assignment, 0, min(count, 16)),
			Reached:        make([]assignment, 0),
			domains:        domains,
			predicate:      p.Op,
			targets:        targets,
			expr:           expr,
			divisibleBy:    divBy,
			notDivisibleBy: notDivBy,
		}
		positions, tuple := make([]int, len(s.Variables)), make([]int, len(s.Variables))
		bigMod := big.NewInt(m)
		reachable := false
		for idx := 0; idx < count; idx++ {
			for i, pos := range positions {
				tuple[i] = pos
				if domain := domains[i]; domain != nil {
					tuple[i] = domain[pos]
				}
			}
			value, err := eval(expr, tuple, &work)
			if err != nil {
				return report{}, fmt.Errorf("modulus %d tuple %v: %w", m, tuple, err)
			}
			r := int(value.Mod(value, bigMod).Int64())
			if candidate.matches(r) {
				reachable = true
				if canEarlyExit {
					break
				}
			}
			if !reachable {
				candidate.Table = append(candidate.Table, assignment{slices.Clone(tuple), r})
			}
			advance(positions, domains, candidate.Modulus)
		}
		if reachable {
			continue
		}
		first := make([]*assignment, candidate.Modulus)
		for i := range candidate.Table {
			row := &candidate.Table[i]
			if first[row.Residue] == nil {
				first[row.Residue] = row
			}
		}
		for _, row := range first {
			if row != nil {
				candidate.Reached = append(candidate.Reached, *row)
			}
		}
		checkedCopy, skippedCopy := checkedModuli, skippedModuli
		candidate.CheckedModuli = &checkedCopy
		candidate.SkippedModuli = &skippedCopy
		if !hasExplicitResidues && isPurePolynomial(expr) {
			inert := findStructurallyInert(expr, len(s.Variables), m, domains)
			candidate.inertSlots = inert
			for i, isInert := range inert {
				if isInert {
					candidate.InertVariables = append(candidate.InertVariables, varNames[i])
				}
			}
			candidate.intBridgeEligible = intBridgeWithinLeanBudget(m, domains, inert, divBy, notDivBy)
		}
		return report{Mode: s.Mode, Status: "obstructed", Obstruction: candidate}, nil
	}

	if checkedModuli == 0 && skippedModuli > 0 {
		return report{}, budget("all candidate moduli exceeded assignment limit")
	}
	return report{
		Mode:   s.Mode,
		Status: "exhausted",
		Search: &searchSummary{
			MinModulus:    int(minMod),
			MaxModulus:    int(s.MaxModulus),
			CheckedModuli: checkedModuli,
			SkippedModuli: skippedModuli,
		},
	}, nil
}

const (
	maxLeanDomainCheckWork = 20_000
	maxLeanGuardHypotheses = 64
)

func intBridgeWithinLeanBudget(modulus int64, domains [][]int, inert []bool, divBy, notDivBy [][]*big.Int) bool {
	totalGuards := 0
	for i := range domains {
		totalGuards += len(divBy[i]) + len(notDivBy[i])
		if totalGuards > maxLeanGuardHypotheses {
			return false
		}
	}
	for i, domain := range domains {
		if domain == nil {
			continue
		}
		if len(inert) == len(domains) && inert[i] {
			continue
		}
		if len(domain) > 0 && modulus > maxLeanDomainCheckWork/int64(len(domain)) {
			return false
		}
	}
	return true
}

func hasDynamicDomainOp(e expression) bool {
	switch e.Op {
	case "pow":
		if e.Args[1].Op != "const" {
			return true
		}
	case "mod":
		if e.Args[1].Op != "const" {
			return true
		}
	case "powmod":
		if e.Args[1].Op != "const" || e.Args[2].Op != "const" {
			return true
		}
	}
	for _, arg := range e.Args {
		if hasDynamicDomainOp(arg) {
			return true
		}
	}
	return false
}

func divisibilityDomain(divBy, notDivBy []*big.Int, modulus int64, limit int, work *int) ([]int, bool, error) {
	*work -= len(divBy) + len(notDivBy) + 1
	if *work < 0 {
		return nil, false, budget("domain preparation work")
	}
	bigM := big.NewInt(modulus)
	step := int64(1)
	for _, d := range divBy {
		g := new(big.Int).GCD(nil, nil, d, bigM).Int64()
		if g > 1 {
			step = int64(lcmInt(int(step), int(g)))
		}
	}
	var excl []int64
	for _, d := range notDivBy {
		if d.Cmp(bigM) <= 0 {
			dv := d.Int64()
			if modulus%dv == 0 {
				excl = append(excl, dv)
			}
		}
	}
	if step == 1 && len(excl) == 0 {
		return nil, false, nil
	}
	// Fast path when only divisible_by applies: exact size is modulus / step.
	if len(excl) == 0 {
		size := int(modulus / step)
		if size > limit {
			return nil, true, nil
		}
		*work -= size
		if *work < 0 {
			return nil, false, budget("domain preparation work")
		}
		kept := make([]int, 0, size)
		for r := int64(0); r < modulus; r += step {
			kept = append(kept, int(r))
		}
		return kept, false, nil
	}
	kept := make([]int, 0, min(int(modulus/step), limit+1))
	for r := int64(0); r < modulus; r += step {
		*work -= len(excl) + 1
		if *work < 0 {
			return nil, false, budget("domain preparation work")
		}
		ok := true
		for _, d := range excl {
			if r%d == 0 {
				ok = false
				break
			}
		}
		if ok {
			kept = append(kept, int(r))
			if len(kept) > limit {
				return nil, true, nil
			}
		}
	}
	if len(kept) == int(modulus) {
		return nil, false, nil
	}
	return kept, false, nil
}

func isPurePolynomial(e expression) bool {
	switch e.Op {
	case "const", "var":
		return true
	case "+", "-", "*":
		return isPurePolynomial(e.Args[0]) && isPurePolynomial(e.Args[1])
	case "pow":
		return isPurePolynomial(e.Args[0]) && e.Args[1].Op == "const" && e.Args[1].Value.Sign() >= 0
	default:
		return false
	}
}

func zmodVanishes(e expression, modulus int64) bool {
	bigM := big.NewInt(modulus)
	switch e.Op {
	case "const":
		return new(big.Int).Mod(e.Value, bigM).Sign() == 0
	case "var":
		return false
	case "+", "-":
		return zmodVanishes(e.Args[0], modulus) && zmodVanishes(e.Args[1], modulus)
	case "*":
		return zmodVanishes(e.Args[0], modulus) || zmodVanishes(e.Args[1], modulus)
	case "pow":
		if e.Args[1].Op != "const" || e.Args[1].Value.Sign() <= 0 {
			return false
		}
		if zmodVanishes(e.Args[0], modulus) {
			return true
		}
		// Handle (c * b)^k or (b * c)^k where m | c^k (e.g. (3*a)^3 mod 9).
		if e.Args[0].Op == "*" {
			exp := e.Args[1].Value
			if e.Args[0].Args[0].Op == "const" {
				if new(big.Int).Exp(e.Args[0].Args[0].Value, exp, bigM).Sign() == 0 {
					return true
				}
			}
			if e.Args[0].Args[1].Op == "const" {
				if new(big.Int).Exp(e.Args[0].Args[1].Value, exp, bigM).Sign() == 0 {
					return true
				}
			}
		}
		return false
	default:
		return false
	}
}

func findStructurallyInert(e expression, numVars int, modulus int64, domains [][]int) []bool {
	usedOutsideZero := make([]bool, numVars)
	var walk func(node expression)
	walk = func(node expression) {
		if zmodVanishes(node, modulus) {
			return
		}
		if node.Op == "var" {
			usedOutsideZero[node.slot] = true
			return
		}
		for _, arg := range node.Args {
			walk(arg)
		}
	}
	walk(e)
	inert := make([]bool, numVars)
	for i := 0; i < numVars; i++ {
		// Never drop an empty-domain variable since its empty domain establishes the contradiction.
		if !usedOutsideZero[i] && (domains[i] == nil || len(domains[i]) > 0) {
			inert[i] = true
		}
	}
	return inert
}

func (r *obstructionResult) matches(residue int) bool {
	_, inSet := slices.BinarySearch(r.targets, residue)
	return inSet != (r.predicate == "!=")
}

func residueSet(values []*big.Int, modulus int64) ([]int, error) {
	if values == nil {
		return nil, nil
	}
	indices := make([]int, 0, len(values))
	for _, value := range values {
		if err := checkInteger(value, "residue"); err != nil {
			return nil, err
		}
		indices = append(indices, canonical(value, modulus))
	}
	slices.Sort(indices)
	return slices.Compact(indices), nil
}

func advance(positions []int, domains [][]int, modulus int) {
	for i := len(positions) - 1; i >= 0; i-- {
		size := modulus
		if domains[i] != nil {
			size = len(domains[i])
		}
		positions[i]++
		if positions[i] < size {
			return
		}
		positions[i] = 0
	}
}

func bindExpression(e *expression, slots map[string]int, nodes *int) error {
	(*nodes)++
	if *nodes > maxExprNodes {
		return budget("expression node count")
	}
	switch e.Op {
	case "const":
		if e.Name != nil || e.Args != nil {
			return invalid("const accepts only value")
		}
		return checkInteger(e.Value, "expression value")
	case "var":
		if e.Name == nil || e.Value != nil || e.Args != nil {
			return invalid("var needs a declared name and no other operands")
		}
		slot, ok := slots[*e.Name]
		if !ok {
			return invalid("var needs a declared name and no other operands")
		}
		e.slot = slot
		return nil
	}
	arity := 2
	switch e.Op {
	case "+", "-", "*", "pow", "mod":
	case "powmod":
		arity = 3
	default:
		return invalid("unsupported expression operator %q", e.Op)
	}
	if len(e.Args) != arity || e.Value != nil || e.Name != nil {
		return invalid("%s needs exactly %d args", e.Op, arity)
	}
	for i := range e.Args {
		if err := bindExpression(&e.Args[i], slots, nodes); err != nil {
			return err
		}
	}
	// Constant domain errors are invalid even for an empty Cartesian product.
	switch e.Op {
	case "pow", "powmod":
		if e.Args[1].Op == "const" && e.Args[1].Value.Sign() < 0 {
			return invalid("power exponent must be nonnegative")
		}
	}
	if e.Op == "mod" || e.Op == "powmod" {
		m := e.Args[arity-1]
		if m.Op == "const" && m.Value.Sign() <= 0 {
			return invalid("modulus operand must be positive")
		}
	}
	return nil
}

func eval(e expression, tuple []int, work *int) (*big.Int, error) {
	(*work)--
	if *work < 0 {
		return nil, budget("expression evaluation work")
	}
	switch e.Op {
	case "const":
		return new(big.Int).Set(e.Value), nil
	case "var":
		return big.NewInt(int64(tuple[e.slot])), nil
	}
	left, err := eval(e.Args[0], tuple, work)
	if err != nil {
		return nil, err
	}
	right, err := eval(e.Args[1], tuple, work)
	if err != nil {
		return nil, err
	}
	switch e.Op {
	case "+":
		left.Add(left, right)
	case "-":
		left.Sub(left, right)
	case "*":
		left.Mul(left, right)
	case "mod":
		if right.Sign() <= 0 {
			return nil, invalid("modulus operand must be positive")
		}
		left.Mod(left, right)
	case "pow", "powmod":
		if right.Sign() < 0 {
			return nil, invalid("power exponent must be nonnegative")
		}
		var modulus *big.Int
		if e.Op == "powmod" {
			modulus, err = eval(e.Args[2], tuple, work)
			if err != nil {
				return nil, err
			}
			if modulus.Sign() <= 0 {
				return nil, invalid("modulus operand must be positive")
			}
		} else if left.BitLen() > 1 && (!right.IsInt64() || right.Int64() > maxIntegerBits/int64(left.BitLen()-1)) {
			return nil, budget("exact power integer size")
		}
		*work -= right.BitLen()
		if *work < 0 {
			return nil, budget("expression evaluation work")
		}
		left.Exp(left, right, modulus)
	}
	if left.BitLen() > maxIntegerBits {
		return nil, budget("expression intermediate integer size")
	}
	return left, nil
}
