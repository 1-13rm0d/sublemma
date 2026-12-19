// Command rup-hints reconstructs deterministic unit-propagation (RUP) hint
// indices from an explicitly ordered original clause database and a
// chronological list of learned clauses, independently re-verifies every step,
// and emits a Lean 4 replay certificate proving the exact learned-clause trace
// length (#496).
package main

import (
	"bufio"
	"bytes"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
)

var leanIdentRE = regexp.MustCompile(`^[A-Za-z][A-Za-z0-9_]*$`)

var leanReservedKeywords = map[string]bool{
	"abbrev": true, "admit": true, "attribute": true, "axiom": true, "by": true,
	"calc": true, "class": true, "def": true, "deriving": true, "do": true,
	"else": true, "end": true, "example": true, "export": true, "extends": true,
	"false": true, "for": true, "from": true, "fun": true, "have": true,
	"hiding": true, "if": true, "import": true, "in": true, "inductive": true,
	"infix": true, "infixl": true, "infixr": true, "init_quot": true, "instance": true,
	"lemma": true, "let": true, "local": true, "macro": true, "match": true,
	"mutual": true, "namespace": true, "noncomputable": true, "notation": true, "opaque": true,
	"open": true, "partial": true, "postfix": true, "prefix": true, "prelude": true,
	"private": true, "Prop": true, "protected": true, "renaming": true, "return": true,
	"scoped": true, "section": true, "set_option": true, "show": true, "sorry": true,
	"Sort": true, "structure": true, "syntax": true, "then": true, "theorem": true,
	"true": true, "Type": true, "universe": true, "variable": true, "where": true,
	"while": true, "with": true, "elab": true,
}

func isValidLeanNamespace(ns string) bool {
	return leanIdentRE.MatchString(ns) && !leanReservedKeywords[ns]
}

// ReconstructedStep is one verified learned clause and its ordered hint indices.
type ReconstructedStep struct {
	Index  int   `json:"index"`  // clause index in base ++ learned (0-based by default)
	Clause []int `json:"clause"` // DIMACS signed literals ([] = empty conflict clause)
	Hints  []int `json:"hints"`  // ordered unit-propagation clause indices ending in conflict
}

// ReplaySummary reports native verification separately from Lean kernel checking.
type ReplaySummary struct {
	NativeVerified bool   `json:"native_verified"`
	KernelChecked  bool   `json:"kernel_checked"`
	BaseCount      int    `json:"base_count"`
	LearnedCount   int    `json:"learned_count"`
	HintCount      int    `json:"hint_count"`
	LeanEmitted    bool   `json:"lean_emitted"`
	Error          string `json:"error,omitempty"`
}

// TraceInput is the optional JSON input format combining ordered base and learned clauses.
type TraceInput struct {
	Base    [][]int `json:"base"`
	Learned [][]int `json:"learned"`
}

// ParseDIMACSClauses parses DIMACS CNF or DRUP-style clause lines (each clause
// terminated by 0; comment lines starting with 'c', 'p', or 'd' are skipped/rejected).
func ParseDIMACSClauses(r io.Reader, allowEmptyClause bool) ([][]int, error) {
	var clauses [][]int
	var cur []int
	scanner := bufio.NewScanner(r)
	scanner.Buffer(make([]byte, 0, 64*1024), 8*1024*1024)
	lineNo := 0
	for scanner.Scan() {
		lineNo++
		line := strings.TrimSpace(scanner.Text())
		if line == "" || strings.HasPrefix(line, "c") || strings.HasPrefix(line, "p ") || line == "p" {
			continue
		}
		if strings.HasPrefix(line, "d ") {
			return nil, fmt.Errorf("line %d: deletion lines are not supported in chronological learned input", lineNo)
		}
		for _, tok := range strings.Fields(line) {
			v, err := strconv.Atoi(tok)
			if err != nil {
				return nil, fmt.Errorf("line %d: invalid literal %q: %w", lineNo, tok, err)
			}
			if v == 0 {
				if len(cur) == 0 && !allowEmptyClause {
					return nil, fmt.Errorf("line %d: empty clause not allowed in base database", lineNo)
				}
				cl := make([]int, len(cur))
				copy(cl, cur)
				clauses = append(clauses, cl)
				cur = cur[:0]
			} else {
				cur = append(cur, v)
			}
		}
	}
	if err := scanner.Err(); err != nil {
		return nil, err
	}
	if len(cur) > 0 {
		return nil, fmt.Errorf("unterminated clause missing trailing 0: %v", cur)
	}
	return clauses, nil
}

func cloneClause(c []int) []int {
	if len(c) == 0 {
		return []int{}
	}
	out := make([]int, len(c))
	copy(out, c)
	return out
}

// ReconstructRUPHints independently verifies each learned clause by unit
// propagation over base ++ learned[:i], trims hints to the minimal topological
// dependency chain ending in a conflict clause, and requires a terminal empty
// clause. Clause indices are 0-based (base: 0..len(base)-1, learned: len(base)..).
func ReconstructRUPHints(base, learned [][]int) ([]ReconstructedStep, error) {
	if len(base) == 0 {
		return nil, errors.New("base clause database must not be empty")
	}
	for i, c := range base {
		if len(c) == 0 {
			return nil, fmt.Errorf("base clause %d is empty", i)
		}
		for _, lit := range c {
			if lit == 0 {
				return nil, fmt.Errorf("base clause %d contains literal 0", i)
			}
		}
	}
	if len(learned) == 0 {
		return nil, errors.New("learned clause trace must not be empty")
	}
	if len(learned[len(learned)-1]) != 0 {
		return nil, errors.New("learned trace must end with an empty clause []")
	}

	db := make([][]int, 0, len(base)+len(learned))
	for _, c := range base {
		db = append(db, cloneClause(c))
	}

	steps := make([]ReconstructedStep, 0, len(learned))
	for sIdx, rawClause := range learned {
		if len(rawClause) == 0 && sIdx != len(learned)-1 {
			return nil, fmt.Errorf("learned step %d: non-terminal empty clause [] is only permitted as the final step", sIdx)
		}
		for _, lit := range rawClause {
			if lit == 0 {
				return nil, fmt.Errorf("learned step %d contains literal 0", sIdx)
			}
		}
		hints, err := deriveRUPHints(db, rawClause)
		if err != nil {
			if len(rawClause) == 0 {
				return nil, fmt.Errorf("learned step %d: empty clause before unit conflict: %w", sIdx, err)
			}
			return nil, fmt.Errorf("learned step %d (%v): %w", sIdx, rawClause, err)
		}
		if err := VerifyRUPHints(db, rawClause, hints); err != nil {
			return nil, fmt.Errorf("internal hint verification failed at step %d: %w", sIdx, err)
		}
		steps = append(steps, ReconstructedStep{
			Index:  len(base) + sIdx,
			Clause: cloneClause(rawClause),
			Hints:  hints,
		})
		db = append(db, cloneClause(rawClause))
	}
	return steps, nil
}

func deriveRUPHints(db [][]int, clause []int) ([]int, error) {
	// assigned maps variable (>0) -> +1 (true) or -1 (false).
	assigned := map[int]int{}
	// reason maps assigned variable -> clause index that propagated it (-1 for assumed ¬clause).
	reason := map[int]int{}
	// propOrder records (clauseIdx, propagatedVar) in chronological propagation order.
	type propEntry struct {
		clauseIdx int
		lit       int
	}
	var propOrder []propEntry

	setLit := func(lit int, rClause int) bool {
		v := lit
		val := 1
		if v < 0 {
			v = -v
			val = -1
		}
		if cur, ok := assigned[v]; ok {
			return cur == val
		}
		assigned[v] = val
		reason[v] = rClause
		if rClause >= 0 {
			propOrder = append(propOrder, propEntry{clauseIdx: rClause, lit: lit})
		}
		return true
	}
	litVal := func(lit int) int {
		v := lit
		sign := 1
		if v < 0 {
			v = -v
			sign = -1
		}
		cur, ok := assigned[v]
		if !ok {
			return 0
		}
		return cur * sign
	}

	// Assume negation of every literal in the learned clause.
	for _, lit := range clause {
		if !setLit(-lit, -1) {
			// Tautological clause (contains both l and -l): no conflict chain needed, reject as non-RUP.
			return nil, errors.New("tautological learned clause has no unit-propagation conflict")
		}
	}

	conflictIdx := -1
	for {
		progress := false
		for ci, c := range db {
			sat := false
			unassignedCount := 0
			unitLit := 0
			for _, lit := range c {
				v := litVal(lit)
				if v > 0 {
					sat = true
					break
				}
				if v == 0 {
					if unassignedCount == 0 || unitLit != lit {
						unassignedCount++
						unitLit = lit
					}
				}
			}
			if sat {
				continue
			}
			if unassignedCount == 0 {
				conflictIdx = ci
				break
			}
			if unassignedCount == 1 {
				if !setLit(unitLit, ci) {
					conflictIdx = ci
					break
				}
				progress = true
			}
		}
		if conflictIdx >= 0 || !progress {
			break
		}
	}

	if conflictIdx < 0 {
		return nil, errors.New("no unit-propagation conflict (missing or corrupted dependency)")
	}

	// Backward dependency closure from conflictIdx to keep only needed hints in propagation order.
	neededClause := map[int]bool{conflictIdx: true}
	queue := []int{conflictIdx}
	for len(queue) > 0 {
		ci := queue[0]
		queue = queue[1:]
		for _, lit := range db[ci] {
			v := lit
			if v < 0 {
				v = -v
			}
			if r, ok := reason[v]; ok && r >= 0 && !neededClause[r] {
				neededClause[r] = true
				queue = append(queue, r)
			}
		}
	}

	hints := make([]int, 0, len(neededClause))
	for _, p := range propOrder {
		if neededClause[p.clauseIdx] && p.clauseIdx != conflictIdx {
			hints = append(hints, p.clauseIdx)
		}
	}
	hints = append(hints, conflictIdx)
	return hints, nil
}

// VerifyRUPHints independently checks that replaying hints in exact order
// against db derives a conflict under ¬clause.
func VerifyRUPHints(db [][]int, clause []int, hints []int) error {
	if len(hints) == 0 {
		return errors.New("empty hint list")
	}
	assigned := map[int]int{}
	litVal := func(lit int) int {
		v := lit
		sign := 1
		if v < 0 {
			v = -v
			sign = -1
		}
		return assigned[v] * sign
	}
	setLit := func(lit int) {
		v := lit
		val := 1
		if v < 0 {
			v = -v
			val = -1
		}
		assigned[v] = val
	}
	for _, lit := range clause {
		if litVal(-lit) < 0 {
			return errors.New("tautological clause")
		}
		setLit(-lit)
	}
	for pos, ci := range hints {
		if ci < 0 || ci >= len(db) {
			return fmt.Errorf("hint[%d]=%d out of range [0,%d)", pos, ci, len(db))
		}
		unassigned := 0
		unitLit := 0
		for _, lit := range db[ci] {
			v := litVal(lit)
			if v > 0 {
				return fmt.Errorf("hint[%d]=%d is already satisfied", pos, ci)
			}
			if v == 0 {
				if unassigned == 0 || unitLit != lit {
					unassigned++
					unitLit = lit
				}
			}
		}
		if unassigned == 0 {
			if pos != len(hints)-1 {
				return fmt.Errorf("conflict reached early at hint[%d]=%d", pos, ci)
			}
			return nil
		}
		if unassigned > 1 {
			return fmt.Errorf("hint[%d]=%d is not unit (%d unassigned literals)", pos, ci, unassigned)
		}
		setLit(unitLit)
	}
	return errors.New("hints ended without reaching conflict")
}

func formatIntList(xs []int) string {
	if len(xs) == 0 {
		return "[]"
	}
	var b strings.Builder
	b.WriteByte('[')
	for i, x := range xs {
		if i > 0 {
			b.WriteString(", ")
		}
		b.WriteString(strconv.Itoa(x))
	}
	b.WriteByte(']')
	return b.String()
}

// EmitLeanCertificate formats the verified base clauses, learned clauses, and
// reconstructed 0-indexed hint chains as a Lean 4 replay module proving the
// exact learned-clause trace length (counting the terminal empty clause,
// excluding base clauses).
func EmitLeanCertificate(base [][]int, steps []ReconstructedStep, ns string) (string, error) {
	if !isValidLeanNamespace(ns) {
		return "", fmt.Errorf("invalid Lean namespace %q", ns)
	}
	if len(steps) == 0 || len(steps[len(steps)-1].Clause) != 0 {
		return "", errors.New("cannot emit Lean certificate without verified terminal empty clause")
	}
	var b strings.Builder
	fmt.Fprintf(&b, "namespace %s\n\n", ns)
	b.WriteString("def baseClauses : List (List Int) := [\n")
	for i, c := range base {
		comma := ","
		if i == len(base)-1 {
			comma = ""
		}
		fmt.Fprintf(&b, "  %s%s\n", formatIntList(c), comma)
	}
	b.WriteString("]\n\n")
	b.WriteString("def learnedSteps : List (List Int × List Nat) := [\n")
	for i, st := range steps {
		comma := ","
		if i == len(steps)-1 {
			comma = ""
		}
		fmt.Fprintf(&b, "  (%s, %s)%s\n", formatIntList(st.Clause), formatIntList(st.Hints), comma)
	}
	b.WriteString("]\n\n")
	b.WriteString("def litAssigned (assigned : List Int) (lit : Int) : Int :=\n")
	b.WriteString("  if assigned.contains lit then 1\n")
	b.WriteString("  else if assigned.contains (-lit) then -1\n")
	b.WriteString("  else 0\n\n")
	b.WriteString("def assumeNegClause : List Int → List Int → Option (List Int)\n")
	b.WriteString("  | [], assigned => some assigned\n")
	b.WriteString("  | lit :: rest, assigned =>\n")
	b.WriteString("    if lit == 0 then none\n")
	b.WriteString("    else if assigned.contains lit then none\n")
	b.WriteString("    else if assigned.contains (-lit) then assumeNegClause rest assigned\n")
	b.WriteString("    else assumeNegClause rest ((-lit) :: assigned)\n\n")
	b.WriteString("def inspectClause (assigned : List Int) (cl : List Int) : Bool × List Int :=\n")
	b.WriteString("  cl.foldl (fun (sat, un) lit =>\n")
	b.WriteString("    if sat then (true, un)\n")
	b.WriteString("    else\n")
	b.WriteString("      let v := litAssigned assigned lit\n")
	b.WriteString("      if v == 1 then (true, un)\n")
	b.WriteString("      else if v == -1 then (false, un)\n")
	b.WriteString("      else if un.contains lit then (false, un)\n")
	b.WriteString("      else (false, lit :: un)\n")
	b.WriteString("  ) (false, [])\n\n")
	b.WriteString("def replayHints (db : List (List Int)) : List Int → List Nat → Bool\n")
	b.WriteString("  | _, [] => false\n")
	b.WriteString("  | assigned, idx :: rest =>\n")
	b.WriteString("    match db[idx]? with\n")
	b.WriteString("    | none => false\n")
	b.WriteString("    | some cl =>\n")
	b.WriteString("      let (sat, un) := inspectClause assigned cl\n")
	b.WriteString("      if sat then false\n")
	b.WriteString("      else match un with\n")
	b.WriteString("      | [] => rest.isEmpty\n")
	b.WriteString("      | [u] => replayHints db (u :: assigned) rest\n")
	b.WriteString("      | _ => false\n\n")
	b.WriteString("def replayStep (db : List (List Int)) (step : List Int × List Nat) : Bool :=\n")
	b.WriteString("  match assumeNegClause step.1 [] with\n")
	b.WriteString("  | none => false\n")
	b.WriteString("  | some assigned => replayHints db assigned step.2\n\n")
	b.WriteString("def replayTraceAux (db : List (List Int)) : List (List Int × List Nat) → Bool\n")
	b.WriteString("  | [] => false\n")
	b.WriteString("  | [last] => last.1.isEmpty && replayStep db last\n")
	b.WriteString("  | step :: rest =>\n")
	b.WriteString("    !step.1.isEmpty && replayStep db step && replayTraceAux (db ++ [step.1]) rest\n\n")
	b.WriteString("def replayTrace (base : List (List Int)) (steps : List (List Int × List Nat)) : Bool :=\n")
	b.WriteString("  replayTraceAux base steps\n\n")
	fmt.Fprintf(&b, "theorem base_count : baseClauses.length = %d := rfl\n", len(base))
	fmt.Fprintf(&b, "theorem learned_length : learnedSteps.length = %d := rfl\n", len(steps))
	fmt.Fprintf(&b, "theorem terminal_empty : learnedSteps.getLast? = some ([], %s) := rfl\n", formatIntList(steps[len(steps)-1].Hints))
	b.WriteString("theorem replay_ok : replayTrace baseClauses learnedSteps = true := by decide\n\n")
	fmt.Fprintf(&b, "end %s\n", ns)
	return b.String(), nil
}

type stagedFile struct {
	tmp  string
	dest string
}

func (s *stagedFile) Commit() error {
	if err := os.Rename(s.tmp, s.dest); err != nil {
		_ = os.Remove(s.tmp)
		return err
	}
	return nil
}

func (s *stagedFile) Abort() {
	_ = os.Remove(s.tmp)
}

func stageFileAtomic(path string, data []byte) (*stagedFile, error) {
	if fi, err := os.Stat(path); err == nil && fi.IsDir() {
		return nil, fmt.Errorf("%s is a directory", path)
	}
	dir := filepath.Dir(path)
	f, err := os.CreateTemp(dir, "."+filepath.Base(path)+".tmp-*")
	if err != nil {
		return nil, err
	}
	tmp := f.Name()
	cleanup := func() { _ = os.Remove(tmp) }
	if err := f.Chmod(0o600); err != nil {
		_ = f.Close()
		cleanup()
		return nil, err
	}
	if _, err := f.Write(data); err != nil {
		_ = f.Close()
		cleanup()
		return nil, err
	}
	if err := f.Close(); err != nil {
		cleanup()
		return nil, err
	}
	return &stagedFile{tmp: tmp, dest: path}, nil
}

func writeFileAtomic(path string, data []byte) error {
	st, err := stageFileAtomic(path, data)
	if err != nil {
		return err
	}
	return st.Commit()
}

func run(args []string, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("rup-hints", flag.ContinueOnError)
	fs.SetOutput(stderr)
	var (
		cnfPath    string
		learnPath  string
		specPath   string
		leanOut    string
		statusJSON string
		ns         string
	)
	fs.StringVar(&cnfPath, "cnf", "", "ordered DIMACS CNF base clause database")
	fs.StringVar(&learnPath, "learned", "", "chronological learned clauses (DIMACS 0-terminated lines)")
	fs.StringVar(&specPath, "spec", "", "combined JSON trace input {base: [[...]], learned: [[...]]}")
	fs.StringVar(&leanOut, "lean-out", "", "optional path to write Lean 4 replay certificate (only written on verified success)")
	fs.StringVar(&statusJSON, "status-json", "", "optional path to write native-vs-kernel JSON status summary")
	fs.StringVar(&ns, "namespace", "RUPReplay", "Lean namespace for emitted certificate")
	if err := fs.Parse(args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return 0
		}
		return 2
	}
	if !isValidLeanNamespace(ns) {
		fmt.Fprintf(stderr, "rup-hints: invalid -namespace %q\n", ns)
		return 2
	}
	if leanOut != "" && statusJSON != "" && pathsCollide(leanOut, statusJSON) {
		fmt.Fprintf(stderr, "rup-hints: -lean-out and -status-json must not refer to the same path (%q)\n", leanOut)
		return 2
	}

	var base, learned [][]int
	switch {
	case specPath != "" && cnfPath == "" && learnPath == "":
		raw, err := os.ReadFile(specPath)
		if err != nil {
			fmt.Fprintf(stderr, "rup-hints: %v\n", err)
			return 1
		}
		var ti TraceInput
		if err := json.Unmarshal(raw, &ti); err != nil {
			fmt.Fprintf(stderr, "rup-hints: parse spec: %v\n", err)
			return 1
		}
		base, learned = ti.Base, ti.Learned
	case specPath == "" && cnfPath != "" && learnPath != "":
		cf, err := os.Open(cnfPath)
		if err != nil {
			fmt.Fprintf(stderr, "rup-hints: %v\n", err)
			return 1
		}
		base, err = ParseDIMACSClauses(cf, false)
		_ = cf.Close()
		if err != nil {
			fmt.Fprintf(stderr, "rup-hints: parse cnf: %v\n", err)
			return 1
		}
		lf, err := os.Open(learnPath)
		if err != nil {
			fmt.Fprintf(stderr, "rup-hints: %v\n", err)
			return 1
		}
		learned, err = ParseDIMACSClauses(lf, true)
		_ = lf.Close()
		if err != nil {
			fmt.Fprintf(stderr, "rup-hints: parse learned: %v\n", err)
			return 1
		}
	default:
		fmt.Fprintln(stderr, "usage: rup-hints (-spec trace.json | -cnf base.cnf -learned learned.drup) [-lean-out out.lean] [-status-json status.json] [-namespace RUPReplay]")
		return 2
	}

	writeStatus := func(s ReplaySummary) error {
		if statusJSON == "" {
			return nil
		}
		raw, err := json.MarshalIndent(s, "", "  ")
		if err != nil {
			return err
		}
		raw = append(raw, '\n')
		return writeFileAtomic(statusJSON, raw)
	}

	steps, err := ReconstructRUPHints(base, learned)
	if err != nil {
		// Emit ZERO Lean bytes on failed validation.
		if sErr := writeStatus(ReplaySummary{
			NativeVerified: false,
			KernelChecked:  false,
			BaseCount:      len(base),
			LearnedCount:   len(learned),
			LeanEmitted:    false,
			Error:          err.Error(),
		}); sErr != nil {
			fmt.Fprintf(stderr, "rup-hints: write status %s: %v\n", statusJSON, sErr)
		}
		fmt.Fprintf(stderr, "rup-hints: verification failed: %v\n", err)
		return 1
	}

	leanSrc, err := EmitLeanCertificate(base, steps, ns)
	if err != nil {
		if sErr := writeStatus(ReplaySummary{
			NativeVerified: false,
			KernelChecked:  false,
			BaseCount:      len(base),
			LearnedCount:   len(learned),
			LeanEmitted:    false,
			Error:          err.Error(),
		}); sErr != nil {
			fmt.Fprintf(stderr, "rup-hints: write status %s: %v\n", statusJSON, sErr)
		}
		fmt.Fprintf(stderr, "rup-hints: emit failed: %v\n", err)
		return 1
	}

	hintCount := 0
	for _, st := range steps {
		hintCount += len(st.Hints)
	}
	var statusStage *stagedFile
	if statusJSON != "" {
		raw, err := json.MarshalIndent(ReplaySummary{
			NativeVerified: true,
			KernelChecked:  false,
			BaseCount:      len(base),
			LearnedCount:   len(steps),
			HintCount:      hintCount,
			LeanEmitted:    true,
		}, "", "  ")
		if err != nil {
			fmt.Fprintf(stderr, "rup-hints: marshal status: %v\n", err)
			return 1
		}
		raw = append(raw, '\n')
		statusStage, err = stageFileAtomic(statusJSON, raw)
		if err != nil {
			fmt.Fprintf(stderr, "rup-hints: write status %s: %v\n", statusJSON, err)
			return 1
		}
	}
	var leanBackup string
	if leanOut != "" {
		leanStage, err := stageFileAtomic(leanOut, []byte(leanSrc))
		if err != nil {
			if statusStage != nil {
				statusStage.Abort()
			}
			if sErr := writeStatus(ReplaySummary{
				NativeVerified: true,
				KernelChecked:  false,
				BaseCount:      len(base),
				LearnedCount:   len(steps),
				HintCount:      hintCount,
				LeanEmitted:    false,
				Error:          err.Error(),
			}); sErr != nil {
				fmt.Fprintf(stderr, "rup-hints: write status %s: %v\n", statusJSON, sErr)
			}
			fmt.Fprintf(stderr, "rup-hints: write %s: %v\n", leanOut, err)
			return 1
		}
		if statusStage != nil {
			if _, statErr := os.Stat(leanOut); statErr == nil {
				if bf, bErr := os.CreateTemp(filepath.Dir(leanOut), "."+filepath.Base(leanOut)+".bak-*"); bErr == nil {
					leanBackup = bf.Name()
					_ = bf.Close()
					if rErr := os.Rename(leanOut, leanBackup); rErr != nil {
						_ = os.Remove(leanBackup)
						leanBackup = ""
					}
				}
			}
		}
		if err := leanStage.Commit(); err != nil {
			if leanBackup != "" {
				_ = os.Rename(leanBackup, leanOut)
			}
			if statusStage != nil {
				statusStage.Abort()
			}
			if sErr := writeStatus(ReplaySummary{
				NativeVerified: true,
				KernelChecked:  false,
				BaseCount:      len(base),
				LearnedCount:   len(steps),
				HintCount:      hintCount,
				LeanEmitted:    false,
				Error:          err.Error(),
			}); sErr != nil {
				fmt.Fprintf(stderr, "rup-hints: write status %s: %v\n", statusJSON, sErr)
			}
			fmt.Fprintf(stderr, "rup-hints: write %s: %v\n", leanOut, err)
			return 1
		}
	} else {
		var buf bytes.Buffer
		buf.WriteString(leanSrc)
		if _, err := stdout.Write(buf.Bytes()); err != nil {
			if statusStage != nil {
				statusStage.Abort()
			}
			if sErr := writeStatus(ReplaySummary{
				NativeVerified: true,
				KernelChecked:  false,
				BaseCount:      len(base),
				LearnedCount:   len(steps),
				HintCount:      hintCount,
				LeanEmitted:    false,
				Error:          err.Error(),
			}); sErr != nil {
				fmt.Fprintf(stderr, "rup-hints: write status %s: %v\n", statusJSON, sErr)
			}
			fmt.Fprintf(stderr, "rup-hints: stdout: %v\n", err)
			return 1
		}
	}
	if statusStage != nil {
		if err := statusStage.Commit(); err != nil {
			if leanOut != "" {
				if leanBackup != "" {
					_ = os.Rename(leanBackup, leanOut)
				} else {
					_ = os.Remove(leanOut)
				}
			}
			fmt.Fprintf(stderr, "rup-hints: write status %s: %v\n", statusJSON, err)
			return 1
		}
	}
	if leanBackup != "" {
		_ = os.Remove(leanBackup)
	}
	return 0
}

func canonicalOutputPath(p string) string {
	abs, err := filepath.Abs(p)
	if err != nil {
		return filepath.Clean(p)
	}
	if resolved, err := filepath.EvalSymlinks(abs); err == nil {
		return resolved
	}
	if dir, err := filepath.EvalSymlinks(filepath.Dir(abs)); err == nil {
		return filepath.Join(dir, filepath.Base(abs))
	}
	return abs
}

func pathsCollide(a, b string) bool {
	if canonicalOutputPath(a) == canonicalOutputPath(b) {
		return true
	}
	if fiA, errA := os.Stat(a); errA == nil {
		if fiB, errB := os.Stat(b); errB == nil && os.SameFile(fiA, fiB) {
			return true
		}
	}
	return false
}

func main() {
	os.Exit(run(os.Args[1:], os.Stdout, os.Stderr))
}
