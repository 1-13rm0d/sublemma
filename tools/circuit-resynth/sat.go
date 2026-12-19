package main

import (
	"bufio"
	"bytes"
	"context"
	"errors"
	"fmt"
	"io"
	"os/exec"
	"strconv"
	"strings"
)

var errCNFStorageLimit = errors.New("CNF storage limit reached")

const maxCNFEntries = 4 << 20

// cnfBuilder accumulates a DIMACS CNF formula with bounded storage.
type cnfBuilder struct {
	vars    int
	clauses int
	data    []int
	err     error
}

func (f *cnfBuilder) newVar() int {
	f.vars++
	return f.vars
}

func (f *cnfBuilder) add(lits ...int) {
	if f.err != nil {
		return
	}
	if len(f.data)+len(lits)+1 > maxCNFEntries {
		f.err = errCNFStorageLimit
		return
	}
	f.data = append(f.data, lits...)
	f.data = append(f.data, 0)
	f.clauses++
}

func (f *cnfBuilder) choice(n int) []int {
	xs := make([]int, n)
	for i := range xs {
		xs[i] = f.newVar()
	}
	// At least one.
	f.add(xs...)
	// Pairwise at most one (small fan-in domains).
	for i := 0; i < n; i++ {
		for j := i + 1; j < n; j++ {
			f.add(-xs[i], -xs[j])
		}
	}
	return xs
}

func (f *cnfBuilder) writeDIMACS(w io.Writer) error {
	bw := bufio.NewWriter(w)
	if _, err := fmt.Fprintf(bw, "p cnf %d %d\n", f.vars, f.clauses); err != nil {
		return err
	}
	var buf [32]byte
	for _, lit := range f.data {
		b := strconv.AppendInt(buf[:0], int64(lit), 10)
		if lit == 0 {
			b = append(b, '\n')
		} else {
			b = append(b, ' ')
		}
		if _, err := bw.Write(b); err != nil {
			return err
		}
	}
	return bw.Flush()
}

func (f *cnfBuilder) validateModel(model []int8) error {
	if len(model) <= f.vars {
		return fmt.Errorf("solver model length %d <= vars %d", len(model), f.vars)
	}
	sat := false
	for _, lit := range f.data {
		if lit == 0 {
			if !sat {
				return errors.New("solver model violates CNF clause")
			}
			sat = false
			continue
		}
		if sat {
			continue
		}
		v := lit
		want := int8(1)
		if v < 0 {
			v = -v
			want = -1
		}
		if model[v] == want {
			sat = true
		}
	}
	return nil
}

// SolveFunc decides a CNF formula under ctx, returning (model, sat, err).
type SolveFunc func(ctx context.Context, f *cnfBuilder) ([]int8, bool, error)

// cadicalSolver invokes an external CaDiCaL binary bounded by ctx.
func cadicalSolver(solverPath string) SolveFunc {
	return func(ctx context.Context, f *cnfBuilder) ([]int8, bool, error) {
		if err := ctx.Err(); err != nil {
			return nil, false, err
		}
		var cnfBuf bytes.Buffer
		if err := f.writeDIMACS(&cnfBuf); err != nil {
			return nil, false, err
		}
		cmd := exec.CommandContext(ctx, solverPath, "-q", "--no-binary")
		cmd.Stdin = &cnfBuf
		var stdout, stderr bytes.Buffer
		cmd.Stdout = &stdout
		cmd.Stderr = &stderr
		err := cmd.Run()
		if ctx.Err() != nil {
			return nil, false, ctx.Err()
		}
		exitCode := 0
		if err != nil {
			var ee *exec.ExitError
			if errors.As(err, &ee) {
				exitCode = ee.ExitCode()
			} else {
				return nil, false, err
			}
		}
		status := ""
		model := make([]int8, f.vars+1)
		sc := bufio.NewScanner(&stdout)
		sc.Buffer(make([]byte, 0, 64*1024), 8*1024*1024)
		for sc.Scan() {
			line := strings.TrimSpace(sc.Text())
			if strings.HasPrefix(line, "s ") {
				status = strings.TrimSpace(strings.TrimPrefix(line, "s "))
			} else if strings.HasPrefix(line, "v ") {
				for _, tok := range strings.Fields(line[2:]) {
					lit, convErr := strconv.Atoi(tok)
					if convErr != nil || lit == 0 {
						continue
					}
					v := lit
					val := int8(1)
					if v < 0 {
						v = -v
						val = -1
					}
					if v <= f.vars {
						model[v] = val
					}
				}
			}
		}
		if err := sc.Err(); err != nil {
			return nil, false, fmt.Errorf("read solver stdout: %w", err)
		}
		if status == "SATISFIABLE" && exitCode == 10 {
			return model, true, nil
		}
		if status == "UNSATISFIABLE" && exitCode == 20 {
			return nil, false, nil
		}
		return nil, false, fmt.Errorf("unexpected solver result: exit=%d status=%q", exitCode, status)
	}
}
