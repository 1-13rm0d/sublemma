package main

import (
	"bufio"
	"bytes"
	"context"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"strconv"
	"strings"
)

func (f *formula) writeDIMACS(ctx context.Context, dst io.Writer) error {
	w := bufio.NewWriterSize(dst, 64<<10)
	if _, err := fmt.Fprintf(w, "p cnf %d %d\n", f.vars, f.clauses); err != nil {
		return err
	}
	var tmp [32]byte
	for i, lit := range f.data {
		if i%65536 == 0 {
			if err := ctx.Err(); err != nil {
				return err
			}
		}
		b := strconv.AppendInt(tmp[:0], int64(lit), 10)
		if lit == 0 {
			b = append(b, '\n')
		} else {
			b = append(b, ' ')
		}
		if _, err := w.Write(b); err != nil {
			return err
		}
	}
	return w.Flush()
}

func readAnswer(out io.Reader, exit, vars int) ([]int8, bool, error) {
	var model []int8
	status := ""
	terminated := false
	s := bufio.NewScanner(out)
	// Some solvers write the complete DIMACS model onto a single line.
	s.Buffer(make([]byte, 4096), 16+12*(vars+1))
	for s.Scan() {
		line := strings.Fields(s.Text())
		if len(line) == 0 || line[0] == "c" {
			continue
		}
		switch line[0] {
		case "s":
			if status != "" || len(line) != 2 {
				return nil, false, fmt.Errorf("ambiguous solver status")
			}
			status = line[1]
		case "v":
			if status != "SATISFIABLE" || terminated {
				return nil, false, fmt.Errorf("unexpected solver model")
			}
			if model == nil {
				model = make([]int8, vars+1)
			}
			for i, token := range line[1:] {
				v, err := strconv.Atoi(token)
				if err != nil || v < -vars || v > vars {
					return nil, false, fmt.Errorf("invalid model literal %q", token)
				}
				if v == 0 {
					if i != len(line)-2 {
						return nil, false, fmt.Errorf("unexpected data after model terminator")
					}
					terminated = true
					break
				}
				value := int8(1)
				if v < 0 {
					v, value = -v, -1
				}
				if prev := model[v]; prev != 0 && prev != value {
					return nil, false, fmt.Errorf("contradictory model literal %d", v)
				}
				model[v] = value
			}
		default:
			return nil, false, fmt.Errorf("unexpected solver output %q", line[0])
		}
	}
	if err := s.Err(); err != nil {
		return nil, false, err
	}
	switch {
	case exit == 10 && status == "SATISFIABLE" && terminated:
		return model, true, nil
	case exit == 20 && status == "UNSATISFIABLE":
		return nil, false, nil
	default:
		return nil, false, fmt.Errorf("inconclusive solver exit %d, status %q", exit, status)
	}
}

// Continue draining a noisy solver while bounding host memory. Truncation
// leaves the result unknown, since a conflicting status could follow.
type solverOutput struct {
	buf       bytes.Buffer
	limit     int
	truncated bool
}

func (w *solverOutput) Write(p []byte) (int, error) {
	n := min(len(p), w.limit-w.buf.Len())
	w.buf.Write(p[:n])
	w.truncated = w.truncated || n < len(p)
	return len(p), nil
}

// A solver wrapper may exit while a descendant still owns an output pipe.
// Wait for actual EOF on both streams before trusting even an exit-20 result.
// An ordinary exec.Cmd writer plus WaitDelay can discard trailing output
// while returning just the expected nonzero exit status.
func runSolver(ctx context.Context, cmd *exec.Cmd, out, stderr *solverOutput) (int, error) {
	stdoutR, stdoutW, err := os.Pipe()
	if err != nil {
		return 0, err
	}
	defer stdoutR.Close()
	defer stdoutW.Close()
	stderrR, stderrW, err := os.Pipe()
	if err != nil {
		return 0, err
	}
	defer stderrR.Close()
	defer stderrW.Close()
	cmd.Stdout, cmd.Stderr = stdoutW, stderrW
	if err := cmd.Start(); err != nil {
		return 0, err
	}
	stdoutW.Close()
	stderrW.Close()
	stop := context.AfterFunc(ctx, func() {
		stdoutR.Close()
		stderrR.Close()
	})
	defer stop()

	done := make(chan error, 2)
	drain := func(dst io.Writer, src *os.File) {
		_, err := io.Copy(dst, src)
		done <- err
	}
	go drain(out, stdoutR)
	go drain(stderr, stderrR)
	waitErr := cmd.Wait()
	first, second := <-done, <-done
	if err := ctx.Err(); err != nil {
		return 0, err
	}
	if err := errors.Join(first, second); err != nil {
		return 0, fmt.Errorf("incomplete solver output: %w", err)
	}
	if out.truncated || stderr.truncated {
		return 0, fmt.Errorf("solver output exceeded capture limit")
	}
	if waitErr != nil {
		var exit *exec.ExitError
		if errors.As(waitErr, &exit) {
			return exit.ExitCode(), nil
		}
		return 0, waitErr
	}
	return 0, nil
}

type proofCapture struct {
	cnfPath   string
	tracePath string
}

func (p *proofCapture) Close() {
	if p == nil {
		return
	}
	if p.cnfPath != "" {
		os.Remove(p.cnfPath)
		p.cnfPath = ""
	}
	if p.tracePath != "" {
		os.Remove(p.tracePath)
		p.tracePath = ""
	}
}

func cadical(executable string) solveFunc {
	return cadicalWithProof(executable, nil)
}

func cadicalWithProof(executable string, capture *proofCapture) solveFunc {
	return func(ctx context.Context, f *formula) ([]int8, bool, error) {
		capture.Close()
		file, err := os.CreateTemp("", "sublemma-circuit-synth-*.cnf")
		if err != nil {
			return nil, false, err
		}
		cnfPath := file.Name()
		keep := false
		defer func() {
			if !keep {
				os.Remove(cnfPath)
			}
		}()
		writeErr := f.writeDIMACS(ctx, file)
		closeErr := file.Close()
		if writeErr != nil {
			return nil, false, writeErr
		}
		if closeErr != nil {
			return nil, false, closeErr
		}
		var tracePath string
		args := []string{"-q", cnfPath}
		if capture != nil {
			tf, err := os.CreateTemp("", "sublemma-circuit-synth-*.lrat")
			if err != nil {
				return nil, false, err
			}
			tracePath = tf.Name()
			if err := tf.Close(); err != nil {
				os.Remove(tracePath)
				return nil, false, err
			}
			defer func() {
				if !keep {
					os.Remove(tracePath)
				}
			}()
			args = []string{"-q", "--no-binary", "--lrat", cnfPath, tracePath}
		}
		cmd := exec.CommandContext(ctx, executable, args...)
		out := solverOutput{limit: 65536 + 16*f.vars}
		stderr := solverOutput{limit: 65536}
		code, err := runSolver(ctx, cmd, &out, &stderr)
		if err != nil {
			return nil, false, err
		}
		m, ok, err := readAnswer(&out.buf, code, f.vars)
		if err != nil && stderr.buf.Len() > 0 {
			err = fmt.Errorf("%w: %s", err, strings.TrimSpace(stderr.buf.String()))
		}
		if err != nil {
			return nil, false, err
		}
		if !ok && capture != nil {
			info, statErr := os.Lstat(tracePath)
			if statErr != nil || !info.Mode().IsRegular() || info.Size() == 0 {
				return nil, false, fmt.Errorf("solver reported UNSATISFIABLE without writing an LRAT proof")
			}
			capture.cnfPath = cnfPath
			capture.tracePath = tracePath
			keep = true
		}
		return m, ok, nil
	}
}
