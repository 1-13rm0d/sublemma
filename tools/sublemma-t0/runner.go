package main

import (
	"bytes"
	"context"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"syscall"
	"time"

	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
	"github.com/1-13rm0d/sublemma/tools/internal/toolindex"
)

// Never interpolate routing metadata into a command. Only supported native
// contracts with explicit inputs may start an installed executable.
type commands struct{ obstructionOnly bool }

// The native JSON report can contain a large assignment table. Keep only
// the leading mode/status fields for an obstruction request.
type reportPrefix []byte

func (p *reportPrefix) Write(data []byte) (int, error) {
	n := len(data)
	*p = append(*p, data[:min(n, 256-len(*p))]...)
	return n, nil
}

func (c commands) Run(ctx context.Context, t toolindex.ToolEntry, query string) (string, error) {
	name, spec, _ := strings.Cut(strings.TrimSpace(query), " ")
	if name != t.Name || strings.TrimSpace(spec) == "" {
		return "", errors.New("expected tool name followed by native input")
	}
	// Keep file arguments valid after changing the child's working directory.
	tmp, err := filepath.Abs(os.TempDir())
	if err != nil {
		return "", err
	}
	dir, err := os.MkdirTemp(tmp, "sublemma-t0-*")
	if err != nil {
		return "", err
	}
	defer os.RemoveAll(dir)
	proof := filepath.Join(dir, "proof.lean")
	input := filepath.Join(dir, "spec.json")
	var args []string
	switch t.Name {
	case "evolve-cex":
		params := strings.Fields(spec)
		keys := map[string][]string{"cap-set": {"dim", "target"}, "ramsey": {"n", "s", "t"}, "sidon": {"universe", "target"}}[params[0]]
		if t.Role != "falsifier" || keys == nil || len(params) != len(keys)+1 {
			return "", errors.New("invalid search objective or arguments")
		}
		args = []string{"search", "-mode", params[0], "-seed", "42", "-max-steps", "500000", "-out", filepath.Join(dir, "witness.json"), "-emit-lean", proof}
		for i, k := range keys {
			v := params[i+1]
			if strings.Trim(v, "0123456789") != "" {
				return "", errors.New("expected unsigned search parameter")
			}
			args = append(args, "-"+k, v)
		}
	case "spoof-opn-check", "rect-cover-screen", "abundance-tree-cert", "arith-witness", "chebyshev-theta-cert", "farkas-cert", "gf2-rabin-cert", "interval-horner-cert", "orbit-cert", "residue-cert", "finite-enum":
		if err := os.WriteFile(input, []byte(spec), 0600); err != nil {
			return "", err
		}
		args = []string{"-spec", input}
		if t.Name != "spoof-opn-check" && t.Name != "rect-cover-screen" {
			if t.Role != "certifier" {
				return "", errors.New("unexpected certifier role")
			}
			args = append(args, "-emit", proof)
		}
	default:
		return "", errors.New("no native input adapter")
	}
	cmd := exec.CommandContext(ctx, t.Name, args...)
	cmd.SysProcAttr = &syscall.SysProcAttr{Setpgid: true}
	cmd.Cancel = func() error {
		if cmd.Process == nil || cmd.Process.Pid <= 0 {
			return os.ErrProcessDone
		}
		err := syscall.Kill(-cmd.Process.Pid, syscall.SIGKILL)
		if errors.Is(err, syscall.ESRCH) {
			return os.ErrProcessDone
		}
		return err
	}
	cmd.Dir = dir
	cmd.Env = []string{"LC_ALL=C", "PATH=" + os.Getenv("PATH"), "TMPDIR=" + dir, "HOME=" + dir}
	cmd.WaitDelay = time.Second
	var report reportPrefix
	if c.obstructionOnly && name == "residue-cert" {
		cmd.Stdout = &report
	}
	if err := cmd.Run(); err != nil {
		return "", err
	}
	// A reachable target is a successful native search, but yields no
	// obstruction certificate. Standalone queries still get that witness.
	if bytes.HasPrefix(report, []byte("{\n  \"mode\": \"obstruction\",\n  \"status\": \"reachable\",")) {
		return "", errors.New("residue target is reachable")
	}
	data, _, err := safefile.ReadRegularBounded(proof, 2<<20, "Lean artifact")
	return string(data), err
}
