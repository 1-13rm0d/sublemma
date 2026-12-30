// Package leancore provides a test helper for kernel-checking pure Lean 4
// core (Init-only, zero-Mathlib) certificates when a `lean` binary is available
// via SUBLEMMA_LEAN_BIN, PATH, or repo-local build/lean-4.35.0-rc2/bin/lean (and
// failing closed when SUBLEMMA_REQUIRE_LEAN_CORE=1).
package leancore

import (
	"context"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"strings"
	"testing"
	"time"

	"github.com/1-13rm0d/sublemma/tools/internal/leanlex"
)

const (
	// RequireEnvVar forces Verify to fail closed if `lean` is unavailable.
	RequireEnvVar = "SUBLEMMA_REQUIRE_LEAN_CORE"
	// LeanBinEnvVar pins an explicit path to the `lean` binary (highest precedence
	// when Check is called with an empty leanBin argument).
	LeanBinEnvVar = "SUBLEMMA_LEAN_BIN"
	defaultLimit  = 60 * time.Second
	maxWalkDepth  = 64
	maxGitFileLen = 4096
)

var localLeanRelPath = func() string {
	name := "lean"
	if runtime.GOOS == "windows" {
		name = "lean.exe"
	}
	return filepath.Join("build", "lean-4.35.0-rc2", "bin", name)
}()

// Check source even when the caller doesn't request an axiom report.
// A policy violation is never evidence of a failed Lean proof.
func checkSource(source string) error {
	return checkTokens(source, leanlex.Lex(source))
}

func checkTokens(source string, tokens []leanlex.Token) error {
	option := false
	for _, tok := range tokens {
		switch tok.Kind {
		case leanlex.TokenLineComment, leanlex.TokenBlockComment:
			continue
		case leanlex.TokenInterpString:
			option = false
			lit := source[tok.Start:tok.End]
			// Leave unclosed strings to Lean so syntax errors count as rejections.
			if holes, ok := leanlex.InterpHoleTokens(lit); ok {
				if err := checkTokens(lit, holes); err != nil {
					return err
				}
			}
		case leanlex.TokenIdent:
			parts := leanlex.SplitIdentSegments(source[tok.Start:tok.End])
			for _, part := range parts {
				switch part {
				case "native_decide", "implemented_by", "extern":
					return fmt.Errorf("lean source contains forbidden identifier %q", part)
				case "warningAsError":
					if option {
						return errors.New("lean source overrides warningAsError")
					}
				}
			}
			option = parts[len(parts)-1] == "set_option"
		default:
			option = false
		}
	}
	return nil
}

const diagnosticTag = `(\([^)\n]+\)|\[[^\]\n]+\])?`

var (
	leanError    = regexp.MustCompile(`(?m)^(.*:[0-9]+:[0-9]+: )?error` + diagnosticTag + `:\s*\S`)
	sorryWarning = regexp.MustCompile("^(.*:[0-9]+:[0-9]+: )?warning" + diagnosticTag + ": declaration uses ('sorry'|`sorry`)$")
	axiomReport  = regexp.MustCompile("^('.+'|`.+`) depends on axioms: (.*)$")
)

func checkDiagnostics(filename, output string) error {
	for line := range strings.SplitSeq(output, "\n") {
		line = strings.TrimSpace(line)
		if sorryWarning.MatchString(line) {
			return &KernelRejectionError{Filename: filename, Output: output, Token: "sorry"}
		}
		report := axiomReport.FindStringSubmatch(line)
		if report == nil {
			continue
		}
		list := report[2]
		if !strings.HasPrefix(list, "[") || !strings.HasSuffix(list, "]") {
			return fmt.Errorf("malformed lean axiom report: %s", line)
		}
		for name := range strings.SplitSeq(list[1:len(list)-1], ",") {
			name = strings.TrimSpace(name)
			switch name {
			case "propext", "Classical.choice", "Quot.sound":
			case "":
				return fmt.Errorf("malformed lean axiom report: %s", line)
			default:
				return &KernelRejectionError{Filename: filename, Output: output, Token: name}
			}
		}
	}
	return nil
}

// KernelRejectionError indicates that Lean ran to completion and rejected the
// input (exit status 1 with an error diagnostic, or forbidden
// axiom/sorry output), as opposed to a timeout, cancellation, signal crash,
// non-1 exit status, or exec/I/O failure.
type KernelRejectionError struct {
	Filename string
	Output   string
	Token    string
	Err      error
}

func (e *KernelRejectionError) Error() string {
	if e.Token != "" {
		return fmt.Sprintf("lean output for %s contains forbidden token %q:\n%s", e.Filename, e.Token, e.Output)
	}
	return fmt.Sprintf("lean kernel check failed for %s: %v\n%s", e.Filename, e.Err, e.Output)
}

func (e *KernelRejectionError) Unwrap() error {
	return e.Err
}

func isExecutableRegularFile(path string) bool {
	info, err := os.Lstat(path)
	if err != nil || !info.Mode().IsRegular() {
		return false
	}
	if runtime.GOOS == "windows" {
		return true
	}
	return info.Mode().Perm()&0o111 != 0
}

func readBoundedRegularText(path string) (string, bool) {
	info, err := os.Lstat(path)
	if err != nil || !info.Mode().IsRegular() || info.Size() > maxGitFileLen {
		return "", false
	}
	f, err := os.Open(path)
	if err != nil {
		return "", false
	}
	defer f.Close()
	data, err := io.ReadAll(io.LimitReader(f, maxGitFileLen+1))
	if err != nil || len(data) > maxGitFileLen {
		return "", false
	}
	return string(data), true
}

func trimSingleEOL(s string) string {
	return strings.TrimSuffix(strings.TrimSuffix(s, "\n"), "\r")
}

func resolveWorktreeCommonRoot(worktreeRoot string) string {
	dotGit := filepath.Join(worktreeRoot, ".git")
	text, ok := readBoundedRegularText(dotGit)
	if !ok {
		return ""
	}
	line := trimSingleEOL(text)
	if !strings.HasPrefix(line, "gitdir:") {
		return ""
	}
	gitDir := strings.TrimLeft(strings.TrimPrefix(line, "gitdir:"), " \t")
	if gitDir == "" || strings.ContainsAny(gitDir, "\r\n\x00") {
		return ""
	}
	if !filepath.IsAbs(gitDir) {
		gitDir = filepath.Join(worktreeRoot, gitDir)
	}
	gitDir = filepath.Clean(gitDir)
	commonText, ok := readBoundedRegularText(filepath.Join(gitDir, "commondir"))
	if !ok {
		return ""
	}
	commonRel := trimSingleEOL(commonText)
	if commonRel == "" || strings.ContainsAny(commonRel, "\r\n\x00") {
		return ""
	}
	commonDir := commonRel
	if !filepath.IsAbs(commonDir) {
		commonDir = filepath.Join(gitDir, commonDir)
	}
	commonDir = filepath.Clean(commonDir)
	if filepath.Base(commonDir) != ".git" {
		return ""
	}
	return filepath.Dir(commonDir)
}

func findRepoLocalLean(cwd string) string {
	if strings.TrimSpace(cwd) == "" {
		return ""
	}
	dir := filepath.Clean(cwd)
	for depth := 0; depth < maxWalkDepth; depth++ {
		dotGit := filepath.Join(dir, ".git")
		if info, err := os.Lstat(dotGit); err == nil {
			candidate := filepath.Join(dir, localLeanRelPath)
			if isExecutableRegularFile(candidate) {
				return candidate
			}
			if info.Mode().IsRegular() {
				if commonRoot := resolveWorktreeCommonRoot(dir); commonRoot != "" && commonRoot != dir {
					commonCandidate := filepath.Join(commonRoot, localLeanRelPath)
					if isExecutableRegularFile(commonCandidate) {
						return commonCandidate
					}
				}
			}
			return ""
		}
		parent := filepath.Dir(dir)
		if parent == dir {
			return ""
		}
		dir = parent
	}
	return ""
}

func resolveLeanBin(explicit, cwd string) (string, error) {
	if explicit != "" {
		return explicit, nil
	}
	if envBin := strings.TrimSpace(os.Getenv(LeanBinEnvVar)); envBin != "" {
		if !filepath.IsAbs(envBin) {
			if cwd != "" {
				envBin = filepath.Join(cwd, envBin)
			}
			if abs, err := filepath.Abs(envBin); err == nil {
				envBin = abs
			}
		}
		if !isExecutableRegularFile(envBin) {
			return "", fmt.Errorf("%s=%q is not an executable regular file", LeanBinEnvVar, envBin)
		}
		return envBin, nil
	}
	if found, err := exec.LookPath("lean"); err == nil {
		return found, nil
	}
	if local := findRepoLocalLean(cwd); local != "" {
		return local, nil
	}
	if os.Getenv(RequireEnvVar) == "1" {
		return "", fmt.Errorf("%s=1 but lean binary not found via %s, PATH, or repo-local %s", RequireEnvVar, LeanBinEnvVar, localLeanRelPath)
	}
	return "", nil
}

// Check writes source to a temporary .lean file in an isolated temp directory,
// invokes `lean -DwarningAsError=true <file>` (failing closed on `sorry`,
// compiler warnings, or forbidden axiom markers in Lean output), and returns
// whether Lean executed plus any error. When leanBin is empty, Check resolves
// Lean in order: SUBLEMMA_LEAN_BIN, PATH, and repo-local
// build/lean-4.35.0-rc2/bin/lean (including the main worktree common-dir root).
// Returns (false, nil) when `lean` is unavailable and SUBLEMMA_REQUIRE_LEAN_CORE
// is not set to "1".
func Check(ctx context.Context, leanBin, filename, source string) (ran bool, err error) {
	return check(ctx, leanBin, filename, source, nil)
}

// CheckWithOutput runs Check and also returns successful Lean diagnostics.
func CheckWithOutput(ctx context.Context, leanBin, filename, source string) (string, bool, error) {
	var output string
	ran, err := check(ctx, leanBin, filename, source, &output)
	return output, ran, err
}

func check(ctx context.Context, leanBin, filename, source string, output *string) (bool, error) {
	if strings.TrimSpace(filename) == "" || filepath.Base(filename) != filename || !strings.HasSuffix(filename, ".lean") {
		return false, fmt.Errorf("invalid lean filename %q: must be a bare *.lean name", filename)
	}
	if err := checkSource(source); err != nil {
		return false, err
	}
	cwd, _ := os.Getwd()
	bin, err := resolveLeanBin(leanBin, cwd)
	if err != nil {
		return false, err
	}
	if bin == "" {
		return false, nil
	}
	dir, err := os.MkdirTemp("", "sublemma-leancore-*")
	if err != nil {
		return false, fmt.Errorf("create temp dir: %w", err)
	}
	defer os.RemoveAll(dir)

	target := filepath.Join(dir, filename)
	if err := os.WriteFile(target, []byte(source), 0o600); err != nil {
		return false, fmt.Errorf("write %s: %w", filename, err)
	}

	if _, hasDeadline := ctx.Deadline(); !hasDeadline {
		var cancel context.CancelFunc
		ctx, cancel = context.WithTimeout(ctx, defaultLimit)
		defer cancel()
	}

	cmd := exec.CommandContext(ctx, bin, "-DwarningAsError=true", target)
	cmd.Dir = dir
	out, runErr := cmd.CombinedOutput()
	outStr := string(out)
	if runErr != nil {
		if errors.Is(ctx.Err(), context.DeadlineExceeded) {
			return true, fmt.Errorf("lean kernel check timed out for %s: %w\n%s", filename, ctx.Err(), outStr)
		}
		if errors.Is(ctx.Err(), context.Canceled) {
			return true, fmt.Errorf("lean kernel check canceled for %s: %w\n%s", filename, ctx.Err(), outStr)
		}
		var exitErr *exec.ExitError
		if errors.As(runErr, &exitErr) && exitErr.ExitCode() == 1 && leanError.MatchString(outStr) {
			return true, &KernelRejectionError{Filename: filename, Output: outStr, Err: runErr}
		}
		return true, fmt.Errorf("lean kernel check failed for %s: %w\n%s", filename, runErr, outStr)
	}
	if err := checkDiagnostics(filename, outStr); err != nil {
		return true, err
	}
	if output != nil {
		*output = outStr
	}
	return true, nil
}

// Verify kernel-checks a pure Lean 4 core source string inside a Go test.
// When `lean` is unavailable (via SUBLEMMA_LEAN_BIN, PATH, or repo-local
// build/lean-4.35.0-rc2/bin/lean) and SUBLEMMA_REQUIRE_LEAN_CORE != "1", it logs a
// skip-notice and returns without failing the test; when
// SUBLEMMA_REQUIRE_LEAN_CORE=1, a missing `lean` binary fails the test.
func Verify(t testing.TB, filename, source string) {
	t.Helper()
	ran, err := Check(context.Background(), "", filename, source)
	if err != nil {
		t.Fatalf("leancore.Verify(%s): %v", filename, err)
	}
	if !ran {
		t.Logf("leancore.Verify(%s): lean not found via %s, PATH, or repo-local %s; skipping local kernel check", filename, LeanBinEnvVar, localLeanRelPath)
	}
}
