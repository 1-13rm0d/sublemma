package leancore

import (
	"context"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

func TestCheckRejectsInvalidFilename(t *testing.T) {
	for _, bad := range []string{"", "../evil.lean", "sub/a.lean", "a.txt"} {
		if _, err := Check(context.Background(), "", bad, ""); err == nil {
			t.Fatalf("expected error for invalid filename %q", bad)
		}
	}
}

func TestCheckRequireEnvFailsClosedWhenMissing(t *testing.T) {
	t.Chdir(t.TempDir())
	t.Setenv(LeanBinEnvVar, "")
	t.Setenv("PATH", t.TempDir())
	t.Setenv(RequireEnvVar, "1")
	ran, err := Check(context.Background(), "", "smoke.lean", "theorem ok : 1 + 1 = 2 := rfl\n")
	if ran || err == nil {
		t.Fatalf("expected fail-closed error when %s=1 and lean missing; got ran=%v err=%v", RequireEnvVar, ran, err)
	}
}

func TestCheckSkipsCleanlyWhenMissingAndNotRequired(t *testing.T) {
	t.Chdir(t.TempDir())
	t.Setenv(LeanBinEnvVar, "")
	t.Setenv("PATH", t.TempDir())
	t.Setenv(RequireEnvVar, "")
	ran, err := Check(context.Background(), "", "smoke.lean", "theorem ok : 1 + 1 = 2 := rfl\n")
	if ran || err != nil {
		t.Fatalf("expected clean skip when lean missing and not required; got ran=%v err=%v", ran, err)
	}
}

func writeFakeLean(t *testing.T, path string, mode os.FileMode, tag string) {
	t.Helper()
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		t.Fatal(err)
	}
	script := "#!/bin/sh\necho " + tag + "\n"
	if err := os.WriteFile(path, []byte(script), mode); err != nil {
		t.Fatal(err)
	}
}

func TestResolveLeanBinDiscoveryMatrix(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("POSIX executable bit and symlink test")
	}

	t.Run("SUBLEMMA_LEAN_BIN_override_and_rejections", func(t *testing.T) {
		dir := t.TempDir()
		good := filepath.Join(dir, "custom-lean")
		writeFakeLean(t, good, 0o700, "custom")
		nonExec := filepath.Join(dir, "nonexec-lean")
		writeFakeLean(t, nonExec, 0o600, "nonexec")
		link := filepath.Join(dir, "link-lean")
		if err := os.Symlink(good, link); err != nil {
			t.Fatal(err)
		}

		t.Setenv("PATH", t.TempDir())
		t.Setenv(RequireEnvVar, "")

		t.Setenv(LeanBinEnvVar, good)
		got, err := resolveLeanBin("", dir)
		if err != nil || got != good {
			t.Fatalf("valid %s: got (%q, %v), want (%q, nil)", LeanBinEnvVar, got, err, good)
		}

		// Relative SUBLEMMA_LEAN_BIN must resolve against cwd so Check succeeds even though cmd.Dir is a temp dir.
		t.Chdir(dir)
		t.Setenv(LeanBinEnvVar, "./custom-lean")
		if ran, err := Check(context.Background(), "", "smoke.lean", "theorem ok : True := trivial\n"); !ran || err != nil {
			t.Fatalf("relative %s Check: got (ran=%v, err=%v), want (true, nil)", LeanBinEnvVar, ran, err)
		}

		for name, bad := range map[string]string{
			"missing":   filepath.Join(dir, "does-not-exist"),
			"non_exec":  nonExec,
			"symlink":   link,
			"directory": dir,
		} {
			t.Setenv(LeanBinEnvVar, bad)
			if got, err := resolveLeanBin("", dir); err == nil {
				t.Errorf("%s: expected fail-closed error, got (%q, nil)", name, got)
			}
		}
	})

	t.Run("PATH_precedence_over_repo_local", func(t *testing.T) {
		repo := t.TempDir()
		if err := os.Mkdir(filepath.Join(repo, ".git"), 0o755); err != nil {
			t.Fatal(err)
		}
		localBin := filepath.Join(repo, localLeanRelPath)
		writeFakeLean(t, localBin, 0o700, "local")

		pathDir := t.TempDir()
		pathBin := filepath.Join(pathDir, "lean")
		writeFakeLean(t, pathBin, 0o700, "path")

		t.Setenv(LeanBinEnvVar, "")
		t.Setenv("PATH", pathDir)
		got, err := resolveLeanBin("", repo)
		if err != nil || got != pathBin {
			t.Fatalf("PATH precedence: got (%q, %v), want (%q, nil)", got, err, pathBin)
		}
	})

	t.Run("repo_local_fallback_from_root_and_subdir", func(t *testing.T) {
		repo := t.TempDir()
		if err := os.Mkdir(filepath.Join(repo, ".git"), 0o755); err != nil {
			t.Fatal(err)
		}
		localBin := filepath.Join(repo, localLeanRelPath)
		writeFakeLean(t, localBin, 0o700, "local")
		subdir := filepath.Join(repo, "tools", "example-cert")
		if err := os.MkdirAll(subdir, 0o755); err != nil {
			t.Fatal(err)
		}

		t.Setenv(LeanBinEnvVar, "")
		t.Setenv("PATH", t.TempDir())
		t.Setenv(RequireEnvVar, "1")

		for _, cwd := range []string{repo, subdir} {
			got, err := resolveLeanBin("", cwd)
			if err != nil || got != localBin {
				t.Fatalf("cwd=%q: got (%q, %v), want (%q, nil)", cwd, got, err, localBin)
			}
		}

		// End-to-end Check via t.Chdir invokes the discovered repo-local lean binary.
		t.Chdir(subdir)
		ran, err := Check(context.Background(), "", "smoke.lean", "theorem ok : True := trivial\n")
		if !ran || err != nil {
			t.Fatalf("Check with repo-local lean: got (ran=%v, err=%v), want (true, nil)", ran, err)
		}
	})

	t.Run("worktree_commondir_fallback", func(t *testing.T) {
		parent := t.TempDir()
		mainRepo := filepath.Join(parent, "sublemma")
		wtRepo := filepath.Join(parent, "sublemma-wt-test")
		wtGitDir := filepath.Join(mainRepo, ".git", "worktrees", "wt-test")
		if err := os.MkdirAll(wtGitDir, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.MkdirAll(filepath.Join(wtRepo, "internal", "leancore"), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(wtRepo, ".git"), []byte("gitdir: "+wtGitDir+"\n"), 0o600); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(wtGitDir, "commondir"), []byte("../..\n"), 0o600); err != nil {
			t.Fatal(err)
		}
		mainLean := filepath.Join(mainRepo, localLeanRelPath)
		writeFakeLean(t, mainLean, 0o700, "main-wt")

		t.Setenv(LeanBinEnvVar, "")
		t.Setenv("PATH", t.TempDir())
		t.Setenv(RequireEnvVar, "1")

		got, err := resolveLeanBin("", filepath.Join(wtRepo, "internal", "leancore"))
		if err != nil || got != mainLean {
			t.Fatalf("worktree fallback: got (%q, %v), want (%q, nil)", got, err, mainLean)
		}
	})

	t.Run("repo_local_rejects_non_executable_and_symlink", func(t *testing.T) {
		for _, kind := range []string{"non_executable", "symlink"} {
			t.Run(kind, func(t *testing.T) {
				repo := t.TempDir()
				if err := os.Mkdir(filepath.Join(repo, ".git"), 0o755); err != nil {
					t.Fatal(err)
				}
				localBin := filepath.Join(repo, localLeanRelPath)
				if kind == "non_executable" {
					writeFakeLean(t, localBin, 0o600, "nonexec")
				} else {
					realTarget := filepath.Join(t.TempDir(), "real-lean")
					writeFakeLean(t, realTarget, 0o700, "real")
					if err := os.MkdirAll(filepath.Dir(localBin), 0o755); err != nil {
						t.Fatal(err)
					}
					if err := os.Symlink(realTarget, localBin); err != nil {
						t.Fatal(err)
					}
				}

				t.Setenv(LeanBinEnvVar, "")
				t.Setenv("PATH", t.TempDir())
				t.Setenv(RequireEnvVar, "")
				if got, err := resolveLeanBin("", repo); err != nil || got != "" {
					t.Fatalf("unrequired %s: got (%q, %v), want (\"\", nil)", kind, got, err)
				}
				t.Setenv(RequireEnvVar, "1")
				if got, err := resolveLeanBin("", repo); err == nil {
					t.Fatalf("required %s: expected fail-closed error, got (%q, nil)", kind, got)
				}
			})
		}
	})
}

func TestCheckPassesWarningAsErrorAndRejectsForbiddenOutput(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("POSIX shell stub test")
	}
	dir := t.TempDir()
	stub := filepath.Join(dir, "fake-lean.sh")
	script := "#!/bin/sh\n" +
		"if [ \"$1\" != \"-DwarningAsError=true\" ]; then echo \"missing -DwarningAsError=true\" >&2; exit 2; fi\n" +
		"cat \"$2\"\n"
	if err := os.WriteFile(stub, []byte(script), 0o700); err != nil {
		t.Fatal(err)
	}

	if ran, err := Check(context.Background(), stub, "clean.lean", "'ok' depends on axioms: [propext]\n"); !ran || err != nil {
		t.Fatalf("expected clean output to pass; got ran=%v err=%v", ran, err)
	}
	for _, bad := range []string{
		"'t' depends on axioms: [sorryAx]\n",
		"warning: declaration uses 'sorry'\n",
		"'t' depends on axioms: [Lean.ofReduceBool]\n",
		"'t' depends on axioms: [Lean.trustCompiler]\n",
	} {
		ran, err := Check(context.Background(), stub, "bad.lean", bad)
		if !ran || err == nil {
			t.Fatalf("expected rejection for output %q; got ran=%v err=%v", bad, ran, err)
		}
	}
}

func TestPureInitKernelSmokeAndNegativeControls(t *testing.T) {
	cwd, _ := os.Getwd()
	bin, err := resolveLeanBin("", cwd)
	if err != nil || bin == "" {
		// Still enforces RequireEnvVar / invalid SUBLEMMA_LEAN_BIN when running in CI.
		Verify(t, "smoke.lean", "theorem ok : 1 + 1 = 2 := rfl\n")
		return
	}

	valid := "theorem leancore_smoke : (2 : Nat) + 2 = 4 := rfl\n#print axioms leancore_smoke\n"
	Verify(t, "valid.lean", valid)

	for _, tc := range []struct {
		name string
		src  string
	}{
		{"invalid_rfl", "theorem leancore_bad : (2 : Nat) + 2 = 5 := rfl\n"},
		{"sorry_admitted", "theorem leancore_sorry : (2 : Nat) + 2 = 5 := by sorry\n"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			ran, err := Check(context.Background(), "", tc.name+".lean", tc.src)
			if !ran {
				t.Fatalf("expected lean to run for negative control %s", tc.name)
			}
			if err == nil || !strings.Contains(err.Error(), "lean") {
				t.Fatalf("expected lean failure for %s, got: %v", tc.name, err)
			}
		})
	}
}
