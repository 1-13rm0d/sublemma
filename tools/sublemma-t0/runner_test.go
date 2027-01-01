package main

import (
	"context"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"syscall"
	"testing"
	"time"

	"github.com/1-13rm0d/sublemma/tools/internal/toolindex"
)

func TestRunCancellationKillsDescendants(t *testing.T) {
	dir := t.TempDir()
	tool := filepath.Join(dir, "rect-cover-screen")
	script := "#!/bin/sh\nsleep 30 &\necho $$ $! > \"$0.pids\"\nwait\n"
	if err := os.WriteFile(tool, []byte(script), 0700); err != nil {
		t.Fatal(err)
	}
	t.Setenv("PATH", dir+":"+os.Getenv("PATH"))
	ctx, cancel := context.WithTimeout(context.Background(), 5*time.Second)
	defer cancel()
	done := make(chan error, 1)
	go func() {
		_, err := (commands{}).Run(ctx, toolindex.ToolEntry{Name: "rect-cover-screen"}, "rect-cover-screen {}")
		done <- err
	}()
	var parent, child int
	for {
		data, err := os.ReadFile(tool + ".pids")
		if err == nil && strings.HasSuffix(string(data), "\n") {
			if _, err := fmt.Sscan(string(data), &parent, &child); err != nil || parent <= 1 || child <= 1 {
				t.Fatalf("invalid pids %q", data)
			}
			break
		}
		select {
		case err := <-done:
			t.Fatalf("command ended before cancellation: %v", err)
		case <-ctx.Done():
			t.Fatal(ctx.Err())
		case <-time.After(10 * time.Millisecond):
		}
	}
	cancel()
	select {
	case err := <-done:
		if err == nil {
			t.Fatal("cancelled command succeeded")
		}
	case <-time.After(2 * time.Second):
		t.Fatal("command failed to return")
	}
	if err := syscall.Kill(parent, 0); err != syscall.ESRCH {
		t.Errorf("parent still present: %v", err)
	}
	// An orphan can remain a zombie until the container's init reaps it.
	for deadline := time.Now().Add(2 * time.Second); ; {
		data, err := os.ReadFile(fmt.Sprintf("/proc/%d/stat", child))
		if os.IsNotExist(err) || strings.Contains(string(data), ") Z ") {
			return
		}
		if time.Now().After(deadline) {
			_ = syscall.Kill(child, syscall.SIGKILL)
			t.Fatalf("descendant still running: %s (%v)", data, err)
		}
		time.Sleep(10 * time.Millisecond)
	}
}

func TestCartesianCertifierArgs(t *testing.T) {
	dir := t.TempDir()
	t.Setenv("PATH", dir)
	for _, name := range []string{"residue-cert", "finite-enum"} {
		script := `#!/bin/sh
[ "$#" = 4 ] && [ "$1" = -spec ] && [ "$3" = -emit ] || exit 1
read -r spec < "$2"
[ "$spec" = '{}' ] || exit 1
echo certificate > "$4"
`
		if err := os.WriteFile(filepath.Join(dir, name), []byte(script), 0700); err != nil {
			t.Fatal(err)
		}
		tool := toolindex.ToolEntry{Name: name, Role: "certifier"}
		code, err := (commands{}).Run(t.Context(), tool, name+" {}")
		if err != nil || code != "certificate\n" {
			t.Fatalf("%s: %q %v", name, code, err)
		}
		tool.Role = "screen"
		if _, err := (commands{}).Run(t.Context(), tool, name+" {}"); err == nil {
			t.Fatal("accepted screen")
		}
	}
}
