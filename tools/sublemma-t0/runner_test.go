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
