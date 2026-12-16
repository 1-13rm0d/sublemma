//go:build unix

package safefile

import (
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"syscall"
	"testing"
)

func requireAtomicPublication(t *testing.T) {
	t.Helper()
	if !atomicPublishSupported {
		t.Skip("atomic publication requires Go 1.25 or newer on this platform")
	}
}

func TestPublishAtomicCreate(t *testing.T) {
	requireAtomicPublication(t)
	for _, tc := range []struct {
		name string
		opts PublishOptions
		mode os.FileMode
	}{
		{name: "default", mode: 0o644},
		{name: "custom", opts: PublishOptions{Mode: 0o600, TempPrefix: ".output-"}, mode: 0o600},
		{name: "force with missing leaf", opts: PublishOptions{Force: true}, mode: 0o644},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := publishTestDir(t)
			path := filepath.Join(dir, "out")
			t.Chdir(dir)
			if err := PublishAtomic("./out", []byte("published"), tc.opts); err != nil {
				t.Fatal(err)
			}
			checkPublishedContent(t, path, "published")
			info, err := os.Lstat(path)
			if err != nil {
				t.Fatal(err)
			}
			if info.Mode() != tc.mode || !hasSingleHardLink(info) {
				t.Fatalf("published mode = %v, singleLink = %v", info.Mode(), hasSingleHardLink(info))
			}
			checkPublicationFiles(t, dir, "out")
		})
	}
}

func TestPublishAtomicReplace(t *testing.T) {
	requireAtomicPublication(t)
	dir := publishTestDir(t)
	path := filepath.Join(dir, "out")
	if err := os.WriteFile(path, []byte("old"), 0o600); err != nil {
		t.Fatal(err)
	}
	old, err := os.Open(path)
	if err != nil {
		t.Fatal(err)
	}
	defer old.Close()
	if err := PublishAtomic(path, []byte("new"), PublishOptions{}); !errors.Is(err, os.ErrExist) {
		t.Fatalf("no-clobber error = %v, want ErrExist", err)
	}
	checkPublishedContent(t, path, "old")
	if err := PublishAtomic(path, []byte("new"), PublishOptions{Force: true}); err != nil {
		t.Fatal(err)
	}
	checkPublishedContent(t, path, "new")
	data, err := io.ReadAll(old)
	if err != nil || string(data) != "old" {
		t.Fatalf("old open file = %q, %v, want unchanged content", data, err)
	}
	checkPublicationFiles(t, dir, "out")
}

func TestPublishAtomicRejectsUnsafePaths(t *testing.T) {
	requireAtomicPublication(t)
	dir := publishTestDir(t)
	target := filepath.Join(dir, "input")
	realParent := filepath.Join(dir, "real")
	if err := os.WriteFile(target, []byte("input"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.MkdirAll(filepath.Join(realParent, "nested"), 0o700); err != nil {
		t.Fatal(err)
	}
	symlink := filepath.Join(dir, "symlink")
	parentLink := filepath.Join(dir, "parent-link")
	hardlink := filepath.Join(dir, "hardlink")
	fifo := filepath.Join(dir, "fifo")
	if err := os.Symlink(target, symlink); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(realParent, parentLink); err != nil {
		t.Fatal(err)
	}
	if err := os.Link(target, hardlink); err != nil {
		t.Fatal(err)
	}
	if err := syscall.Mkfifo(fifo, 0o600); err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct{ name, path string }{
		{"empty", ""},
		{"trailing separator", target + "/"},
		{"dot leaf", target + "/."},
		{"dot dot component", realParent + "/../input"},
		{"missing parent", filepath.Join(dir, "missing", "out")},
		{"regular file parent", filepath.Join(target, "out")},
		{"symlink parent", filepath.Join(parentLink, "out")},
		{"symlink ancestor", filepath.Join(parentLink, "nested", "out")},
		{"symlink leaf", symlink},
		{"hardlink leaf", hardlink},
		{"directory leaf", realParent},
		{"FIFO leaf", fifo},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if err := PublishAtomic(tc.path, []byte("unsafe"), PublishOptions{Force: true}); err == nil {
				t.Fatal("PublishAtomic accepted unsafe path")
			}
		})
	}
	if err := PublishAtomic(filepath.Join(dir, "badmode"), []byte("unsafe"), PublishOptions{Mode: os.ModeSetuid | 0o644}); err == nil {
		t.Fatal("PublishAtomic accepted non-permission mode bits")
	}
	checkPublishedContent(t, target, "input")
	checkPublicationFiles(t, realParent, "nested")
	checkPublicationFiles(t, filepath.Join(realParent, "nested"))
	checkPublicationFiles(t, dir, "fifo", "hardlink", "input", "parent-link", "real", "symlink")
}

func TestPublishAtomicRejectsAliases(t *testing.T) {
	requireAtomicPublication(t)
	dir := publishTestDir(t)
	input := filepath.Join(dir, "input")
	alias := filepath.Join(dir, "alias")
	missing := filepath.Join(dir, "missing")
	if err := os.WriteFile(input, []byte("input"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(input, alias); err != nil {
		t.Fatal(err)
	}
	f, err := os.Open(input)
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	info, err := f.Stat()
	if err != nil {
		t.Fatal(err)
	}
	for _, tc := range []struct {
		name, path string
		opts       PublishOptions
	}{
		{"normalized path", input, PublishOptions{Force: true, NoAliasPaths: []string{dir + "/./input"}}},
		{"normalized missing path", missing, PublishOptions{NoAliasPaths: []string{dir + "/./missing"}}},
		{"same inode through symlink", input, PublishOptions{Force: true, NoAliasPaths: []string{alias}}},
		{"open file info", input, PublishOptions{Force: true, NoAliasInfos: []os.FileInfo{info}}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			err := PublishAtomic(tc.path, []byte("unsafe"), tc.opts)
			if err == nil || !strings.Contains(err.Error(), "aliases input") {
				t.Fatalf("PublishAtomic error = %v, want alias rejection", err)
			}
		})
	}
	if err := PublishAtomic(missing, []byte("independent"), PublishOptions{
		NoAliasPaths: []string{alias},
		NoAliasInfos: []os.FileInfo{info},
	}); err != nil {
		t.Fatal(err)
	}
	checkPublishedContent(t, missing, "independent")
	checkPublishedContent(t, input, "input")
	checkPublicationFiles(t, dir, "alias", "input", "missing")
}

func TestPublishAtomicConcurrentCreate(t *testing.T) {
	requireAtomicPublication(t)
	dir := publishTestDir(t)
	path := filepath.Join(dir, "out")
	const writers = 16
	start := make(chan struct{})
	var ready sync.WaitGroup
	ready.Add(writers)
	type result struct {
		content string
		err     error
	}
	results := make(chan result, writers)
	for i := range writers {
		go func() {
			content := strings.Repeat(fmt.Sprintf("writer %02d\n", i), 4096)
			ready.Done()
			<-start
			results <- result{content, PublishAtomic(path, []byte(content), PublishOptions{})}
		}()
	}
	ready.Wait()
	close(start)
	var winner string
	var wins int
	for range writers {
		if r := <-results; r.err == nil {
			winner = r.content
			wins++
		}
	}
	if wins != 1 {
		t.Fatalf("successful publications = %d, want 1", wins)
	}
	checkPublishedContent(t, path, winner)
	checkPublicationFiles(t, dir, "out")
}

func TestPublishBackendRejectsLateDestination(t *testing.T) {
	requireAtomicPublication(t)
	dir := publishTestDir(t)
	root, err := os.OpenRoot(dir)
	if err != nil {
		t.Fatal(err)
	}
	defer root.Close()
	if err := os.WriteFile(filepath.Join(dir, "temp"), []byte("staged"), 0o600); err != nil {
		t.Fatal(err)
	}
	// A competing creator can win after the caller's final Lstat.
	path := filepath.Join(dir, "out")
	if err := os.WriteFile(path, []byte("winner"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := publish(root, "temp", "out", false); !errors.Is(err, os.ErrExist) {
		t.Fatalf("publish error = %v, want ErrExist", err)
	}
	checkPublishedContent(t, path, "winner")
	checkPublishedContent(t, filepath.Join(dir, "temp"), "staged")
}

func TestVerifyPublishTargetRejectsChanges(t *testing.T) {
	requireAtomicPublication(t)
	for _, change := range []string{"new leaf", "removed leaf", "replaced leaf", "new hardlink", "replaced ancestor"} {
		t.Run(change, func(t *testing.T) {
			dir := publishTestDir(t)
			ancestor := filepath.Join(dir, "ancestor")
			parent := filepath.Join(ancestor, "parent")
			if err := os.MkdirAll(parent, 0o700); err != nil {
				t.Fatal(err)
			}
			const name = "out"
			path := filepath.Join(parent, name)
			if change != "new leaf" {
				if err := os.WriteFile(path, []byte("old"), 0o600); err != nil {
					t.Fatal(err)
				}
			}
			root, err := os.OpenRoot(parent)
			if err != nil {
				t.Fatal(err)
			}
			defer root.Close()
			dirs, err := publishAncestors(parent)
			if err != nil {
				t.Fatal(err)
			}
			before, err := inspectPublishLeaf(os.Lstat, path)
			if err != nil {
				t.Fatal(err)
			}
			opts := PublishOptions{Force: true}
			if err := verifyPublishTarget(root, path, parent, name, dirs, before, opts); err != nil {
				t.Fatalf("unchanged target rejected: %v", err)
			}
			switch change {
			case "new leaf":
				err = os.WriteFile(path, []byte("new"), 0o600)
			case "removed leaf":
				err = os.Remove(path)
			case "replaced leaf":
				if err = os.Rename(path, filepath.Join(parent, "old")); err == nil {
					err = os.WriteFile(path, []byte("new"), 0o600)
				}
			case "new hardlink":
				err = os.Link(path, filepath.Join(parent, "alias"))
			case "replaced ancestor":
				old := filepath.Join(dir, "old")
				if err := os.Rename(ancestor, old); err != nil {
					t.Fatal(err)
				}
				if err := os.Mkdir(ancestor, 0o700); err != nil {
					t.Fatal(err)
				}
				// Keep the original immediate parent so only the ancestor check catches this.
				err = os.Rename(filepath.Join(old, "parent"), parent)
			}
			if err != nil {
				t.Fatal(err)
			}
			if err := verifyPublishTarget(root, path, parent, name, dirs, before, opts); err == nil {
				t.Fatal("target recheck accepted change")
			}
		})
	}
}
