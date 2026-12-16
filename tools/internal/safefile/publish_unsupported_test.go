package safefile

import (
	"errors"
	"os"
	"path/filepath"
	"testing"
)

func publishTestDir(t *testing.T) string {
	t.Helper()
	dir, err := filepath.EvalSymlinks(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	return dir
}

func checkPublishedContent(t *testing.T, path, want string) {
	t.Helper()
	got, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	if string(got) != want {
		t.Fatalf("unexpected content in %s, got %d bytes, want %d bytes", path, len(got), len(want))
	}
}

func checkPublicationFiles(t *testing.T, dir string, want ...string) {
	t.Helper()
	entries, err := os.ReadDir(dir)
	if err != nil {
		t.Fatal(err)
	}
	if len(entries) != len(want) {
		t.Fatalf("entries in %s = %v, want %v", dir, entries, want)
	}
	for i, entry := range entries {
		if entry.Name() != want[i] {
			t.Fatalf("entries in %s = %v, want %v", dir, entries, want)
		}
	}
}

func TestPublishAtomicUnsupported(t *testing.T) {
	if atomicPublishSupported {
		t.Skip("atomic publication is supported by this build")
	}
	dir := publishTestDir(t)
	path := filepath.Join(dir, "out")
	if err := PublishAtomic(path, []byte("new"), PublishOptions{}); !errors.Is(err, errPublishUnsupported) {
		t.Fatalf("PublishAtomic error = %v, want unsupported platform error", err)
	}
	checkPublicationFiles(t, dir)
}
