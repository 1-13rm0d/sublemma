package safefile

import (
	"encoding/json"
	"fmt"
	"io"
	"math"
	"os"
	"path/filepath"
	"reflect"
	"strconv"
	"strings"
	"sync"
	"syscall"
	"testing"
)

func TestWriteAtomicAndReadRegularBounded(t *testing.T) {
	dir := publishTestDir(t)
	p := filepath.Join(dir, "sub", "data.json")

	// Missing file returns (nil, false, nil).
	raw, exists, err := ReadRegularBounded(p, 1024, "test")
	if err != nil || exists || raw != nil {
		t.Fatalf("missing file: got (%q, %v, %v), want (nil, false, nil)", raw, exists, err)
	}

	// Atomic JSON write + read back.
	if err := WriteJSONAtomic(p, map[string]int{"ok": 42}); err != nil {
		t.Fatalf("WriteJSONAtomic: %v", err)
	}
	raw, exists, err = ReadRegularBounded(p, 1024, "test")
	if err != nil || !exists || !strings.Contains(string(raw), `"ok": 42`) {
		t.Fatalf("ReadRegularBounded after write: got (%q, %v, %v)", raw, exists, err)
	}

	// Size bound and maxBytes validation enforced fail-closed.
	if _, _, err := ReadRegularBounded(p, 4, "test"); err == nil {
		t.Fatalf("expected error when file exceeds maxBytes")
	}
	if _, _, err := ReadRegularBounded(p, 0, "test"); err == nil {
		t.Fatalf("expected error for maxBytes <= 0")
	}
	if _, _, err := ReadRegularBounded(p, math.MaxInt64, "test"); err == nil {
		t.Fatalf("expected error for maxBytes == math.MaxInt64")
	}

	// Symlink rejected fail-closed (O_NOFOLLOW).
	sym := filepath.Join(dir, "link.json")
	if err := os.Symlink(p, sym); err != nil {
		t.Fatal(err)
	}
	if _, _, err := ReadRegularBounded(sym, 1024, "symlink"); err == nil {
		t.Fatalf("expected symlink read to fail closed")
	}

	// Directory rejected fail-closed.
	if _, _, err := ReadRegularBounded(dir, 1024, "dir"); err == nil {
		t.Fatalf("expected directory read to fail closed")
	}

	// Pre-created FIFO must fail closed immediately without blocking (O_NONBLOCK + IsRegular).
	fifo := filepath.Join(dir, "pipe.fifo")
	if err := syscall.Mkfifo(fifo, 0o600); err != nil {
		t.Fatal(err)
	}
	if _, _, err := ReadRegularBounded(fifo, 1024, "fifo"); err == nil {
		t.Fatalf("expected FIFO read to fail closed without blocking")
	}
}

func TestAcquireLockConcurrentAndSymlinkRejection(t *testing.T) {
	dir := t.TempDir()
	lockPath := filepath.Join(dir, "store.lock")

	if lk, err := AcquireLock("   "); err == nil {
		_ = lk.Release()
		t.Fatalf("expected empty lockPath to fail closed")
	}

	var mu sync.Mutex
	inCritical := 0
	maxConcurrent := 0
	var wg sync.WaitGroup
	for i := 0; i < 8; i++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			lk, err := AcquireLock(lockPath)
			if err != nil {
				t.Errorf("AcquireLock: %v", err)
				return
			}
			mu.Lock()
			inCritical++
			if inCritical > maxConcurrent {
				maxConcurrent = inCritical
			}
			mu.Unlock()

			mu.Lock()
			inCritical--
			mu.Unlock()
			if err := lk.Release(); err != nil {
				t.Errorf("Release: %v", err)
			}
			// Idempotent second release.
			if err := lk.Release(); err != nil {
				t.Errorf("second Release: %v", err)
			}
		}()
	}
	wg.Wait()
	if maxConcurrent != 1 {
		t.Fatalf("expected exclusive lock (maxConcurrent=1), got %d", maxConcurrent)
	}

	// Symlink and FIFO lock paths must fail closed without blocking.
	symLock := filepath.Join(dir, "sym.lock")
	if err := os.Symlink(lockPath, symLock); err != nil {
		t.Fatal(err)
	}
	if lk, err := AcquireLock(symLock); err == nil {
		_ = lk.Release()
		t.Fatalf("expected symlink lock path to fail closed")
	}
	fifoLock := filepath.Join(dir, "fifo.lock")
	if err := syscall.Mkfifo(fifoLock, 0o600); err != nil {
		t.Fatal(err)
	}
	if lk, err := AcquireLock(fifoLock); err == nil {
		_ = lk.Release()
		t.Fatalf("expected FIFO lock path to fail closed without blocking")
	}
}

func TestSanitizeField(t *testing.T) {
	got := SanitizeField("  hello\x1b[31m\u202e\r\nworld\u2028ok\x07  ")
	want := "hello[31m  world ok"
	if got != want {
		t.Fatalf("SanitizeField = %q, want %q", got, want)
	}
}

func TestReadDirsLstat(t *testing.T) {
	root := t.TempDir()
	for _, name := range []string{"zeta", ".hidden", "alpha"} {
		if err := os.Mkdir(filepath.Join(root, name), 0o755); err != nil {
			t.Fatal(err)
		}
	}
	// Nested directory must not appear in top-level results.
	if err := os.Mkdir(filepath.Join(root, "alpha", "nested"), 0o755); err != nil {
		t.Fatal(err)
	}
	// Regular file must be skipped.
	regularFile := filepath.Join(root, "file.txt")
	if err := os.WriteFile(regularFile, []byte("hi"), 0o644); err != nil {
		t.Fatal(err)
	}
	// Symlink to a directory (internal and external) and dangling symlink must all be skipped.
	if err := os.Symlink(filepath.Join(root, "alpha"), filepath.Join(root, "link-dir")); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(t.TempDir(), filepath.Join(root, "ext-link-dir")); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(filepath.Join(root, "nonexistent"), filepath.Join(root, "dangling")); err != nil {
		t.Fatal(err)
	}
	// FIFO entry must be skipped without blocking.
	if err := syscall.Mkfifo(filepath.Join(root, "pipe.fifo"), 0o600); err != nil {
		t.Fatal(err)
	}

	got, err := ReadDirsLstat(root)
	if err != nil {
		t.Fatalf("ReadDirsLstat(%q): %v", root, err)
	}
	want := []string{".hidden", "alpha", "zeta"}
	if !reflect.DeepEqual(got, want) {
		t.Fatalf("ReadDirsLstat = %v, want %v", got, want)
	}

	// Empty path fails closed.
	if _, err := ReadDirsLstat(""); err == nil {
		t.Fatalf("expected empty dir path to fail closed")
	}

	// Missing directory fails closed.
	if _, err := ReadDirsLstat(filepath.Join(root, "does-not-exist")); err == nil {
		t.Fatalf("expected missing dir to fail closed")
	}

	// Regular file fails closed.
	if _, err := ReadDirsLstat(regularFile); err == nil {
		t.Fatalf("expected regular file to fail closed")
	}

	// Root directory that is itself a symlink fails closed (with and without trailing slash).
	symRoot := filepath.Join(t.TempDir(), "root-link")
	if err := os.Symlink(root, symRoot); err != nil {
		t.Fatal(err)
	}
	if _, err := ReadDirsLstat(symRoot); err == nil {
		t.Fatalf("expected symlink root dir to fail closed")
	}
	if _, err := ReadDirsLstat(symRoot + string(os.PathSeparator)); err == nil {
		t.Fatalf("expected symlink root dir with trailing slash to fail closed")
	}
}

func TestEscapeTerminalText(t *testing.T) {
	unchanged := []string{
		"",
		"plain-ascii_123.txt",
		"hello world / path:42",
		"café αβγ 日本語",
	}
	for _, s := range unchanged {
		if got := EscapeTerminalText(s); got != s {
			t.Errorf("EscapeTerminalText(%q) = %q, want unchanged %q", s, got, s)
		}
	}

	escaped := []struct {
		name string
		in   string
	}{
		{name: "newline", in: "line1\nline2"},
		{name: "carriage_return", in: "foo\rbar"},
		{name: "tab", in: "col1\tcol2"},
		{name: "nul", in: "a\x00b"},
		{name: "ansi_esc", in: "\x1b[31mred\x1b[0m"},
		{name: "del", in: "abc\x7fdef"},
		{name: "c1_csi", in: "x\u009by"},
		{name: "bidi_rlo", in: "safe\u202eevil"},
		{name: "line_sep", in: "a\u2028b"},
		{name: "invalid_utf8", in: "bad\xffbyte"},
	}
	for _, tc := range escaped {
		got := EscapeTerminalText(tc.in)
		want := strconv.Quote(tc.in)
		if got != want {
			t.Errorf("%s: EscapeTerminalText(%q) = %q, want %q", tc.name, tc.in, got, want)
		}
	}
}

func TestWriteAtomicFDPinnedAndSymlinkRejection(t *testing.T) {
	if !atomicPublishSupported {
		t.Skip("FD-pinned atomic write requires Go 1.25 or newer on this platform")
	}
	dir := publishTestDir(t)

	// 1. Create missing nested parent dirs and write atomically with exact mode.
	target := filepath.Join(dir, "a", "b", "state.txt")
	if err := WriteAtomic(target, []byte("v1"), 0o600); err != nil {
		t.Fatalf("WriteAtomic create: %v", err)
	}
	info, err := os.Lstat(target)
	if err != nil {
		t.Fatal(err)
	}
	if info.Mode().Perm() != 0o600 {
		t.Fatalf("created perm = %o, want 0600", info.Mode().Perm())
	}
	checkPublishedContent(t, target, "v1")
	checkPublicationFiles(t, filepath.Dir(target), "state.txt")

	// 2. Overwrite existing regular file atomically; open reader keeps old inode content.
	oldFD, err := os.Open(target)
	if err != nil {
		t.Fatal(err)
	}
	defer oldFD.Close()
	if err := WriteAtomic(target, []byte("v2-updated"), 0o644); err != nil {
		t.Fatalf("WriteAtomic overwrite: %v", err)
	}
	checkPublishedContent(t, target, "v2-updated")
	info, err = os.Lstat(target)
	if err != nil {
		t.Fatal(err)
	}
	if info.Mode().Perm() != 0o644 {
		t.Fatalf("overwritten perm = %o, want 0644", info.Mode().Perm())
	}
	oldBytes, err := io.ReadAll(oldFD)
	if err != nil || string(oldBytes) != "v1" {
		t.Fatalf("old open fd read = (%q, %v), want (%q, nil)", oldBytes, err, "v1")
	}
	checkPublicationFiles(t, filepath.Dir(target), "state.txt")

	// 3. Default perm 0 uses 0644; non-permission mode bits are rejected.
	defaultPermPath := filepath.Join(dir, "default.txt")
	if err := WriteAtomic(defaultPermPath, []byte("def"), 0); err != nil {
		t.Fatalf("WriteAtomic perm=0: %v", err)
	}
	if defInfo, err := os.Lstat(defaultPermPath); err != nil || defInfo.Mode().Perm() != 0o644 {
		t.Fatalf("perm=0 stat = (%v, %v), want 0644", defInfo, err)
	}
	if err := WriteAtomic(filepath.Join(dir, "badmode.txt"), []byte("x"), os.ModeSetuid|0o600); err == nil {
		t.Fatal("WriteAtomic accepted non-permission mode bits")
	}

	// 4. Reject symlinked parent/ancestor, symlink leaf, dangling symlink, hardlink, dir, FIFO, and malformed paths.
	realDir := filepath.Join(dir, "real")
	if err := os.MkdirAll(realDir, 0o700); err != nil {
		t.Fatal(err)
	}
	victim := filepath.Join(realDir, "victim.txt")
	if err := os.WriteFile(victim, []byte("untouched"), 0o600); err != nil {
		t.Fatal(err)
	}
	symParent := filepath.Join(dir, "sym-parent")
	if err := os.Symlink(realDir, symParent); err != nil {
		t.Fatal(err)
	}
	symLeaf := filepath.Join(dir, "sym-leaf")
	if err := os.Symlink(victim, symLeaf); err != nil {
		t.Fatal(err)
	}
	danglingTarget := filepath.Join(dir, "dangling-target")
	danglingLeaf := filepath.Join(dir, "dangling-leaf")
	if err := os.Symlink(danglingTarget, danglingLeaf); err != nil {
		t.Fatal(err)
	}
	hlOrig := filepath.Join(dir, "hl-orig")
	hlCopy := filepath.Join(dir, "hl-copy")
	if err := os.WriteFile(hlOrig, []byte("hl"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.Link(hlOrig, hlCopy); err != nil {
		t.Fatal(err)
	}
	fifo := filepath.Join(dir, "pipe.fifo")
	if err := syscall.Mkfifo(fifo, 0o600); err != nil {
		t.Fatal(err)
	}

	for _, tc := range []struct {
		name string
		path string
	}{
		{"empty", ""},
		{"nul byte", filepath.Join(dir, "bad\x00name")},
		{"trailing slash", realDir + "/"},
		{"dot leaf", realDir + "/."},
		{"dot dot component", realDir + "/../out.txt"},
		{"symlink parent", filepath.Join(symParent, "out.txt")},
		{"symlink ancestor with missing subdir", filepath.Join(symParent, "newsub", "out.txt")},
		{"regular file parent", filepath.Join(victim, "out.txt")},
		{"symlink leaf", symLeaf},
		{"dangling symlink leaf", danglingLeaf},
		{"hardlink leaf", hlCopy},
		{"directory leaf", realDir},
		{"fifo leaf", fifo},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if err := WriteAtomic(tc.path, []byte("evil"), 0o600); err == nil {
				t.Fatalf("WriteAtomic(%q) succeeded, want error", tc.path)
			}
		})
	}

	// Verify no side effects occurred through any rejected path.
	checkPublishedContent(t, victim, "untouched")
	checkPublishedContent(t, hlOrig, "hl")
	if _, err := os.Lstat(filepath.Join(realDir, "newsub")); !os.IsNotExist(err) {
		t.Fatalf("expected newsub NOT to be created through symlinked ancestor, stat err=%v", err)
	}
	if _, err := os.Lstat(danglingTarget); !os.IsNotExist(err) {
		t.Fatalf("expected dangling symlink target NOT to be created, stat err=%v", err)
	}
	if fi, err := os.Lstat(symLeaf); err != nil || fi.Mode()&os.ModeSymlink == 0 {
		t.Fatalf("expected symLeaf to remain a symlink, got (%v, %v)", fi, err)
	}
}

func TestRejectAlias(t *testing.T) {
	dir := publishTestDir(t)
	realSub := filepath.Join(dir, "sub")
	if err := os.MkdirAll(realSub, 0o700); err != nil {
		t.Fatal(err)
	}
	input := filepath.Join(dir, "input.json")
	other := filepath.Join(dir, "other.json")
	subInput := filepath.Join(realSub, "nested.json")
	if err := os.WriteFile(input, []byte(`{"a":1}`), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(other, []byte(`{"b":2}`), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(subInput, []byte(`{"c":3}`), 0o600); err != nil {
		t.Fatal(err)
	}

	hardlink := filepath.Join(dir, "input-hl.json")
	if err := os.Link(input, hardlink); err != nil {
		t.Fatal(err)
	}
	sym1 := filepath.Join(dir, "input-sym1.json")
	sym2 := filepath.Join(dir, "input-sym2.json")
	if err := os.Symlink(input, sym1); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(input, sym2); err != nil {
		t.Fatal(err)
	}
	symSub := filepath.Join(dir, "sym-sub")
	if err := os.Symlink(realSub, symSub); err != nil {
		t.Fatal(err)
	}
	dangling := filepath.Join(dir, "dangling.json")
	if err := os.Symlink(filepath.Join(dir, "does-not-exist.json"), dangling); err != nil {
		t.Fatal(err)
	}
	loop := filepath.Join(dir, "loop.json")
	if err := os.Symlink(loop, loop); err != nil {
		t.Fatal(err)
	}
	missing := filepath.Join(dir, "missing.json")

	otherDir := filepath.Join(dir, "other-tree")
	otherSub := filepath.Join(otherDir, "nested")
	if err := os.MkdirAll(otherSub, 0o700); err != nil {
		t.Fatal(err)
	}
	otherTarget := filepath.Join(otherDir, "target.json")
	if err := os.WriteFile(otherTarget, []byte(`{"d":4}`), 0o600); err != nil {
		t.Fatal(err)
	}
	symToOtherSub := filepath.Join(dir, "sym-other-sub")
	if err := os.Symlink(otherSub, symToOtherSub); err != nil {
		t.Fatal(err)
	}

	t.Chdir(dir)

	// Reject all aliases and fail-closed error conditions.
	rejectCases := []struct {
		name string
		in   string
		out  string
	}{
		{"identical path", input, input},
		{"relative vs absolute", "input.json", input},
		{"dot normalized", input, dir + "/./input.json"},
		{"dot-dot lexical", input, realSub + "/../input.json"},
		{"hardlink", input, hardlink},
		{"hardlink reversed", hardlink, input},
		{"symlink output", input, sym1},
		{"symlink input", sym1, input},
		{"two symlinks same target", sym1, sym2},
		{"parent symlink", subInput, filepath.Join(symSub, "nested.json")},
		{"symlink parent plus dot-dot across trees", otherTarget, symToOtherSub + "/../target.json"},
		{"missing identical lexical", missing, dir + "/./missing.json"},
		{"empty input", "", other},
		{"empty output", input, ""},
		{"nul in input", "a\x00b", other},
		{"nul in output", input, "a\x00b"},
		{"missing input distinct output", missing, filepath.Join(dir, "brand-new.json")},
		{"dangling symlink input", dangling, filepath.Join(dir, "brand-new.json")},
		{"symlink loop output", input, loop},
		{"not-a-directory output parent", input, filepath.Join(input, "child.json")},
	}
	for _, tc := range rejectCases {
		t.Run("reject/"+tc.name, func(t *testing.T) {
			if err := RejectAlias(tc.in, tc.out); err == nil {
				t.Fatalf("RejectAlias(%q, %q) = nil, want error", tc.in, tc.out)
			}
		})
	}

	// Accept distinct output paths (missing or distinct inode).
	allowCases := []struct {
		name string
		in   string
		out  string
	}{
		{"distinct existing file", input, other},
		{"nonexistent output", input, filepath.Join(dir, "new-out.json")},
		{"nonexistent output in missing subdir", input, filepath.Join(dir, "nosuch", "new-out.json")},
		{"dangling symlink output to unrelated missing target", input, dangling},
	}
	for _, tc := range allowCases {
		t.Run("allow/"+tc.name, func(t *testing.T) {
			if err := RejectAlias(tc.in, tc.out); err != nil {
				t.Fatalf("RejectAlias(%q, %q) = %v, want nil", tc.in, tc.out, err)
			}
		})
	}
}

func TestAppendJSONL(t *testing.T) {
	type rec struct {
		ID   string `json:"id"`
		Note string `json:"note,omitempty"`
	}
	dir := publishTestDir(t)

	// 1. Creates missing nested parent dir (0700 for owner-only perm) and file (0600 by default).
	logPath := filepath.Join(dir, "nested", "sub", "events.jsonl")
	if err := AppendJSONL(logPath, rec{ID: "first", Note: "line1\nline2"}, 0); err != nil {
		t.Fatalf("AppendJSONL create: %v", err)
	}
	if fi, err := os.Lstat(logPath); err != nil || fi.Mode().Perm() != 0o600 {
		t.Fatalf("file stat = (%v, %v), want 0600", fi, err)
	}
	if di, err := os.Lstat(filepath.Dir(logPath)); err != nil || di.Mode().Perm() != 0o700 {
		t.Fatalf("dir stat = (%v, %v), want 0700", di, err)
	}
	// Appending to terminated file adds no blank lines.
	if err := AppendJSONL(logPath, rec{ID: "second"}, 0o600); err != nil {
		t.Fatalf("AppendJSONL second: %v", err)
	}
	raw, err := os.ReadFile(logPath)
	if err != nil {
		t.Fatal(err)
	}
	if !strings.HasSuffix(string(raw), "\n") {
		t.Fatalf("expected trailing newline, got %q", string(raw))
	}
	lines := strings.Split(strings.TrimSuffix(string(raw), "\n"), "\n")
	if len(lines) != 2 {
		t.Fatalf("expected 2 lines, got %d: %q", len(lines), string(raw))
	}
	var got0, got1 rec
	if err := json.Unmarshal([]byte(lines[0]), &got0); err != nil || got0.ID != "first" || got0.Note != "line1\nline2" {
		t.Fatalf("line 0 = (%+v, %v)", got0, err)
	}
	if err := json.Unmarshal([]byte(lines[1]), &got1); err != nil || got1.ID != "second" {
		t.Fatalf("line 1 = (%+v, %v)", got1, err)
	}

	// 2. Unterminated non-empty file gets a separator '\n' prepended so both records remain valid JSON lines.
	unterm := filepath.Join(dir, "unterminated.jsonl")
	if err := os.WriteFile(unterm, []byte(`{"id":"prev"}`), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := AppendJSONL(unterm, rec{ID: "next"}, 0o600); err != nil {
		t.Fatalf("AppendJSONL unterminated: %v", err)
	}
	raw, err = os.ReadFile(unterm)
	if err != nil {
		t.Fatal(err)
	}
	wantUnterm := "{\"id\":\"prev\"}\n{\"id\":\"next\"}\n"
	if string(raw) != wantUnterm {
		t.Fatalf("unterminated result = %q, want %q", string(raw), wantUnterm)
	}

	// 3. Empty 0-byte file gets no leading newline.
	emptyPath := filepath.Join(dir, "empty.jsonl")
	if err := os.WriteFile(emptyPath, nil, 0o600); err != nil {
		t.Fatal(err)
	}
	if err := AppendJSONL(emptyPath, rec{ID: "only"}, 0o600); err != nil {
		t.Fatalf("AppendJSONL empty: %v", err)
	}
	raw, err = os.ReadFile(emptyPath)
	if err != nil {
		t.Fatal(err)
	}
	if string(raw) != "{\"id\":\"only\"}\n" {
		t.Fatalf("empty file result = %q, want single line without leading newline", string(raw))
	}

	// 4. 1-byte unterminated file vs 1-byte newline-only file boundary cases.
	oneByteUnterm := filepath.Join(dir, "one-unterm.jsonl")
	if err := os.WriteFile(oneByteUnterm, []byte("{"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := AppendJSONL(oneByteUnterm, rec{ID: "after-frag"}, 0o600); err != nil {
		t.Fatal(err)
	}
	if got, err := os.ReadFile(oneByteUnterm); err != nil || string(got) != "{\n{\"id\":\"after-frag\"}\n" {
		t.Fatalf("1-byte unterminated = (%q, %v)", got, err)
	}
	oneByteNL := filepath.Join(dir, "one-nl.jsonl")
	if err := os.WriteFile(oneByteNL, []byte("\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := AppendJSONL(oneByteNL, rec{ID: "after-nl"}, 0o600); err != nil {
		t.Fatal(err)
	}
	if got, err := os.ReadFile(oneByteNL); err != nil || string(got) != "\n{\"id\":\"after-nl\"}\n" {
		t.Fatalf("1-byte newline = (%q, %v)", got, err)
	}

	// 5. Pretty-printed json.RawMessage is compacted into a single JSONL line.
	rawMsgPath := filepath.Join(dir, "rawmsg.jsonl")
	if err := AppendJSONL(rawMsgPath, json.RawMessage("{\n  \"id\": \"pretty\"\n}"), 0o644); err != nil {
		t.Fatalf("AppendJSONL RawMessage: %v", err)
	}
	if got, err := os.ReadFile(rawMsgPath); err != nil || string(got) != "{\"id\":\"pretty\"}\n" {
		t.Fatalf("RawMessage result = (%q, %v)", got, err)
	}

	// 6. Concurrent writers creating and appending to an unterminated file produce zero corruption.
	concPath := filepath.Join(dir, "concurrent.jsonl")
	if err := os.WriteFile(concPath, []byte(`{"id":"seed"}`), 0o600); err != nil {
		t.Fatal(err)
	}
	const workers = 8
	const perWorker = 5
	start := make(chan struct{})
	var wg sync.WaitGroup
	errs := make(chan error, workers*perWorker)
	for w := 0; w < workers; w++ {
		wg.Add(1)
		go func(worker int) {
			defer wg.Done()
			<-start
			for j := 0; j < perWorker; j++ {
				if err := AppendJSONL(concPath, rec{ID: fmt.Sprintf("w%d-%d", worker, j)}, 0o600); err != nil {
					errs <- err
				}
			}
		}(w)
	}
	close(start)
	wg.Wait()
	close(errs)
	for err := range errs {
		t.Fatalf("concurrent AppendJSONL error: %v", err)
	}
	raw, err = os.ReadFile(concPath)
	if err != nil {
		t.Fatal(err)
	}
	concLines := strings.Split(strings.TrimSuffix(string(raw), "\n"), "\n")
	if len(concLines) != 1+workers*perWorker {
		t.Fatalf("concurrent line count = %d, want %d", len(concLines), 1+workers*perWorker)
	}
	seen := make(map[string]bool, len(concLines))
	for i, line := range concLines {
		var r rec
		if err := json.Unmarshal([]byte(line), &r); err != nil {
			t.Fatalf("concurrent line %d invalid JSON %q: %v", i, line, err)
		}
		seen[r.ID] = true
	}
	if !seen["seed"] {
		t.Fatalf("missing seed record after concurrent appends")
	}
	for w := 0; w < workers; w++ {
		for j := 0; j < perWorker; j++ {
			id := fmt.Sprintf("w%d-%d", w, j)
			if !seen[id] {
				t.Fatalf("missing concurrent record %q", id)
			}
		}
	}

	// 7. Concurrent brand-new file creation race (O_CREATE|O_EXCL retry path).
	brandNewConc := filepath.Join(dir, "brand-new-conc.jsonl")
	startNew := make(chan struct{})
	errsNew := make(chan error, workers)
	for w := 0; w < workers; w++ {
		wg.Add(1)
		go func(worker int) {
			defer wg.Done()
			<-startNew
			if err := AppendJSONL(brandNewConc, rec{ID: fmt.Sprintf("new-%d", worker)}, 0o600); err != nil {
				errsNew <- err
			}
		}(w)
	}
	close(startNew)
	wg.Wait()
	close(errsNew)
	for err := range errsNew {
		t.Fatalf("concurrent brand-new AppendJSONL error: %v", err)
	}
	raw, err = os.ReadFile(brandNewConc)
	if err != nil {
		t.Fatal(err)
	}
	newLines := strings.Split(strings.TrimSuffix(string(raw), "\n"), "\n")
	if len(newLines) != workers {
		t.Fatalf("brand-new concurrent line count = %d, want %d", len(newLines), workers)
	}

	// 8. Fail-closed negative controls: bad values, bad modes, unsafe paths, symlinks, hardlinks, FIFOs.
	noCreateDir := filepath.Join(dir, "never-created")
	if err := AppendJSONL(filepath.Join(noCreateDir, "x.jsonl"), make(chan int), 0o600); err == nil {
		t.Fatal("AppendJSONL accepted unmarshalable channel value")
	}
	if _, err := os.Lstat(noCreateDir); !os.IsNotExist(err) {
		t.Fatalf("marshal error should not have created parent dir, stat err=%v", err)
	}
	if err := AppendJSONL(filepath.Join(dir, "badraw.jsonl"), json.RawMessage("{invalid"), 0o600); err == nil {
		t.Fatal("AppendJSONL accepted invalid json.RawMessage")
	}
	if err := AppendJSONL(filepath.Join(dir, "badperm.jsonl"), rec{ID: "x"}, os.ModeSetuid|0o600); err == nil {
		t.Fatal("AppendJSONL accepted non-permission mode bits")
	}

	realDir := filepath.Join(dir, "real-jsonl")
	if err := os.MkdirAll(realDir, 0o700); err != nil {
		t.Fatal(err)
	}
	victim := filepath.Join(realDir, "victim.txt")
	if err := os.WriteFile(victim, []byte("orig\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	sameDirSym := filepath.Join(realDir, "same-dir-sym.jsonl")
	if err := os.Symlink(victim, sameDirSym); err != nil {
		t.Fatal(err)
	}
	crossDirSym := filepath.Join(dir, "cross-dir-sym.jsonl")
	if err := os.Symlink(victim, crossDirSym); err != nil {
		t.Fatal(err)
	}
	danglingTarget := filepath.Join(realDir, "dangling-target.jsonl")
	danglingSym := filepath.Join(realDir, "dangling.jsonl")
	if err := os.Symlink(danglingTarget, danglingSym); err != nil {
		t.Fatal(err)
	}
	symParent := filepath.Join(dir, "sym-jsonl-parent")
	if err := os.Symlink(realDir, symParent); err != nil {
		t.Fatal(err)
	}
	hlOrig := filepath.Join(dir, "jsonl-hl-orig.jsonl")
	hlCopy := filepath.Join(dir, "jsonl-hl-copy.jsonl")
	if err := os.WriteFile(hlOrig, []byte("{\"id\":\"hl\"}\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.Link(hlOrig, hlCopy); err != nil {
		t.Fatal(err)
	}
	fifo := filepath.Join(dir, "jsonl.fifo")
	if err := syscall.Mkfifo(fifo, 0o600); err != nil {
		t.Fatal(err)
	}

	for _, tc := range []struct {
		name string
		path string
	}{
		{"empty", ""},
		{"nul byte", filepath.Join(dir, "bad\x00.jsonl")},
		{"trailing slash", realDir + "/"},
		{"dot leaf", realDir + "/."},
		{"dot dot component", realDir + "/../out.jsonl"},
		{"symlink ancestor", filepath.Join(symParent, "sub", "out.jsonl")},
		{"same-dir symlink leaf", sameDirSym},
		{"cross-dir symlink leaf", crossDirSym},
		{"dangling symlink leaf", danglingSym},
		{"hardlink leaf", hlCopy},
		{"directory leaf", realDir},
		{"fifo leaf", fifo},
	} {
		t.Run("reject/"+tc.name, func(t *testing.T) {
			if err := AppendJSONL(tc.path, rec{ID: "evil"}, 0o600); err == nil {
				t.Fatalf("AppendJSONL(%q) succeeded, want error", tc.path)
			}
		})
	}
	checkPublishedContent(t, victim, "orig\n")
	checkPublishedContent(t, hlOrig, "{\"id\":\"hl\"}\n")
	if _, err := os.Lstat(filepath.Join(realDir, "sub")); !os.IsNotExist(err) {
		t.Fatalf("expected sub NOT to be created through symlinked parent, stat err=%v", err)
	}
	if _, err := os.Lstat(danglingTarget); !os.IsNotExist(err) {
		t.Fatalf("expected dangling symlink target NOT to be created, stat err=%v", err)
	}
}

func TestReadSpec(t *testing.T) {
	t.Parallel()
	dir := t.TempDir()
	specPath := filepath.Join(dir, "spec.json")
	if err := os.WriteFile(specPath, []byte(`{"ok":true}`), 0o600); err != nil {
		t.Fatal(err)
	}

	raw, resolved, info, err := ReadSpec(specPath, nil, 1024)
	if err != nil {
		t.Fatalf("ReadSpec(regular): %v", err)
	}
	if string(raw) != `{"ok":true}` {
		t.Fatalf("raw = %q, want %q", string(raw), `{"ok":true}`)
	}
	if !filepath.IsAbs(resolved) || info == nil || !info.Mode().IsRegular() {
		t.Fatalf("expected abs path and regular FileInfo, got resolved=%q info=%v", resolved, info)
	}

	// Stdin with bytes reader.
	raw, resolved, info, err = ReadSpec("-", strings.NewReader("hello"), 16)
	if err != nil || string(raw) != "hello" || resolved != "" || info != nil {
		t.Fatalf("ReadSpec(stdin reader) = (%q, %q, %v, %v)", string(raw), resolved, info, err)
	}

	// Stdin with *os.File returns FileInfo for alias checks.
	f, err := os.Open(specPath)
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	raw, resolved, info, err = ReadSpec("-", f, 1024)
	if err != nil || string(raw) != `{"ok":true}` || resolved != "" || info == nil {
		t.Fatalf("ReadSpec(stdin file) = (%q, %q, %v, %v)", string(raw), resolved, info, err)
	}

	// Oversized file and stdin rejected.
	if _, _, _, err := ReadSpec(specPath, nil, 4); err == nil {
		t.Fatal("expected oversized regular file to fail")
	}
	if _, _, _, err := ReadSpec("-", strings.NewReader("12345"), 4); err == nil {
		t.Fatal("expected oversized stdin to fail")
	}

	// Symlink, directory, missing file, empty path, nil stdin, bad limits rejected.
	linkPath := filepath.Join(dir, "link.json")
	if err := os.Symlink(specPath, linkPath); err != nil {
		t.Fatal(err)
	}
	var nilFile *os.File
	cases := []struct {
		name     string
		path     string
		stdin    io.Reader
		maxBytes int64
	}{
		{"symlink", linkPath, nil, 1024},
		{"directory", dir, nil, 1024},
		{"missing", filepath.Join(dir, "nope.json"), nil, 1024},
		{"empty_path", "", nil, 1024},
		{"nil_stdin", "-", nil, 1024},
		{"typed_nil_file", "-", nilFile, 1024},
		{"zero_limit", specPath, nil, 0},
		{"neg_limit", specPath, nil, -1},
		{"maxint_limit", specPath, nil, int64(math.MaxInt)},
	}
	for _, tc := range cases {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			if _, _, _, err := ReadSpec(tc.path, tc.stdin, tc.maxBytes); err == nil {
				t.Fatalf("ReadSpec(%q, limit=%d) succeeded, want error", tc.path, tc.maxBytes)
			}
		})
	}
}
