// Package safefile provides shared fail-closed POSIX file-store primitives:
// symlink-safe bounded reads (O_NOFOLLOW), lstat-verified directory listing,
// sidecar flock locking, FD-pinned atomic writes, input/output alias guards,
// newline-safe JSONL appends, and terminal/bidi field sanitization and escaping.
package safefile

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"math"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"syscall"
	"unicode"
	"unicode/utf8"
)

// Lock holds an exclusive advisory flock on a regular sidecar lock file.
type Lock struct {
	file   *os.File
	locked bool
}

// AcquireLock creates/opens lockPath without following symlinks, verifies it is
// a regular file, and acquires an exclusive flock (retrying on EINTR).
func AcquireLock(lockPath string) (*Lock, error) {
	if strings.TrimSpace(lockPath) == "" {
		return nil, errors.New("lock path is required")
	}
	if err := os.MkdirAll(filepath.Dir(lockPath), 0o755); err != nil {
		return nil, fmt.Errorf("mkdir lock parent %s: %w", lockPath, err)
	}
	f, err := os.OpenFile(lockPath, os.O_CREATE|os.O_RDWR|syscall.O_NOFOLLOW|syscall.O_NONBLOCK, 0o600)
	if err != nil {
		return nil, fmt.Errorf("open lock %s: %w", lockPath, err)
	}
	info, err := f.Stat()
	if err != nil {
		_ = f.Close()
		return nil, fmt.Errorf("stat lock %s: %w", lockPath, err)
	}
	if !info.Mode().IsRegular() {
		_ = f.Close()
		return nil, fmt.Errorf("lock %s is not a regular file", lockPath)
	}
	if err := flockExclusive(int(f.Fd())); err != nil {
		_ = f.Close()
		return nil, fmt.Errorf("flock %s: %w", lockPath, err)
	}
	return &Lock{file: f, locked: true}, nil
}

func flockExclusive(fd int) error {
	for {
		err := syscall.Flock(fd, syscall.LOCK_EX)
		if err == nil {
			return nil
		}
		if !errors.Is(err, syscall.EINTR) {
			return err
		}
	}
}

func flockUnlock(fd int) error {
	for {
		err := syscall.Flock(fd, syscall.LOCK_UN)
		if err == nil {
			return nil
		}
		if !errors.Is(err, syscall.EINTR) {
			return err
		}
	}
}

// Release unlocks and closes the underlying lock file. Safe to call multiple times.
func (l *Lock) Release() error {
	if l == nil || l.file == nil {
		return nil
	}
	var firstErr error
	if l.locked {
		if err := flockUnlock(int(l.file.Fd())); err != nil {
			firstErr = err
		}
		l.locked = false
	}
	if err := l.file.Close(); err != nil && firstErr == nil {
		firstErr = err
	}
	l.file = nil
	return firstErr
}

// ReadRegularBounded reads a regular file without following symlinks, rejecting
// files larger than maxBytes. Returns (nil, false, nil) if the path does not exist.
func ReadRegularBounded(path string, maxBytes int64, label string) ([]byte, bool, error) {
	if maxBytes <= 0 || maxBytes == math.MaxInt64 {
		return nil, false, fmt.Errorf("%s maxBytes must be in (0, MaxInt64)", label)
	}
	f, err := os.OpenFile(path, os.O_RDONLY|syscall.O_NOFOLLOW|syscall.O_NONBLOCK, 0)
	if errors.Is(err, os.ErrNotExist) {
		return nil, false, nil
	}
	if err != nil {
		return nil, false, fmt.Errorf("open %s %s: %w", label, path, err)
	}
	defer f.Close()
	info, err := f.Stat()
	if err != nil {
		return nil, false, fmt.Errorf("stat %s %s: %w", label, path, err)
	}
	if !info.Mode().IsRegular() {
		return nil, false, fmt.Errorf("%s %s must be a regular file (not symlink or directory)", label, path)
	}
	if info.Size() > maxBytes {
		return nil, false, fmt.Errorf("%s %s exceeds %d bytes", label, path, maxBytes)
	}
	raw, err := io.ReadAll(io.LimitReader(f, maxBytes+1))
	if err != nil {
		return nil, false, fmt.Errorf("read %s %s: %w", label, path, err)
	}
	if int64(len(raw)) > maxBytes {
		return nil, false, fmt.Errorf("%s %s exceeds %d bytes", label, path, maxBytes)
	}
	return raw, true, nil
}

// ReadSpec reads a bounded spec from path (or stdin when path == "-"),
// refusing symlinks, non-regular files, and inputs larger than maxBytes.
// For regular files, it also returns the resolved absolute path and FileInfo
// so callers can pass NoAliasPaths/NoAliasInfos to PublishAtomic. When path is
// "-" and stdin is an *os.File, its FileInfo is also returned for alias checks.
func ReadSpec(path string, stdin io.Reader, maxBytes int64) ([]byte, string, os.FileInfo, error) {
	if maxBytes <= 0 || maxBytes >= int64(math.MaxInt) {
		return nil, "", nil, fmt.Errorf("spec max-bytes must be in (0, %d)", int64(math.MaxInt))
	}
	if path == "" {
		return nil, "", nil, errors.New("spec path is empty")
	}
	var (
		inputPath string
		inputInfo os.FileInfo
		reader    io.Reader
	)
	if path != "-" {
		f, err := os.OpenFile(path, os.O_RDONLY|syscall.O_NOFOLLOW|syscall.O_NONBLOCK, 0)
		if err != nil {
			return nil, "", nil, err
		}
		defer f.Close()
		inputInfo, err = f.Stat()
		if err != nil {
			return nil, "", nil, err
		}
		if !inputInfo.Mode().IsRegular() {
			return nil, "", nil, errors.New("spec must be a regular file")
		}
		if inputInfo.Size() > maxBytes {
			return nil, "", nil, fmt.Errorf("spec exceeds max-bytes (%d)", maxBytes)
		}
		inputPath, err = filepath.EvalSymlinks(path)
		if err == nil {
			inputPath, err = filepath.Abs(inputPath)
		}
		if err != nil {
			return nil, "", nil, err
		}
		reader = f
	} else {
		if stdin == nil {
			return nil, "", nil, errors.New("stdin reader is nil")
		}
		if file, ok := stdin.(*os.File); ok {
			if file == nil {
				return nil, "", nil, errors.New("stdin reader is nil")
			}
			var err error
			inputInfo, err = file.Stat()
			if err != nil {
				return nil, "", nil, err
			}
		}
		reader = stdin
	}
	raw, err := io.ReadAll(io.LimitReader(reader, maxBytes+1))
	if err != nil {
		return nil, "", nil, err
	}
	if int64(len(raw)) > maxBytes {
		return nil, "", nil, fmt.Errorf("spec exceeds max-bytes (%d)", maxBytes)
	}
	return raw, inputPath, inputInfo, nil
}

// WriteAtomic writes data to a temporary file inside path's FD-pinned parent
// directory (creating missing parent directories without following symlinks),
// sets perm, fsyncs, closes, and atomically publishes over path while refusing
// symlinked ancestors, symlinks, non-regular targets, and multi-link files.
// If perm is 0, 0o644 is used; non-permission mode bits are rejected.
func WriteAtomic(path string, data []byte, perm os.FileMode) error {
	if !atomicPublishSupported {
		return errPublishUnsupported
	}
	if perm&^os.ModePerm != 0 {
		return errors.New("write mode must contain permission bits only")
	}
	absPath, err := validateSafeFilePath(path)
	if err != nil {
		return err
	}
	parent, name := filepath.Dir(absPath), filepath.Base(absPath)
	root, dirs, err := ensureDirRoot(parent, 0o755)
	if err != nil {
		return fmt.Errorf("open parent for %s: %w", path, err)
	}
	defer root.Close()
	return publishAtomicInRoot(root, absPath, parent, name, dirs, data, PublishOptions{
		Force: true,
		Mode:  perm,
	})
}

// RejectAlias fails closed if inputPath and outputPath refer to the same file
// (lexically after filepath.Abs, through symlinks or parent symlinks, or via
// hard links checked with os.SameFile). Both paths must be non-empty and free
// of NUL bytes, and inputPath must be stat-able. A missing outputPath
// (os.ErrNotExist) is allowed when it does not lexically alias inputPath; any
// other stat error fails closed.
func RejectAlias(inputPath, outputPath string) error {
	if inputPath == "" || outputPath == "" {
		return errors.New("input and output paths are required")
	}
	if strings.ContainsRune(inputPath, 0) || strings.ContainsRune(outputPath, 0) {
		return errors.New("paths must not contain NUL bytes")
	}
	absIn, err := filepath.Abs(inputPath)
	if err != nil {
		return fmt.Errorf("resolve input path %s: %w", inputPath, err)
	}
	absOut, err := filepath.Abs(outputPath)
	if err != nil {
		return fmt.Errorf("resolve output path %s: %w", outputPath, err)
	}
	if absIn == absOut {
		return fmt.Errorf("output path %s aliases input %s", outputPath, inputPath)
	}
	// Stat the original spellings so symlinks followed by ".." resolve as the OS sees them.
	inInfo, err := os.Stat(inputPath)
	if err != nil {
		return fmt.Errorf("stat input %s: %w", inputPath, err)
	}
	outInfo, err := os.Stat(outputPath)
	if err != nil {
		if errors.Is(err, os.ErrNotExist) {
			return nil
		}
		return fmt.Errorf("stat output %s: %w", outputPath, err)
	}
	if os.SameFile(inInfo, outInfo) {
		return fmt.Errorf("output path %s aliases input %s", outputPath, inputPath)
	}
	return nil
}

// AppendJSONL marshals v as a single compact JSON line and appends it to path
// inside an FD-pinned parent directory, rejecting symlinked ancestors,
// symlinks, non-regular targets, and multi-link files. Under an exclusive
// flock, if an existing non-empty file does not end with '\n', a leading '\n'
// is prepended in the same write so both the previous and newly appended
// records remain valid JSON lines. Missing parent directories are created
// without following symlinks (0o700 for owner-only perm, 0o755 otherwise).
// If perm is 0, 0o600 is used; non-permission mode bits are rejected.
func AppendJSONL(path string, v any, perm os.FileMode) error {
	if perm == 0 {
		perm = 0o600
	} else if perm&^os.ModePerm != 0 {
		return errors.New("append mode must contain permission bits only")
	}
	absPath, err := validateSafeFilePath(path)
	if err != nil {
		return err
	}
	payload, err := json.Marshal(v)
	if err != nil {
		return fmt.Errorf("marshal jsonl record: %w", err)
	}
	if bytes.IndexAny(payload, "\r\n") >= 0 {
		return errors.New("marshaled jsonl record contains raw newline")
	}
	line := make([]byte, len(payload)+1)
	copy(line, payload)
	line[len(payload)] = '\n'

	dirPerm := os.FileMode(0o700)
	if perm&0o077 != 0 {
		dirPerm = 0o755
	}
	parent, name := filepath.Dir(absPath), filepath.Base(absPath)
	root, dirs, err := ensureDirRoot(parent, dirPerm)
	if err != nil {
		return fmt.Errorf("open parent for %s: %w", path, err)
	}
	defer root.Close()

	f, err := openAppendFileInRoot(root, name, perm)
	if err != nil {
		return fmt.Errorf("open jsonl %s: %w", path, err)
	}

	locked := false
	closed := false
	defer func() {
		if locked && !closed {
			_ = flockUnlock(int(f.Fd()))
			locked = false
		}
		if !closed {
			_ = f.Close()
			closed = true
		}
	}()

	// Verify regular singly-linked file before blocking on flock (e.g. raced FIFO).
	preLockInfo, err := f.Stat()
	if err != nil {
		return fmt.Errorf("stat jsonl %s: %w", path, err)
	}
	if !preLockInfo.Mode().IsRegular() || !hasSingleHardLink(preLockInfo) {
		return fmt.Errorf("jsonl %s must be a regular singly-linked file", path)
	}

	if err := flockExclusive(int(f.Fd())); err != nil {
		return fmt.Errorf("flock jsonl %s: %w", path, err)
	}
	locked = true

	if err := verifyAncestorsUnchanged(parent, dirs); err != nil {
		return fmt.Errorf("verify parent for %s: %w", path, err)
	}
	openedInfo, err := f.Stat()
	if err != nil {
		return fmt.Errorf("stat jsonl %s: %w", path, err)
	}
	namedInfo, err := root.Lstat(name)
	if err != nil {
		return fmt.Errorf("lstat jsonl %s: %w", path, err)
	}
	if !openedInfo.Mode().IsRegular() || !namedInfo.Mode().IsRegular() ||
		!hasSingleHardLink(openedInfo) || !hasSingleHardLink(namedInfo) ||
		!os.SameFile(openedInfo, namedInfo) {
		return fmt.Errorf("jsonl %s changed or is not a regular singly-linked file", path)
	}

	toWrite := line
	if size := openedInfo.Size(); size > 0 {
		var last [1]byte
		n, rerr := f.ReadAt(last[:], size-1)
		if rerr != nil && !errors.Is(rerr, io.EOF) {
			return fmt.Errorf("read trailing byte of %s: %w", path, rerr)
		}
		if n != 1 {
			return fmt.Errorf("read trailing byte of %s: short read (%d bytes)", path, n)
		}
		if last[0] != '\n' {
			toWrite = make([]byte, 1+len(line))
			toWrite[0] = '\n'
			copy(toWrite[1:], line)
		}
	}

	n, writeErr := f.Write(toWrite)
	if writeErr == nil && n != len(toWrite) {
		writeErr = io.ErrShortWrite
	}
	if writeErr == nil {
		writeErr = f.Sync()
	}
	unlockErr := flockUnlock(int(f.Fd()))
	locked = false
	closeErr := f.Close()
	closed = true

	if writeErr != nil {
		return fmt.Errorf("append jsonl %s: %w", path, writeErr)
	}
	if unlockErr != nil {
		return fmt.Errorf("unlock jsonl %s: %w", path, unlockErr)
	}
	if closeErr != nil {
		return fmt.Errorf("close jsonl %s: %w", path, closeErr)
	}
	return nil
}

func openAppendFileInRoot(root *os.Root, name string, perm os.FileMode) (*os.File, error) {
	for attempt := 0; attempt < 2; attempt++ {
		info, err := root.Lstat(name)
		if err == nil {
			if !info.Mode().IsRegular() {
				return nil, fmt.Errorf("%s is not a regular file", name)
			}
			if !hasSingleHardLink(info) {
				return nil, fmt.Errorf("%s is hard-linked", name)
			}
			f, err := root.OpenFile(name, os.O_RDWR|os.O_APPEND|syscall.O_NONBLOCK, 0)
			if err != nil {
				if errors.Is(err, os.ErrNotExist) && attempt == 0 {
					continue
				}
				return nil, err
			}
			return f, nil
		}
		if !errors.Is(err, os.ErrNotExist) {
			return nil, err
		}
		f, err := root.OpenFile(name, os.O_CREATE|os.O_EXCL|os.O_RDWR|os.O_APPEND|syscall.O_NONBLOCK, perm)
		if err != nil {
			if errors.Is(err, os.ErrExist) && attempt == 0 {
				continue
			}
			return nil, err
		}
		return f, nil
	}
	return nil, fmt.Errorf("%s changed concurrently while opening", name)
}

// WriteJSONAtomic marshals v as indented JSON with a trailing newline and
// writes it atomically to path with mode 0600.
func WriteJSONAtomic(path string, v any) error {
	raw, err := json.MarshalIndent(v, "", "  ")
	if err != nil {
		return err
	}
	raw = append(raw, '\n')
	return WriteAtomic(path, raw, 0o600)
}

// SanitizeField strips terminal control, format/bidi, and surrogate runes (Cc/Cf/Cs)
// and replaces each line/paragraph separator (CR/LF/Zl/Zp) with a space.
func SanitizeField(s string) string {
	var b strings.Builder
	b.Grow(len(s))
	for _, r := range s {
		switch {
		case r == '\r' || r == '\n' || unicode.Is(unicode.Zl, r) || unicode.Is(unicode.Zp, r):
			b.WriteByte(' ')
		case unicode.Is(unicode.Cc, r) || unicode.Is(unicode.Cf, r) || unicode.Is(unicode.Cs, r):
			continue
		default:
			b.WriteRune(r)
		}
	}
	return strings.TrimSpace(b.String())
}

// ReadDirsLstat lists sorted top-level subdirectory names in dir without
// following symlinks. It fails closed if dir is empty, unreadable, a symlink,
// or not a directory, and opens an os.Root verified against the O_NOFOLLOW
// directory descriptor via os.SameFile so each entry is checked with
// root.Lstat relative to the opened directory (never relying on DirEntry.Type()
// or DirEntry.IsDir(), which are unreliable on DT_UNKNOWN filesystems, and
// without re-resolving dir by path). Symlinks and non-directories are skipped;
// any entry Lstat error fails closed.
func ReadDirsLstat(dir string) ([]string, error) {
	if dir == "" {
		return nil, errors.New("directory path is required")
	}
	cleanDir := filepath.Clean(dir)
	f, err := os.OpenFile(cleanDir, os.O_RDONLY|syscall.O_NOFOLLOW|syscall.O_NONBLOCK, 0)
	if err != nil {
		return nil, fmt.Errorf("open dir %s: %w", dir, err)
	}
	defer f.Close()
	info, err := f.Stat()
	if err != nil {
		return nil, fmt.Errorf("stat dir %s: %w", dir, err)
	}
	if !info.IsDir() {
		return nil, fmt.Errorf("path %s is not a directory", dir)
	}
	root, err := os.OpenRoot(cleanDir)
	if err != nil {
		return nil, fmt.Errorf("open root %s: %w", dir, err)
	}
	defer root.Close()
	rootInfo, err := root.Stat(".")
	if err != nil {
		return nil, fmt.Errorf("stat root %s: %w", dir, err)
	}
	if !os.SameFile(info, rootInfo) {
		return nil, fmt.Errorf("dir %s changed while opening", dir)
	}
	entries, err := f.ReadDir(-1)
	if err != nil {
		return nil, fmt.Errorf("read dir %s: %w", dir, err)
	}
	dirs := make([]string, 0, len(entries))
	for _, e := range entries {
		name := e.Name()
		entryInfo, err := root.Lstat(name)
		if err != nil {
			return nil, fmt.Errorf("lstat %s: %w", filepath.Join(cleanDir, name), err)
		}
		if entryInfo.Mode()&os.ModeSymlink != 0 || !entryInfo.IsDir() {
			continue
		}
		dirs = append(dirs, name)
	}
	sort.Strings(dirs)
	return dirs, nil
}

// EscapeTerminalText returns s unchanged when it is valid UTF-8 containing
// only printable non-control runes (!unicode.IsControl(r) && unicode.IsPrint(r)).
// Otherwise — including invalid UTF-8, ASCII control bytes (< 0x20 or 0x7f),
// Unicode control runes, or non-printable runes — it returns strconv.Quote(s)
// to prevent terminal escape injection and log line forging.
func EscapeTerminalText(s string) string {
	if !utf8.ValidString(s) {
		return strconv.Quote(s)
	}
	for _, r := range s {
		if r < 0x20 || r == 0x7f || unicode.IsControl(r) || !unicode.IsPrint(r) {
			return strconv.Quote(s)
		}
	}
	return s
}
