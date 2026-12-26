package safefile

import (
	"crypto/rand"
	"encoding/hex"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"
)

// PublishOptions controls how PublishAtomic creates or replaces a file.
type PublishOptions struct {
	// Force permits replacing an existing regular file with exactly one link.
	Force bool
	// IntersectMode limits replacement permissions to those already present.
	IntersectMode bool
	// Mode sets the published file's mode. Zero uses 0o644.
	Mode os.FileMode
	// TempPrefix is a filename prefix. Empty uses ".safefile-tmp-".
	TempPrefix string
	// NoAliasPaths names input files that the destination must not alias.
	// Each path other than the destination itself must be stat-able.
	NoAliasPaths []string
	// NoAliasInfos identifies open inputs, such as redirected stdin.
	NoAliasInfos []os.FileInfo
}

var errPublishUnsupported = errors.New("safe file publication on this platform requires Go 1.25 or newer")

// PublishAtomic stages and syncs data in the destination's existing directory.
// It creates the destination with a no-clobber hard link or, if Force is set
// and a destination already exists, replaces it with an atomic rename.
// Callers must control changes to the staging entry in the destination
// directory. Force checks the destination before an unconditional rename.
func PublishAtomic(path string, data []byte, opts PublishOptions) error {
	if !atomicPublishSupported {
		return errPublishUnsupported
	}
	absPath, err := validateSafeFilePath(path)
	if err != nil {
		return err
	}
	if opts.Mode == 0 {
		opts.Mode = 0o644
	} else if opts.Mode&^os.ModePerm != 0 {
		return errors.New("publication mode must contain permission bits only")
	}
	if opts.TempPrefix == "" {
		opts.TempPrefix = ".safefile-tmp-"
	}
	sep := string(filepath.Separator)
	if strings.Contains(opts.TempPrefix, sep) || strings.ContainsRune(opts.TempPrefix, 0) {
		return errors.New("publication temp prefix must be a filename prefix")
	}

	parent, name := filepath.Dir(absPath), filepath.Base(absPath)
	dirs, err := publishAncestors(parent)
	if err != nil {
		return err
	}
	root, err := os.OpenRoot(parent)
	if err != nil {
		return err
	}
	defer root.Close()
	dir, err := root.Stat(".")
	if err != nil {
		return err
	}
	if !os.SameFile(dir, dirs[len(dirs)-1]) {
		return fmt.Errorf("publication directory changed: %s", parent)
	}
	return publishAtomicInRoot(root, absPath, parent, name, dirs, data, opts)
}

func validateSafeFilePath(path string) (string, error) {
	sep := string(filepath.Separator)
	if path == "" || strings.HasSuffix(path, sep) || filepath.Base(path) == "." || strings.ContainsRune(path, 0) {
		return "", errors.New("publication path requires a file name")
	}
	for _, part := range strings.Split(path, sep) {
		if part == ".." {
			return "", errors.New("publication path may not contain ..")
		}
	}
	return filepath.Abs(path)
}

func publishAtomicInRoot(root *os.Root, path, parent, name string, dirs []os.FileInfo, data []byte, opts PublishOptions) error {
	if opts.Mode == 0 {
		opts.Mode = 0o644
	} else if opts.Mode&^os.ModePerm != 0 {
		return errors.New("publication mode must contain permission bits only")
	}
	if opts.TempPrefix == "" {
		opts.TempPrefix = ".safefile-tmp-"
	}
	sep := string(filepath.Separator)
	if strings.Contains(opts.TempPrefix, sep) || strings.ContainsRune(opts.TempPrefix, 0) {
		return errors.New("publication temp prefix must be a filename prefix")
	}

	before, err := inspectPublishLeaf(root.Lstat, name)
	if err != nil {
		return err
	}
	if err := checkPublishAliases(path, before, opts); err != nil {
		return err
	}
	if before != nil && !opts.Force {
		return &os.PathError{Op: "publish", Path: path, Err: os.ErrExist}
	}

	var nonce [16]byte
	if _, err := rand.Read(nonce[:]); err != nil {
		return err
	}
	temp := opts.TempPrefix + hex.EncodeToString(nonce[:])
	if strings.EqualFold(temp, name) {
		return fmt.Errorf("publication temp name matches destination: %s", path)
	}
	f, err := root.OpenFile(temp, os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0o600)
	if err != nil {
		return err
	}
	defer f.Close()
	staged, err := f.Stat()
	if err != nil {
		return err
	}
	renamed := false
	defer func() {
		if !renamed {
			if info, err := root.Lstat(temp); err == nil && os.SameFile(info, staged) {
				_ = root.Remove(temp)
			}
		}
	}()
	if _, err := f.Write(data); err != nil {
		return err
	}
	if before != nil && opts.IntersectMode {
		opts.Mode &= before.Mode().Perm()
	}
	if err := f.Chmod(opts.Mode); err != nil {
		return err
	}
	if err := f.Sync(); err != nil {
		return err
	}
	if err := f.Close(); err != nil {
		return err
	}

	actual, err := inspectPublishLeaf(root.Lstat, temp)
	if err != nil {
		return err
	}
	if !os.SameFile(actual, staged) {
		return fmt.Errorf("publication temp file changed: %s", path)
	}
	if err := verifyPublishTarget(root, path, parent, name, dirs, before, opts); err != nil {
		return err
	}
	replace := opts.Force && before != nil
	if err := publish(root, temp, name, replace); err != nil {
		return fmt.Errorf("publish %s: %w", path, err)
	}
	renamed = replace
	return nil
}

func ensureDirRoot(parent string, dirPerm os.FileMode) (*os.Root, []os.FileInfo, error) {
	if parent == "" || !filepath.IsAbs(parent) {
		return nil, nil, fmt.Errorf("directory path must be absolute: %q", parent)
	}
	if dirPerm == 0 {
		dirPerm = 0o755
	} else if dirPerm&^os.ModePerm != 0 {
		return nil, nil, errors.New("directory mode must contain permission bits only")
	}
	parent = filepath.Clean(parent)
	sep := string(filepath.Separator)
	vol := filepath.VolumeName(parent)
	rest := strings.TrimPrefix(parent, vol)
	if !strings.HasPrefix(rest, sep) {
		return nil, nil, fmt.Errorf("directory path must be absolute: %q", parent)
	}
	base := vol + sep
	rest = strings.TrimPrefix(rest, sep)

	baseInfo, err := os.Lstat(base)
	if err != nil {
		return nil, nil, fmt.Errorf("lstat %s: %w", base, err)
	}
	if !baseInfo.IsDir() {
		return nil, nil, fmt.Errorf("publication ancestor must be a real directory: %s", base)
	}
	dirs := []os.FileInfo{baseInfo}
	existingBase := base

	var parts []string
	if rest != "" {
		parts = strings.Split(rest, sep)
	}

	missingIdx := len(parts)
	cur := base
	for i, part := range parts {
		if part == "" || part == "." {
			continue
		}
		if part == ".." {
			return nil, nil, fmt.Errorf("directory path may not contain ..: %s", parent)
		}
		cur = filepath.Join(cur, part)
		info, err := os.Lstat(cur)
		if err != nil {
			if errors.Is(err, os.ErrNotExist) {
				missingIdx = i
				break
			}
			return nil, nil, fmt.Errorf("lstat %s: %w", cur, err)
		}
		if !info.IsDir() {
			return nil, nil, fmt.Errorf("publication ancestor must be a real directory: %s", cur)
		}
		dirs = append(dirs, info)
		existingBase = cur
	}

	root, err := os.OpenRoot(existingBase)
	if err != nil {
		return nil, nil, fmt.Errorf("open root %s: %w", existingBase, err)
	}
	rootInfo, err := root.Stat(".")
	if err != nil {
		_ = root.Close()
		return nil, nil, fmt.Errorf("stat root %s: %w", existingBase, err)
	}
	if !os.SameFile(rootInfo, dirs[len(dirs)-1]) {
		_ = root.Close()
		return nil, nil, fmt.Errorf("publication directory changed: %s", existingBase)
	}

	for _, part := range parts[missingIdx:] {
		if part == "" || part == "." {
			continue
		}
		if part == ".." {
			_ = root.Close()
			return nil, nil, fmt.Errorf("directory path may not contain ..: %s", parent)
		}
		if err := root.Mkdir(part, dirPerm); err != nil && !errors.Is(err, os.ErrExist) {
			_ = root.Close()
			return nil, nil, fmt.Errorf("mkdir %s in %s: %w", part, existingBase, err)
		}
		info, err := root.Lstat(part)
		if err != nil {
			_ = root.Close()
			return nil, nil, fmt.Errorf("lstat %s: %w", filepath.Join(existingBase, part), err)
		}
		if !info.IsDir() {
			_ = root.Close()
			return nil, nil, fmt.Errorf("publication ancestor must be a real directory: %s", filepath.Join(existingBase, part))
		}
		nextRoot, err := root.OpenRoot(part)
		if err != nil {
			_ = root.Close()
			return nil, nil, fmt.Errorf("open root %s: %w", filepath.Join(existingBase, part), err)
		}
		nextInfo, err := nextRoot.Stat(".")
		if err != nil {
			_ = nextRoot.Close()
			_ = root.Close()
			return nil, nil, fmt.Errorf("stat root %s: %w", filepath.Join(existingBase, part), err)
		}
		if !os.SameFile(nextInfo, info) {
			_ = nextRoot.Close()
			_ = root.Close()
			return nil, nil, fmt.Errorf("publication directory changed: %s", filepath.Join(existingBase, part))
		}
		if err := root.Close(); err != nil {
			_ = nextRoot.Close()
			return nil, nil, fmt.Errorf("close root %s: %w", existingBase, err)
		}
		root = nextRoot
		existingBase = filepath.Join(existingBase, part)
		dirs = append(dirs, nextInfo)
	}

	return root, dirs, nil
}

func verifyAncestorsUnchanged(parent string, dirs []os.FileInfo) error {
	after, err := publishAncestors(parent)
	if err != nil {
		return err
	}
	if len(after) != len(dirs) {
		return fmt.Errorf("publication ancestry changed: %s", parent)
	}
	for i, dir := range after {
		if !os.SameFile(dir, dirs[i]) {
			return fmt.Errorf("publication ancestry changed: %s", parent)
		}
	}
	return nil
}

func publishAncestors(parent string) ([]os.FileInfo, error) {
	var dirs []os.FileInfo
	sep := string(filepath.Separator)
	dir := sep
	for _, part := range strings.Split(parent, sep) {
		// The leading empty component is the filesystem root.
		dir = filepath.Join(dir, part)
		info, err := os.Lstat(dir)
		if err != nil {
			return nil, err
		}
		if !info.IsDir() {
			return nil, fmt.Errorf("publication ancestor must be a real directory: %s", dir)
		}
		dirs = append(dirs, info)
		if dir == parent {
			break
		}
	}
	return dirs, nil
}

func inspectPublishLeaf(lstat func(string) (os.FileInfo, error), name string) (os.FileInfo, error) {
	info, err := lstat(name)
	if errors.Is(err, os.ErrNotExist) {
		return nil, nil
	}
	if err != nil {
		return nil, err
	}
	if !info.Mode().IsRegular() || !hasSingleHardLink(info) {
		return nil, fmt.Errorf("publication file must be regular and singly linked: %s", name)
	}
	return info, nil
}

func checkPublishAliases(path string, dest os.FileInfo, opts PublishOptions) error {
	for _, alias := range opts.NoAliasPaths {
		abs, err := filepath.Abs(alias)
		if err != nil {
			return err
		}
		if abs == path {
			return fmt.Errorf("publication path aliases input: %s", alias)
		}
		// Stat the original spelling so symlinks followed by .. resolve as the OS sees them.
		input, err := os.Stat(alias)
		if err != nil {
			return fmt.Errorf("stat publication input %s: %w", alias, err)
		}
		if os.SameFile(dest, input) {
			return fmt.Errorf("publication path aliases input: %s", alias)
		}
	}
	for _, input := range opts.NoAliasInfos {
		if os.SameFile(dest, input) {
			return fmt.Errorf("publication path aliases input file info: %s", path)
		}
	}
	return nil
}

func verifyPublishTarget(root *os.Root, path, parent, name string, dirs []os.FileInfo, before os.FileInfo, opts PublishOptions) error {
	if err := checkPublishAliases(path, before, opts); err != nil {
		return err
	}
	if err := verifyAncestorsUnchanged(parent, dirs); err != nil {
		return err
	}
	current, err := inspectPublishLeaf(root.Lstat, name)
	if err != nil {
		return err
	}
	if opts.IntersectMode && current != nil && before != nil && current.Mode().Perm() != before.Mode().Perm() {
		return fmt.Errorf("publication permissions changed: %s", path)
	}
	if (current == nil && before == nil) || os.SameFile(current, before) {
		return nil
	}
	if before == nil {
		return &os.PathError{Op: "publish", Path: path, Err: os.ErrExist}
	}
	return fmt.Errorf("publication destination changed: %s", path)
}
