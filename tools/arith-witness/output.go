package main

import (
	"crypto/rand"
	"encoding/hex"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"syscall"
)

type destination struct {
	path string
	dirs []os.FileInfo
	file os.FileInfo
}

func inspectDestination(path, inputPath string, input os.FileInfo, force bool) (*destination, error) {
	for _, part := range strings.Split(path, string(filepath.Separator)) {
		if part == ".." {
			return nil, fmt.Errorf("output path may not contain ..")
		}
	}
	if strings.HasSuffix(path, string(filepath.Separator)) || filepath.Base(path) == "." {
		return nil, fmt.Errorf("output requires a file name")
	}
	abs, err := filepath.Abs(path)
	if err != nil {
		return nil, err
	}
	if abs == inputPath {
		return nil, fmt.Errorf("output aliases the spec input")
	}
	d := &destination{path: abs}
	for dir := filepath.Dir(abs); ; dir = filepath.Dir(dir) {
		info, err := os.Lstat(dir)
		if err != nil {
			return nil, err
		}
		if !info.IsDir() {
			return nil, fmt.Errorf("%s: output ancestor must be a real directory", dir)
		}
		d.dirs = append(d.dirs, info)
		if dir == filepath.Dir(dir) {
			break
		}
	}
	info, err := os.Lstat(abs)
	if errors.Is(err, os.ErrNotExist) {
		return d, nil
	}
	if err != nil {
		return nil, err
	}
	if input != nil && os.SameFile(info, input) {
		return nil, fmt.Errorf("output aliases the spec input")
	}
	stat, ok := info.Sys().(*syscall.Stat_t)
	if !info.Mode().IsRegular() || !ok || stat.Nlink != 1 {
		return nil, fmt.Errorf("%s: output must be a regular, singly linked file", abs)
	}
	if !force {
		return nil, fmt.Errorf("%s already exists (use -force to replace)", abs)
	}
	d.file = info
	return d, nil
}

func sameOptionalFile(a, b os.FileInfo) bool {
	if a == nil || b == nil {
		return a == nil && b == nil
	}
	return os.SameFile(a, b)
}

func writeCertificate(path, inputPath string, input os.FileInfo, force bool, content string) error {
	before, err := inspectDestination(path, inputPath, input, force)
	if err != nil {
		return err
	}
	root, err := os.OpenRoot(filepath.Dir(before.path))
	if err != nil {
		return err
	}
	defer root.Close()
	dir, err := root.Stat(".")
	if err != nil {
		return err
	}
	if !os.SameFile(dir, before.dirs[0]) {
		return fmt.Errorf("output directory changed")
	}
	var nonce [16]byte
	if _, err := rand.Read(nonce[:]); err != nil {
		return err
	}
	temp := ".arith-witness-" + hex.EncodeToString(nonce[:])
	f, err := root.OpenFile(temp, os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0o600)
	if err != nil {
		return err
	}
	defer root.Remove(temp)
	defer f.Close()
	if _, err := f.WriteString(content); err != nil {
		return err
	}
	if err := f.Sync(); err != nil {
		return err
	}
	tempInfo, err := f.Stat()
	if err != nil {
		return err
	}
	if err := f.Close(); err != nil {
		return err
	}
	after, err := inspectDestination(path, inputPath, input, force)
	if err != nil {
		return err
	}
	if len(after.dirs) != len(before.dirs) {
		return fmt.Errorf("output ancestry changed")
	}
	for i, info := range after.dirs {
		if !os.SameFile(info, before.dirs[i]) {
			return fmt.Errorf("output ancestry changed")
		}
	}
	if !sameOptionalFile(before.file, after.file) {
		return fmt.Errorf("output file changed")
	}
	name := filepath.Base(after.path)
	actual, err := root.Lstat(name)
	if err != nil && !errors.Is(err, os.ErrNotExist) {
		return err
	}
	if !sameOptionalFile(actual, after.file) {
		return fmt.Errorf("output file changed")
	}
	staged, err := root.Lstat(temp)
	if err != nil {
		return err
	}
	stat, ok := staged.Sys().(*syscall.Stat_t)
	if !os.SameFile(staged, tempInfo) || !ok || stat.Nlink != 1 {
		return fmt.Errorf("temporary output changed")
	}
	return publishCertificate(root, temp, name, force && after.file != nil)
}
