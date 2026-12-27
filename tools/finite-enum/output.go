package main

import (
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"syscall"
)

type destination struct {
	path    string
	parents []pathIdentity
	input   pathIdentity
	initial os.FileInfo
	force   bool
}

type pathIdentity struct {
	path string
	info os.FileInfo
}

func newDestination(path string, input pathIdentity, force bool) (*destination, error) {
	if !filepath.IsAbs(path) {
		cwd, err := os.Getwd()
		if err != nil {
			return nil, err
		}
		// Preserve components until checked, including components before '..'.
		path = cwd + string(filepath.Separator) + path
	}
	components := strings.Split(path, string(filepath.Separator))
	name := components[len(components)-1]
	if name == "" || name == "." || name == ".." {
		return nil, errors.New("emit path must name a file")
	}
	out := &destination{input: input, force: force}
	dir := string(filepath.Separator)
	for _, part := range components[1 : len(components)-1] {
		if part == "" || part == "." {
			continue
		}
		dir = filepath.Join(dir, part)
		info, err := os.Lstat(dir)
		if err != nil {
			return nil, err
		}
		if !info.IsDir() {
			return nil, fmt.Errorf("%s: emit ancestor must be a real directory", dir)
		}
		out.parents = append(out.parents, pathIdentity{dir, info})
	}
	out.path = filepath.Join(dir, name)
	info, err := out.inspect()
	if err != nil {
		return nil, err
	}
	out.initial = info
	return out, nil
}

func (d *destination) inspect() (os.FileInfo, error) {
	if d.path == d.input.path {
		return nil, fmt.Errorf("%s: output aliases input", d.path)
	}
	for _, parent := range d.parents {
		info, err := os.Lstat(parent.path)
		if err != nil {
			return nil, err
		}
		if !info.IsDir() || !os.SameFile(parent.info, info) {
			return nil, fmt.Errorf("%s: emit ancestor changed", parent.path)
		}
	}
	info, err := os.Lstat(d.path)
	if errors.Is(err, os.ErrNotExist) {
		return nil, nil
	}
	if err != nil {
		return nil, err
	}
	stat, ok := info.Sys().(*syscall.Stat_t)
	if !info.Mode().IsRegular() || !ok || stat.Nlink != 1 {
		return nil, fmt.Errorf("%s: refusing symlink, hardlink or nonregular output", d.path)
	}
	if d.input.info != nil && os.SameFile(info, d.input.info) {
		return nil, fmt.Errorf("%s: output aliases input", d.path)
	}
	if !d.force {
		return nil, fmt.Errorf("%s: already exists (use -force to replace)", d.path)
	}
	return info, nil
}

func (d *destination) check() error {
	info, err := d.inspect()
	if err != nil {
		return err
	}
	if (info == nil) != (d.initial == nil) || (info != nil && !os.SameFile(info, d.initial)) {
		return fmt.Errorf("%s: emit destination changed", d.path)
	}
	return nil
}

func (d *destination) write(content string) error {
	if err := d.check(); err != nil {
		return err
	}
	f, err := os.CreateTemp(filepath.Dir(d.path), ".finite-enum-*")
	if err != nil {
		return err
	}
	defer os.Remove(f.Name())
	defer f.Close()
	if _, err := f.WriteString(content); err != nil {
		return err
	}
	if err := f.Sync(); err != nil {
		return err
	}
	if err := f.Close(); err != nil {
		return err
	}
	if err := d.check(); err != nil {
		return err
	}
	if d.initial != nil {
		return os.Rename(f.Name(), d.path)
	}
	// A concurrent creator makes Link fail instead of overwriting its file.
	return os.Link(f.Name(), d.path)
}
