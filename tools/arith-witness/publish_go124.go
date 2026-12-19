//go:build !linux && !go1.25

package main

import (
	"os"
	"path/filepath"
)

// Go 1.24 has no root-relative publish operations. The caller rechecks
// path ancestry and directory identity immediately before publication.
func publishCertificate(root *os.Root, temp, name string, replace bool) error {
	src := filepath.Join(root.Name(), temp)
	dst := filepath.Join(root.Name(), name)
	if replace {
		return os.Rename(src, dst)
	}
	return os.Link(src, dst)
}
