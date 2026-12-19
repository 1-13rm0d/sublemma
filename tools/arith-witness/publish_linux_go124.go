//go:build linux && !go1.25

package main

import (
	"fmt"
	"os"
	"path/filepath"
)

func publishCertificate(root *os.Root, temp, name string, replace bool) error {
	dir, err := root.Open(".")
	if err != nil {
		return err
	}
	defer dir.Close()
	// Go 1.24 lacks Root.Link and Root.Rename. procfs pins each
	// path to the opened directory; failure to access it is fatal.
	base := fmt.Sprintf("/proc/self/fd/%d", dir.Fd())
	src, dst := filepath.Join(base, temp), filepath.Join(base, name)
	if replace {
		return os.Rename(src, dst)
	}
	return os.Link(src, dst)
}
