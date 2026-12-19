//go:build go1.25

package main

import "os"

func publishCertificate(root *os.Root, temp, name string, replace bool) error {
	if replace {
		return root.Rename(temp, name)
	}
	return root.Link(temp, name)
}
