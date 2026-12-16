//go:build unix && go1.25

package safefile

import "os"

const atomicPublishSupported = true

func publish(root *os.Root, temp, name string, replace bool) error {
	if replace {
		return root.Rename(temp, name)
	}
	return root.Link(temp, name)
}
