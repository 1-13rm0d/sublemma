//go:build linux && !go1.25

package safefile

import (
	"fmt"
	"os"
	"path/filepath"
)

const atomicPublishSupported = true

func publish(root *os.Root, temp, name string, replace bool) error {
	dir, err := root.Open(".")
	if err != nil {
		return err
	}
	defer dir.Close()

	dirInfo, err := dir.Stat()
	if err != nil {
		return err
	}
	// Go 1.24 lacks os.Root.Link and os.Root.Rename; anchor both leaf names
	// through procfs only after verifying /proc/self/fd/<fd> resolves to dir.
	procDir := fmt.Sprintf("/proc/self/fd/%d", dir.Fd())
	procInfo, err := os.Stat(procDir)
	if err != nil {
		return fmt.Errorf("procfs dirfd unavailable for %s: %w", procDir, err)
	}
	if !os.SameFile(dirInfo, procInfo) {
		return fmt.Errorf("procfs dirfd identity mismatch: %s", procDir)
	}
	stagedPath := filepath.Join(procDir, temp)
	targetPath := filepath.Join(procDir, name)
	if replace {
		return os.Rename(stagedPath, targetPath)
	}
	return os.Link(stagedPath, targetPath)
}
