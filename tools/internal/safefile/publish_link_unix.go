//go:build unix

package safefile

import (
	"os"
	"syscall"
)

func hasSingleHardLink(info os.FileInfo) bool {
	stat, ok := info.Sys().(*syscall.Stat_t)
	return ok && stat.Nlink == 1
}
