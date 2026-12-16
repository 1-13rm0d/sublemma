//go:build !unix

package safefile

import "os"

func hasSingleHardLink(_ os.FileInfo) bool {
	return false
}
