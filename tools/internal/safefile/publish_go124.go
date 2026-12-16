//go:build !unix || (!linux && !go1.25)

package safefile

import "os"

const atomicPublishSupported = false

func publish(_ *os.Root, _, _ string, _ bool) error {
	return errPublishUnsupported
}
