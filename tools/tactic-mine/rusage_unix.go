//go:build unix

package main

import (
	"os/exec"
	"runtime"
	"syscall"
)

func configure(cmd *exec.Cmd) {
	cmd.SysProcAttr = &syscall.SysProcAttr{Setpgid: true}
	cmd.Cancel = func() error { return syscall.Kill(-cmd.Process.Pid, syscall.SIGKILL) }
}

func peakRSS(cmd *exec.Cmd) int64 {
	if cmd.ProcessState == nil {
		return 0
	}
	usage, ok := cmd.ProcessState.SysUsage().(*syscall.Rusage)
	if !ok || usage == nil {
		return 0
	}
	kb := int64(usage.Maxrss) // Linux reports KiB, Darwin reports bytes.
	if runtime.GOOS == "darwin" {
		kb /= 1024
	}
	return kb
}
