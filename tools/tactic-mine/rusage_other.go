//go:build !unix

package main

import "os/exec"

func configure(*exec.Cmd)     {}
func peakRSS(*exec.Cmd) int64 { return 0 }
