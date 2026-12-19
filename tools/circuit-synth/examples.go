package main

import (
	"bufio"
	"fmt"
	"io"
	"strings"
)

// Dense tables use the row index as the binary assignment. Sparse tables keep
// exactly the listed assignments, with wire zero in the first character.
type specification struct {
	n      int
	labels []bool
	inputs []string
}

func (s specification) bit(row, wire int) bool {
	if s.inputs == nil {
		return row&(1<<wire) != 0
	}
	return s.inputs[row][wire] == '1'
}

const maxExampleWidth = 4096
const maxExampleLineBytes = 64 << 10
const maxExampleBytes = 64 << 20

func readExamples(in io.Reader) (specification, error) {
	var s specification
	seen := make(map[string]bool)
	scan := bufio.NewScanner(in)
	scan.Buffer(nil, maxExampleLineBytes)
	stored := 0
	for line := 1; scan.Scan(); line++ {
		fields := strings.Fields(scan.Text())
		if len(fields) == 0 {
			continue
		}
		if len(fields) != 2 || (fields[1] != "0" && fields[1] != "1") {
			return s, fmt.Errorf("line %d: expected input bits followed by one output bit", line)
		}
		bits := fields[0]
		if len(bits) > maxExampleWidth || strings.Trim(bits, "01") != "" {
			return s, fmt.Errorf("line %d: expected at most %d binary input wires", line, maxExampleWidth)
		}
		if s.n == 0 {
			s.n = len(bits)
		}
		if len(bits) != s.n {
			return s, fmt.Errorf("line %d: expected %d input bits", line, s.n)
		}
		label := fields[1] == "1"
		if old, ok := seen[bits]; ok {
			if old != label {
				return s, fmt.Errorf("line %d: conflicting outputs for the same assignment", line)
			}
			continue
		}
		stored += len(bits)
		if len(seen) >= maxRows || stored > maxExampleBytes {
			return s, fmt.Errorf("example table exceeds storage limit")
		}
		// A small bit string can otherwise retain all trailing whitespace from a line.
		bits = strings.Clone(bits)
		seen[bits] = label
		s.inputs = append(s.inputs, bits)
		s.labels = append(s.labels, label)
	}
	if err := scan.Err(); err != nil {
		return s, err
	}
	if len(s.labels) == 0 {
		return s, fmt.Errorf("expected at least one example")
	}
	return s, nil
}
