package main

import (
	"bytes"
	"errors"
	"fmt"
	"strings"
	"testing"
)

type panicReader struct{}

func (panicReader) Read([]byte) (int, error) {
	return 0, errors.New("unexpected stdin read")
}

func cli(t *testing.T) func(bool, string, ...string) string {
	return func(ok bool, input string, args ...string) string {
		t.Helper()
		var buf bytes.Buffer
		err := run(args, strings.NewReader(input), &buf)
		if (err == nil) != ok || !ok && buf.Len() != 0 {
			t.Fatalf("%v: %v stdout %.100s", args, err, buf.String())
		}
		return strings.TrimSpace(buf.String())
	}
}
func TestCLI(t *testing.T) {
	call := cli(t)
	input := request("N", 1, "value", step("var", 0))
	tr := call(true, input, "normalize")
	if call(true, tr, "verify", "-in", "-") != `{"poly":[[[1],1]]}` {
		t.Fatal(tr)
	}
	call(false, input, "verify")
	call(false, tr, "verify", "-out", "bad")
	call(false, "{}", "anf")
	call(false, "")
	call(false, "{}", "unknown")
	var out bytes.Buffer
	if err := run([]string{"unknown"}, panicReader{}, &out); err == nil || strings.Contains(err.Error(), "unexpected stdin read") || out.Len() != 0 {
		t.Fatalf("unknown command should fail before reading stdin: %v", err)
	}
	formula := `{"version":1,"n":0,"cnf":[]}`
	if !strings.Contains(call(true, formula, "anf"), `"tautology":true`) {
		t.Fatal("empty CNF")
	}
	for _, domain := range []string{"N", "B"} {
		x := `{"op":"var","index":0}`
		eq := fmt.Sprintf(`{"version":1,"domain":"%s","n":1,"left":{"op":"mul","args":[%s,%s]},"right":%s}`, domain, x, x, x)
		if !strings.Contains(call(true, eq, "equiv"), fmt.Sprintf(`"equivalent":%t`, domain == "B")) {
			t.Fatal(domain)
		}
		call(false, strings.Replace(eq, "mul", "and", 1), "equiv")
	}

}

func TestAdmission(t *testing.T) {
	for _, tc := range []struct {
		n      int
		reason string
	}{
		{9, "work limit"}, {10, "product limit"},
	} {
		steps := []string{step("const", 1)}
		root := 0
		for i := 0; i < tc.n; i++ {
			steps = append(steps, step("var", i), step("add", 0, root+1), step("mul", root, root+2))
			root += 3
		}
		steps = append(steps, step("mul", root, root))
		_, err := process("normalize", []byte(request("B", tc.n, "value", strings.Join(steps, ","))))
		if err == nil || err.Error() != tc.reason {
			t.Fatal(tc, err)
		}
	}
	// Repeated doubling stays within the coefficient limit but exceeds wire size.
	var s strings.Builder
	s.WriteString(step("const", 1))
	for i := 0; i < 4095; i++ {
		s.WriteString("," + step("add", i, i))
	}
	_, err := process("normalize", []byte(request("N", 0, "value", s.String())))
	if err == nil || err.Error() != "output size limit" {
		t.Fatal(err)
	}
}
