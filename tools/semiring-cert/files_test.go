//go:build linux || (unix && go1.25)

package main

import (
	"os"
	"path/filepath"
	"testing"
)

func TestFiles(t *testing.T) {
	call := cli(t)
	input := request("N", 1, "value", step("var", 0))
	tr := call(true, input, "normalize")
	formula := `{"version":1,"n":0,"cnf":[]}`
	dir, err := filepath.EvalSymlinks(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	in, out := filepath.Join(dir, "in"), filepath.Join(dir, "out")
	if err := os.WriteFile(in, []byte(input), 0600); err != nil {
		t.Fatal(err)
	}
	if call(true, "", "normalize", "-in", in, "-out", out) != "" {
		t.Fatal("unexpected stdout")
	}
	if call(true, "", "verify", "-in", out) != call(true, tr, "verify") {
		t.Fatal(out)
	}
	for _, path := range []string{in, out} {
		call(false, "", "normalize", "-in", in, "-out", path)
	}
	alias := filepath.Join(dir, "alias")
	if err := os.Link(in, alias); err != nil {
		t.Fatal(err)
	}
	call(false, "", "normalize", "-in", in, "-out", alias)
	if err := os.Symlink("in", filepath.Join(dir, "leaf")); err != nil {
		t.Skip(err)
	}
	if err := os.Symlink(".", filepath.Join(dir, "parent")); err != nil {
		t.Fatal(err)
	}
	for _, path := range []string{"leaf", "parent/in", "parent/../" + filepath.Base(dir) + "/in"} {
		call(false, "", "normalize", "-in", dir+"/"+path)
	}
	call(false, formula, "anf", "-out", filepath.Join(dir, "parent", "new"))
	if b, err := os.ReadFile(in); err != nil || string(b) != input {
		t.Fatal("input changed")
	}
}
