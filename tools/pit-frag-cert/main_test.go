package main

import (
	"bytes"
	"encoding/json"
	"io"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func ptr[T any](x T) *T { return &x }
func check(t *testing.T, s spec, valid bool) map[string]any {
	t.Helper()
	b, e := json.Marshal(s)
	if e != nil {
		t.Fatal(e)
	}
	var out bytes.Buffer
	e = run(nil, bytes.NewReader(b), &out)
	if (e == nil) != valid {
		t.Fatalf("valid=%t err=%v input=%s", valid, e, b)
	}
	if !valid {
		return nil
	}
	var summary map[string]any
	dec := json.NewDecoder(&out)
	dec.UseNumber()
	if dec.Decode(&summary) != nil || summary["status"] != "verified" {
		t.Fatal(summary)
	}
	return summary
}

func TestCLI(t *testing.T) {
	for _, h := range []string{"-h", "--help"} {
		if run([]string{h}, nil, io.Discard) != nil {
			t.Fatal(h)
		}
	}
	path := filepath.Join(t.TempDir(), "spec.json")
	if err := os.WriteFile(path, []byte(example), 0600); err != nil {
		t.Fatal(err)
	}
	if err := run([]string{"-spec", path}, nil, io.Discard); err != nil {
		t.Fatal(err)
	}
	var s spec
	if err := json.Unmarshal([]byte(example), &s); err != nil {
		t.Fatal(err)
	}
	check(t, s, true)
	for _, bad := range []string{"{}", example + "{}", example[:1] + `"extra":0,` + example[1:], strings.ToUpper(example[:3]) + example[3:], strings.Replace(example, "[", "[null,", 1), strings.Repeat(" ", maxBytes+1)} {
		if run(nil, strings.NewReader(bad), io.Discard) == nil {
			t.Fatal("invalid JSON accepted")
		}
	}
}
