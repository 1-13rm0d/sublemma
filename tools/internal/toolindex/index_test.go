package toolindex

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

const entry = `{"name":"a","lang":"go","role":"screen","domain":"d","verify_mode":"none","input_format":"json","keywords":["x"],"lean_constants":[],"invoke_template":"run"}`
const valid = `{"schema_version":1,"tools":[` + entry + `]}`

func TestInvalidIndex(t *testing.T) {
	if _, err := Parse([]byte(valid)); err != nil {
		t.Fatal(err)
	}
	for _, change := range [][2]string{
		{valid, "{"}, {valid, valid + " null"}, {valid, valid + "!"},
		{`"a"`, "\"\xff\""}, {`"a"`, `" "`}, {`"name"`, `"Name"`},
		{`"name"`, `"other":1,"name"`}, {`"name"`, `"na\u006de":"b","name"`},
		{`"tools"`, `"other":1,"tools"`}, {`"tools"`, `"tools":[],"tools"`},
		{entry, entry + "," + entry}, {"[" + entry + "]", "null"}, {entry, ""},
		{"1", "2"}, {"1", "true"}, {"1", "1.0"}, {`"go"`, `"Go"`}, {`"screen"`, `"solver"`}, {`"none"`, `"lean"`},
		{`"domain":"d",`, ""}, {`"json"`, "null"}, {`"run"`, `"\t"`},
		{`["x"]`, "null"}, {`["x"]`, "[]"}, {`["x"]`, `[" "]`}, {`["x"]`, `["x","x"]`},
		{`"lean_constants":[],`, ""}, {"[]", "null"}, {"[]", "[null]"}, {"[]", `["Nat","Nat"]`},
	} {
		bad := strings.Replace(valid, change[0], change[1], 1)
		if _, err := Parse([]byte(bad)); err == nil {
			t.Errorf("accepted %q", bad)
		}
	}
}

func TestLoad(t *testing.T) {
	dir := t.TempDir()
	file := filepath.Join(dir, "index")
	link := file + ".link"
	if err := os.WriteFile(file, []byte(valid), 0600); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(file, link); err != nil {
		t.Fatal(err)
	}
	for _, p := range []string{link, dir, file + ".missing"} {
		if _, err := Load(p); err == nil {
			t.Errorf("accepted %s", p)
		}
	}
	for _, n := range []int{maxBytes, maxBytes + 1} {
		if err := os.WriteFile(file, []byte(valid+strings.Repeat(" ", n-len(valid))), 0600); err != nil {
			t.Fatal(err)
		}
		if _, err := Load(file); (err == nil) != (n == maxBytes) {
			t.Fatalf("size %d: %v", n, err)
		}
	}
}
