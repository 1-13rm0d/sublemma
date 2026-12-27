package main

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

const single = `{"mode":"mincut","num_vertices":3,"edges":[
{"u":0,"v":1,"cap":"1/2"},{"u":1,"v":0,"cap":"1/3"},
{"u":1,"v":2,"cap":"1"},{"u":1,"v":1,"cap":"2"}],
"s":0,"t":2,"flow":["1/2","-1/3","5/6","2"],"cut":[0]}`

const cycle = `{"mode":"gomory-hu","num_vertices":4,"edges":[
{"u":0,"v":1,"cap":"1"},{"u":1,"v":2,"cap":"1"},
{"u":2,"v":3,"cap":"1"},{"u":3,"v":0,"cap":"1"}],
"terminals":[0,1,2],"tree_edges":[
{"u":0,"v":1,"label":"2","flow":["1","-1","-1","-1"],"cut":[0,2,3]},
{"u":2,"v":0,"label":"2","flow":["-1","-1","1","1"],"cut":[2]}]}`

const zero = `{"mode":"gomory-hu","num_vertices":2,"edges":[],"terminals":[1,0],
"tree_edges":[{"u":1,"v":0,"label":"0","flow":[],"cut":[1]}]}`
const one = `{"mode":"gomory-hu","num_vertices":1,"edges":[],"terminals":[0],"tree_edges":[]}`

func accepted(t *testing.T, input string) *VerifiedCert {
	t.Helper()
	s, err := decodeSpec(strings.NewReader(input))
	if err != nil {
		t.Fatal(err)
	}
	v, err := Certify(s)
	if err != nil {
		t.Fatal(err)
	}
	return v
}

func TestAccept(t *testing.T) {
	if v := accepted(t, single); v.Result.Value != "5/6" {
		t.Fatal(v.Result)
	}
	for raw, p := range map[string]int{zero: 1, one: 0, cycle: 3} {
		if v := accepted(t, raw); v.Result.Pairs != p {
			t.Fatal(v.Result)
		}
	}
}

func TestReject(t *testing.T) {
	for _, tc := range [][3]string{
		{single, `"cap":"1/2"`, `"cap":"-1"`},
		{single, `"cap":"1/2"`, `"cap":"1/4"`},
		{single, `"5/6"`, `"1"`},
		{single, `"2"],`, `"3"],`},
		{single, `[0]`, `[0,1]`},
		{single, `[0]`, `[]`}, {single, `[0]`, `[0,2]`}, {single, `[0]`, `[0,0]`}, {single, `[0]`, `[0,3]`},
		{single, `"s":0`, `"s":2`}, {single, `"u":0`, `"u":3`},
		{single, `"s":0,`, ""}, {single, `"s":0`, `"S":0`}, {single, `"s":0`, `"s":0,"s":0`},
		{single, `"u":0`, `"U":0`}, {single, `"u":0,`, ""}, {single, `"s":0`, `"s":null`},
		{single, `[0]`, `[null]`}, {single, `"s":0`, `"s":0,"terminals":[]`},
		{single, `"s":0`, `"s":0,"other":0`}, {single, `[0]}`, `[0]}{}`},
		{cycle, `[0,2,3]`, `[0]`}, // Still minimum for 0--1, but splits off 2.
		{cycle, `[0,1,2]`, `[0,1,3]`}, {cycle, `[0,1,2]`, `[0,1,1]`},
		{cycle, `"u":2,"v":0`, `"u":1,"v":0`},
		{cycle, `"label":"2"`, `"label":"3"`},
		{zero, `"flow":[],`, ""}, {zero, `"u":1`, `"U":1`}, {zero, `"flow":[]`, `"flow":["0"]`},
		{one, `[0]`, `[]`}, {zero, `[1,0]`, `[1]`},
		{cycle, `"flow":["1"`, `"flow":["0"`},
	} {
		raw := strings.Replace(tc[0], tc[1], tc[2], 1)
		if raw == tc[0] {
			t.Fatal("inactive mutation", tc)
		}
		reject(t, raw)
	}
	for _, s := range []string{"-0/0", "1/01", "00", "1.0", " 1", "+1", "1e5", "1/-2", strings.Repeat("1", 257)} {
		reject(t, strings.Replace(single, "1/2", s, 1))
	}
	for _, name := range []string{"", "_", "def", "Internal", "mincut_sound", "gomory_hu_sound", "by", "module", "sorryAx", "bad-name", "9foo", "try", "match", "ofReduceNat", "trustCompiler"} {
		for _, k := range []string{"namespace", "theorem"} {
			reject(t, `{"`+k+`":"`+name+`",`+single[1:])
		}
	}
}

func reject(t *testing.T, raw string) {
	t.Helper()
	if s, err := decodeSpec(strings.NewReader(raw)); err == nil {
		if _, err := Certify(s); err == nil {
			t.Errorf("accepted %s", raw)
		}
	}
}

func TestCLI(t *testing.T) {
	var out bytes.Buffer
	file := filepath.Join(t.TempDir(), "Min.lean")
	args := []string{"-spec", "-", "-emit", file, "-format", "text"}
	if run(args, strings.NewReader(single), &out, &out) != 0 || !strings.Contains(out.String(), "value=5/6") {
		t.Fatal(out.String())
	}
	before, err := os.ReadFile(file)
	if err != nil {
		t.Fatal(err)
	}
	if run(args, strings.NewReader(cycle), &out, &out) == 0 {
		t.Fatal("overwrote output")
	}
	if after, err := os.ReadFile(file); err != nil || !bytes.Equal(before, after) {
		t.Fatal("output changed")
	}
}

func TestDisconnectedCycle(t *testing.T) {
	// A triangle plus an isolated terminal has the correct edge count.
	s, err := decodeSpec(strings.NewReader(cycle))
	if err != nil {
		t.Fatal(err)
	}
	s.Terminals = append(s.Terminals, 3)
	s.Tree = append(s.Tree, Witness{U: 1, V: 2})
	if _, err = Certify(s); err == nil || !strings.Contains(err.Error(), "disconnected") {
		t.Fatalf("tree check: %v", err)
	}
}
