package toolindex

import (
	"fmt"
	"os"
	"slices"
	"strings"
	"testing"
)

func catalog(t *testing.T) *Index {
	t.Helper()
	idx, err := Load("../../index.json")
	if err != nil {
		t.Fatal(err)
	}
	return idx
}

// ReadDir returns names in order. Comparing ordered lists also catches
// duplicates and accidental reordering in either published inventory.
func parity(dirs []string, idx *Index, readme string) error {
	var names, rows []string
	for _, tool := range idx.Tools {
		names = append(names, tool.Name)
	}
	if !slices.Equal(names, dirs) {
		return fmt.Errorf("index %v, directories %v", names, dirs)
	}
	_, table, ok := strings.Cut(readme, "| Tool | Language | Purpose |\n| --- | --- | --- |\n")
	if !ok {
		return fmt.Errorf("tool table missing")
	}
	table, _, _ = strings.Cut(table, "\n\n")
	for _, line := range strings.Split(strings.TrimSpace(table), "\n") {
		name, _, ok := strings.Cut(strings.TrimPrefix(line, "| ["), "]")
		if !ok || !strings.HasPrefix(line, "| ["+name+"]("+name+"/) |") {
			return fmt.Errorf("invalid tool row %q", line)
		}
		rows = append(rows, name)
	}
	if !slices.Equal(rows, dirs) {
		return fmt.Errorf("README %v, directories %v", rows, dirs)
	}
	return nil
}

func TestToolsParity(t *testing.T) {
	entries, err := os.ReadDir("../..")
	if err != nil {
		t.Fatal(err)
	}
	var dirs []string
	for _, e := range entries {
		if e.IsDir() && e.Name() != "internal" && e.Name() != "testdata" {
			dirs = append(dirs, e.Name())
		}
	}
	md, err := os.ReadFile("../../README.md")
	if err != nil {
		t.Fatal(err)
	}
	if err := parity(dirs, catalog(t), strings.ReplaceAll(string(md), "\r\n", "\n")); err != nil {
		t.Fatal(err)
	}
}

func TestParityControls(t *testing.T) {
	dirs := []string{"a", "b"}
	for _, tc := range []struct {
		index, readme string
		ok            bool
	}{
		{"ab", "ab", true}, {"a", "ab", false}, {"abc", "ab", false}, {"ab", "a", false}, {"ab", "abc", false}, {"a", "a", false}, {"ab", "ba", false},
	} {
		idx := new(Index)
		for _, n := range tc.index {
			idx.Tools = append(idx.Tools, ToolEntry{Name: string(n)})
		}
		md := "| Tool | Language | Purpose |\n| --- | --- | --- |\n"
		for _, n := range tc.readme {
			md += fmt.Sprintf("| [%c](%c/) | Go | sample |\n", n, n)
		}
		if err := parity(dirs, idx, md); (err == nil) != tc.ok {
			t.Errorf("%+v: %v", tc, err)
		}
	}
}
