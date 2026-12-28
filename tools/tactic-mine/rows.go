package main

import (
	"bufio"
	"cmp"
	"context"
	"crypto/sha256"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"slices"
	"strings"

	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
	"github.com/1-13rm0d/sublemma/tools/internal/strictjson"
)

type row struct {
	Module    string   `json:"module"`
	Decl      string   `json:"decl_name"`
	Tactic    string   `json:"tactic"`
	Before    []string `json:"goals_before"`
	After     []string `json:"goals_after"`
	Constants []string `json:"constants_used"`
	Line      int      `json:"line"`
	Col       int      `json:"col"`
	Hash      string   `json:"sha256"`
}

func digest(b []byte) string { return fmt.Sprintf("%x", sha256.Sum256(b)) }
func (r row) hash() string {
	b, _ := json.Marshal([3]any{r.Before, r.Tactic, r.After})
	return digest(b)
}

type blocklist []string

const maxLine = int(strictjson.DefaultMaxBytes)

var strict = strictjson.Options{RejectNulls: true, DisallowUnknownFields: true}

func loadBlocks(path string) (blocklist, error) {
	if path == "" {
		return nil, nil
	}
	data, ok, err := safefile.ReadRegularBounded(path, strictjson.DefaultMaxBytes, "blocklist")
	if err != nil {
		return nil, err
	}
	if !ok {
		return nil, errors.New("missing blocklist")
	}
	var entries []map[string]string
	if err := strictjson.DecodeBytes(data, &entries, strict); err != nil {
		return nil, err
	}
	if len(entries) == 0 {
		return nil, errors.New("empty blocklist")
	}
	var blocks blocklist
	for _, entry := range entries {
		for _, key := range []string{"problem_id", "family", "module_prefix"} {
			v := strings.TrimSpace(entry[key])
			if hasEmptyComponent(v) {
				return nil, fmt.Errorf("missing or invalid blocklist %s", key)
			}
			blocks = append(blocks, v)
			delete(entry, key)
		}
		delete(entry, "statement_sha256")
		if len(entry) != 0 {
			return nil, errors.New("unknown blocklist field")
		}
	}
	return blocks, nil
}

func (b blocklist) check(name string) error {
	for _, v := range b {
		if strings.Contains("."+name+".", "."+v+".") {
			return fmt.Errorf("blocked %q overlaps %q", name, v)
		}
	}
	return nil
}

// A nonempty expected module selects raw Lean output (no hash yet).
func parse(data []byte, expected string, blocks blocklist) (row, error) {
	var r row
	var fields map[string]json.RawMessage
	if err := strictjson.DecodeBytes(data, &fields, strict); err != nil {
		return r, err
	}
	keys := "module decl_name tactic goals_before goals_after constants_used line col"
	if expected == "" {
		keys += " sha256"
	}
	for _, key := range strings.Fields(keys) {
		if fields[key] == nil {
			return r, fmt.Errorf("missing %s", key)
		}
		delete(fields, key)
	}
	if len(fields) != 0 {
		return r, errors.New("unknown field")
	}
	if err := json.Unmarshal(data, &r); err != nil {
		return r, err
	}
	if expected != "" && r.Module != expected {
		return r, errors.New("unexpected module")
	}
	for _, v := range []string{r.Module, r.Decl, r.Tactic} {
		if v == "" || strings.TrimSpace(v) != v {
			return r, errors.New("empty or untrimmed name or tactic")
		}
	}
	if len(r.Before) == 0 || r.Line < 1 || r.Col < 0 {
		return r, errors.New("invalid goals or position")
	}
	for i, c := range r.Constants {
		if c == "" || i > 0 && r.Constants[i-1] >= c {
			return r, errors.New("invalid constants")
		}
	}
	for _, name := range []string{r.Module, r.Decl} {
		if err := blocks.check(name); err != nil {
			return r, err
		}
	}
	hash := r.hash()
	if expected == "" && hash != r.Hash {
		return r, errors.New("sha256 mismatch")
	}
	r.Hash = hash
	return r, nil
}

func readRows(in io.Reader, module string, blocks blocklist) ([]row, error) {
	return readRowsContext(context.Background(), in, module, blocks)
}

func readRowsContext(ctx context.Context, in io.Reader, module string, blocks blocklist) ([]row, error) {
	s := bufio.NewScanner(in)
	s.Buffer(nil, maxLine+2)
	seen := map[string]bool{}
	var rows []row
	for s.Scan() {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		r, err := parse(s.Bytes(), module, blocks)
		if err != nil {
			return nil, fmt.Errorf("line %d: %w", len(rows)+1, err)
		}
		if module == "" && seen[r.Hash] {
			return nil, fmt.Errorf("duplicate sha256 %s", r.Hash)
		}
		seen[r.Hash] = true
		rows = append(rows, r)
	}
	return rows, s.Err()
}

func dedup(rows []row) []row {
	slices.SortFunc(rows, func(a, b row) int {
		return cmp.Or(cmp.Compare(a.Module, b.Module), cmp.Compare(a.Decl, b.Decl), cmp.Compare(a.Line, b.Line), cmp.Compare(a.Col, b.Col), cmp.Compare(a.Hash, b.Hash), slices.Compare(a.Constants, b.Constants))
	})
	seen := map[string]bool{}
	return slices.DeleteFunc(rows, func(r row) bool {
		duplicate := seen[r.Hash]
		seen[r.Hash] = true
		return duplicate
	})
}
