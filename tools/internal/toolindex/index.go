// Package toolindex loads and ranks the local tool catalog. Templates are data only.
package toolindex

import (
	"bytes"
	"encoding/json"
	"fmt"
	"io"
	"strings"
	"unicode/utf8"

	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
)

const SchemaVersion = 1
const maxBytes = 1 << 20

type Index struct {
	SchemaVersion int         `json:"schema_version"`
	Tools         []ToolEntry `json:"tools"`
}

type ToolEntry struct {
	Name           string   `json:"name"`
	Lang           string   `json:"lang"`
	Role           string   `json:"role"`
	Domain         string   `json:"domain"`
	VerifyMode     string   `json:"verify_mode"`
	InputFormat    string   `json:"input_format"`
	Keywords       []string `json:"keywords"`
	LeanConstants  []string `json:"lean_constants"`
	InvokeTemplate string   `json:"invoke_template"`
}

func IsDispatchable(role string) bool {
	return role == "certifier" || role == "falsifier" || role == "screen"
}

func Load(path string) (*Index, error) {
	data, exists, err := safefile.ReadRegularBounded(path, maxBytes, "tool index")
	if err != nil {
		return nil, err
	}
	if !exists {
		return nil, fmt.Errorf("missing tool index %q", path)
	}
	return Parse(data)
}

// Decode each required key exactly once. Struct decoding alone accepts case
// aliases and silently replaces duplicate keys.
func object(data []byte, fields map[string]any) error {
	d := json.NewDecoder(bytes.NewReader(data))
	if tok, err := d.Token(); err != nil || tok != json.Delim('{') {
		return fmt.Errorf("expected object")
	}
	for d.More() {
		tok, err := d.Token()
		if err != nil {
			return err
		}
		key, ok := tok.(string)
		if !ok || fields[key] == nil {
			return fmt.Errorf("unknown or duplicate field %q", key)
		}
		if err := d.Decode(fields[key]); err != nil {
			return fmt.Errorf("%s: %w", key, err)
		}
		delete(fields, key)
	}
	if _, err := d.Token(); err != nil {
		return err
	}
	if _, err := d.Token(); err != io.EOF {
		return fmt.Errorf("trailing data")
	}
	if len(fields) != 0 {
		return fmt.Errorf("missing required fields")
	}
	return nil
}

func Parse(data []byte) (*Index, error) {
	if !utf8.Valid(data) {
		return nil, fmt.Errorf("invalid UTF-8")
	}
	var idx Index
	var entries []json.RawMessage
	if err := object(data, map[string]any{"schema_version": &idx.SchemaVersion, "tools": &entries}); err != nil {
		return nil, err
	}
	if idx.SchemaVersion != SchemaVersion || len(entries) == 0 {
		return nil, fmt.Errorf("unsupported schema version or empty tools")
	}
	names := map[string]bool{}
	for i, raw := range entries {
		var t ToolEntry
		if err := object(raw, map[string]any{
			"name": &t.Name, "lang": &t.Lang, "role": &t.Role, "domain": &t.Domain,
			"verify_mode": &t.VerifyMode, "input_format": &t.InputFormat, "keywords": &t.Keywords,
			"lean_constants": &t.LeanConstants, "invoke_template": &t.InvokeTemplate,
		}); err != nil {
			return nil, fmt.Errorf("tools[%d]: %w", i, err)
		}
		if t.Name == "" || t.Name != strings.TrimSpace(t.Name) || names[t.Name] ||
			strings.TrimSpace(t.Domain) == "" || strings.TrimSpace(t.InputFormat) == "" ||
			strings.TrimSpace(t.InvokeTemplate) == "" {
			return nil, fmt.Errorf("tools[%d]: blank field or duplicate name %q", i, t.Name)
		}
		if (t.Lang != "go" && t.Lang != "rust") || (!IsDispatchable(t.Role) && t.Role != "library" && t.Role != "utility") ||
			(t.VerifyMode != "lean_core" && t.VerifyMode != "mathlib" && t.VerifyMode != "standalone" && t.VerifyMode != "none") {
			return nil, fmt.Errorf("%s: invalid language, role or verification mode", t.Name)
		}
		if len(t.Keywords) == 0 || !validItems(t.Keywords) || !validItems(t.LeanConstants) {
			return nil, fmt.Errorf("%s: invalid keywords or Lean constants", t.Name)
		}
		names[t.Name] = true
		idx.Tools = append(idx.Tools, t)
	}
	return &idx, nil
}

func validItems(items []string) bool {
	seen := map[string]bool{}
	for _, s := range items {
		s = strings.TrimSpace(s)
		if s == "" || seen[s] {
			return false
		}
		seen[s] = true
	}
	return items != nil
}
