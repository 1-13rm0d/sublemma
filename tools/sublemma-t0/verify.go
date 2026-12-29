package main

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"net/http"
	"strings"
	"unicode/utf8"

	"github.com/1-13rm0d/sublemma/tools/internal/leancore"
)

type local string

func (l local) Verify(ctx context.Context, code, decl string) ([]string, error) {
	out, ran, err := leancore.CheckWithOutput(ctx, string(l), "TierZero.lean", code+"\n#print axioms "+decl+"\n")
	if err != nil || !ran {
		return nil, errors.New("local Lean unavailable or rejected candidate")
	}
	return parseAxioms(out, decl)
}

func parseAxioms(out, decl string) ([]string, error) {
	s := strings.TrimSpace(out)
	target := "'" + decl + "'"
	if s == target+" does not depend on any axioms" {
		return []string{}, nil
	}
	prefix := target + " depends on axioms: ["
	if !strings.HasPrefix(s, prefix) || !strings.HasSuffix(s, "]") {
		return nil, errors.New("missing or malformed #print axioms output")
	}
	list := strings.Split(s[len(prefix):len(s)-1], ",")
	for i := range list {
		list[i] = strings.TrimSpace(list[i])
	}
	return list, nil
}

type remote string

func (u remote) Verify(ctx context.Context, code, decl string) ([]string, error) {
	body, err := json.Marshal(map[string]string{"lean_code": code, "target_decl": decl})
	if err != nil {
		return nil, err
	}
	req, err := http.NewRequestWithContext(ctx, "POST", string(u)+"/certify", bytes.NewReader(body))
	if err != nil {
		return nil, err
	}
	req.Header.Set("Content-Type", "application/json")
	client := http.Client{CheckRedirect: func(*http.Request, []*http.Request) error { return http.ErrUseLastResponse }}
	resp, err := client.Do(req)
	if err != nil {
		return nil, errors.New("certify request failed")
	}
	defer resp.Body.Close()
	if resp.StatusCode != http.StatusOK {
		return nil, fmt.Errorf("certify HTTP %d", resp.StatusCode)
	}
	const limit = 2 << 20
	b, err := io.ReadAll(io.LimitReader(resp.Body, limit+1))
	if err != nil || len(b) > limit || !utf8.Valid(b) || !json.Valid(b) {
		return nil, errors.New("invalid or oversized certify response")
	}
	var ok bool
	var axioms []string
	fields := map[string]any{"ok": &ok, "axioms": &axioms}
	d := json.NewDecoder(bytes.NewReader(b))
	bad := errors.New("invalid certify fields")
	if t, _ := d.Token(); t != json.Delim('{') {
		return nil, bad
	}
	for d.More() {
		key, err := d.Token()
		k, isString := key.(string)
		if err != nil || !isString || fields[k] == nil || d.Decode(fields[k]) != nil {
			return nil, bad
		}
		delete(fields, k)
	}
	if !ok || axioms == nil {
		return nil, errors.New("certification rejected or axiom report missing")
	}
	return axioms, nil
}
