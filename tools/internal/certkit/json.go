// Package certkit provides shared fail-closed primitives for zero-trust
// mathematical certificate engines (paired with internal/leancore):
//
//   - DecodeJSON: size-, UTF-8-, surrogate-, depth-, duplicate-key-, and
//     trailing-token-checked JSON decoding with json.Number preservation.
//   - ParseBigInt / ParseRat / CheckRatBits / FormatRat / LeanRat / RatPow:
//     exact rational parsing and bit-bounded arithmetic rejecting float64 and
//     enforcing operand bit limits before fraction reduction on unreduced inputs.
//   - ValidateLeanIdent / LintLeanSource: ASCII Lean 4 identifier guard (curated
//     Lean 4.36 denylist) and static lexical pre-check for Init-only zero-trust
//     certificates (paired with internal/leancore kernel checking).
package certkit

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"math"
	"reflect"
	"strconv"
	"strings"
	"unicode/utf8"
)

const (
	// DefaultMaxJSONBytes is the default upper bound for certificate JSON input.
	DefaultMaxJSONBytes int64 = 16 << 20 // 16 MiB
	// DefaultMaxJSONDepth is the default maximum nesting depth for JSON values.
	DefaultMaxJSONDepth = 64
	// MaxAllowedJSONDepth is the hard ceiling on maxDepth to prevent stack exhaustion.
	MaxAllowedJSONDepth = 1024
)

// DecodeJSON reads a single JSON value from r with strict size, UTF-8,
// surrogate-pair, nesting-depth, duplicate-key, and trailing-token checks.
// Numbers are decoded as json.Number to preserve exact decimal/integer text.
func DecodeJSON(r io.Reader, maxBytes int64, maxDepth int) (any, error) {
	if isNilReader(r) {
		return nil, errors.New("json reader is nil")
	}
	if maxBytes <= 0 || maxBytes == math.MaxInt64 {
		return nil, fmt.Errorf("maxBytes must be in (0, MaxInt64), got %d", maxBytes)
	}
	if maxDepth <= 0 || maxDepth > MaxAllowedJSONDepth {
		return nil, fmt.Errorf("maxDepth must be in (0, %d], got %d", MaxAllowedJSONDepth, maxDepth)
	}

	limited := io.LimitReader(r, maxBytes+1)
	buf, err := io.ReadAll(limited)
	if err != nil {
		return nil, fmt.Errorf("read json input: %w", err)
	}
	if int64(len(buf)) > maxBytes {
		return nil, fmt.Errorf("json input exceeds maximum size of %d bytes", maxBytes)
	}
	if !utf8.Valid(buf) {
		return nil, errors.New("json input is not valid UTF-8")
	}
	if err := rejectUnpairedJSONSurrogates(buf); err != nil {
		return nil, err
	}

	dec := json.NewDecoder(bytes.NewReader(buf))
	dec.UseNumber()

	val, err := decodeValue(dec, 0, maxDepth)
	if err != nil {
		return nil, err
	}

	// Fail closed on any trailing token after the root JSON value.
	extra, err := dec.Token()
	if err != io.EOF {
		if err != nil {
			return nil, fmt.Errorf("trailing invalid json data: %w", err)
		}
		return nil, fmt.Errorf("unexpected trailing json token %v", extra)
	}

	return val, nil
}

func isNilReader(r io.Reader) bool {
	if r == nil {
		return true
	}
	v := reflect.ValueOf(r)
	switch v.Kind() {
	case reflect.Chan, reflect.Func, reflect.Interface, reflect.Map, reflect.Pointer, reflect.Slice:
		return v.IsNil()
	default:
		return false
	}
}

// rejectUnpairedJSONSurrogates scans JSON string literals and rejects lone
// UTF-16 surrogate escapes (\uD800..\uDFFF) that encoding/json would otherwise
// silently rewrite to U+FFFD.
func rejectUnpairedJSONSurrogates(buf []byte) error {
	n := len(buf)
	for i := 0; i < n; i++ {
		if buf[i] != '"' {
			continue
		}
		i++
		for i < n && buf[i] != '"' {
			if buf[i] != '\\' {
				i++
				continue
			}
			if i+1 >= n {
				return errors.New("unterminated json string escape")
			}
			if buf[i+1] != 'u' {
				i += 2
				continue
			}
			if i+6 > n {
				return errors.New("truncated json unicode escape")
			}
			u, err := strconv.ParseUint(string(buf[i+2:i+6]), 16, 16)
			if err != nil {
				return fmt.Errorf("invalid json unicode escape %q", string(buf[i:i+6]))
			}
			switch {
			case u >= 0xD800 && u <= 0xDBFF:
				// High surrogate must be immediately followed by a low surrogate.
				if i+12 > n || buf[i+6] != '\\' || buf[i+7] != 'u' {
					return fmt.Errorf("unpaired high surrogate escape %q", string(buf[i:i+6]))
				}
				lo, err := strconv.ParseUint(string(buf[i+8:i+12]), 16, 16)
				if err != nil || lo < 0xDC00 || lo > 0xDFFF {
					return fmt.Errorf("unpaired high surrogate escape %q", string(buf[i:i+6]))
				}
				i += 12
			case u >= 0xDC00 && u <= 0xDFFF:
				return fmt.Errorf("unpaired low surrogate escape %q", string(buf[i:i+6]))
			default:
				i += 6
			}
		}
	}
	return nil
}

func decodeValue(dec *json.Decoder, depth, maxDepth int) (any, error) {
	tok, err := dec.Token()
	if err != nil {
		return nil, fmt.Errorf("decode json token: %w", err)
	}
	return decodeFromToken(dec, tok, depth, maxDepth)
}

func decodeFromToken(dec *json.Decoder, tok json.Token, depth, maxDepth int) (any, error) {
	delim, ok := tok.(json.Delim)
	if !ok {
		return tok, nil
	}

	nextDepth := depth + 1
	if nextDepth > maxDepth {
		return nil, fmt.Errorf("json nesting depth exceeds limit %d", maxDepth)
	}

	switch delim {
	case '{':
		obj := make(map[string]any)
		for dec.More() {
			kTok, err := dec.Token()
			if err != nil {
				return nil, fmt.Errorf("decode object key: %w", err)
			}
			key, ok := kTok.(string)
			if !ok {
				return nil, fmt.Errorf("expected string object key, got %T", kTok)
			}
			if _, exists := obj[key]; exists {
				return nil, fmt.Errorf("duplicate json object key %q", key)
			}
			v, err := decodeValue(dec, nextDepth, maxDepth)
			if err != nil {
				return nil, err
			}
			obj[key] = v
		}
		endTok, err := dec.Token()
		if err != nil {
			return nil, fmt.Errorf("decode object closing brace: %w", err)
		}
		if endTok != json.Delim('}') {
			return nil, fmt.Errorf("expected '}', got %v", endTok)
		}
		return obj, nil

	case '[':
		var arr []any
		for dec.More() {
			v, err := decodeValue(dec, nextDepth, maxDepth)
			if err != nil {
				return nil, err
			}
			arr = append(arr, v)
		}
		endTok, err := dec.Token()
		if err != nil {
			return nil, fmt.Errorf("decode array closing bracket: %w", err)
		}
		if endTok != json.Delim(']') {
			return nil, fmt.Errorf("expected ']', got %v", endTok)
		}
		if arr == nil {
			arr = []any{}
		}
		return arr, nil

	default:
		return nil, fmt.Errorf("unexpected json delimiter %q", delim)
	}
}

// DecodeJSONOptions configures DecodeJSONBytes.
type DecodeJSONOptions struct {
	// MaxDepth limits JSON container nesting depth. Must be in (0, MaxAllowedJSONDepth].
	MaxDepth int
	// CaseInsensitiveKeys rejects object keys that collide under strings.ToLower
	// unless the enclosing object's parent key is listed in CaseSensitiveParents.
	CaseInsensitiveKeys bool
	// RejectNull rejects JSON null tokens anywhere in the document.
	RejectNull bool
	// CaseSensitiveParents lists parent object keys whose direct or array-element
	// map objects use exact case-sensitive duplicate-key checking even when
	// CaseInsensitiveKeys is true (e.g. polynomial variable maps like "e").
	CaseSensitiveParents map[string]bool
}

// DecodeJSONBytes decodes a single JSON value from buf with strict UTF-8,
// surrogate-pair, nesting-depth, duplicate-key, optional null, and
// trailing-token checks. Numbers are decoded as json.Number.
func DecodeJSONBytes(buf []byte, opts DecodeJSONOptions) (any, error) {
	if opts.MaxDepth <= 0 || opts.MaxDepth > MaxAllowedJSONDepth {
		return nil, fmt.Errorf("maxDepth must be in (0, %d], got %d", MaxAllowedJSONDepth, opts.MaxDepth)
	}
	if !utf8.Valid(buf) {
		return nil, errors.New("json input is not valid UTF-8")
	}
	if err := rejectUnpairedJSONSurrogates(buf); err != nil {
		return nil, err
	}

	dec := json.NewDecoder(bytes.NewReader(buf))
	dec.UseNumber()

	val, err := decodeValueWithOpts(dec, 0, "", opts)
	if err != nil {
		return nil, err
	}

	extra, err := dec.Token()
	if err != io.EOF {
		if err != nil {
			return nil, fmt.Errorf("trailing invalid json data: %w", err)
		}
		return nil, fmt.Errorf("unexpected trailing json token %v", extra)
	}

	return val, nil
}

func decodeValueWithOpts(dec *json.Decoder, depth int, parentKey string, opts DecodeJSONOptions) (any, error) {
	tok, err := dec.Token()
	if err != nil {
		return nil, fmt.Errorf("decode json token: %w", err)
	}
	if opts.RejectNull && tok == nil {
		return nil, errors.New("null values are not permitted")
	}
	delim, ok := tok.(json.Delim)
	if !ok {
		return tok, nil
	}

	nextDepth := depth + 1
	if nextDepth > opts.MaxDepth {
		return nil, fmt.Errorf("json nesting depth exceeds limit %d", opts.MaxDepth)
	}

	switch delim {
	case '{':
		obj := make(map[string]any)
		var seenLower map[string]string
		caseInsensitive := opts.CaseInsensitiveKeys && !opts.CaseSensitiveParents[parentKey] && !opts.CaseSensitiveParents[strings.ToLower(parentKey)]
		if caseInsensitive {
			seenLower = make(map[string]string)
		}
		for dec.More() {
			kTok, err := dec.Token()
			if err != nil {
				return nil, fmt.Errorf("decode object key: %w", err)
			}
			key, ok := kTok.(string)
			if !ok {
				return nil, fmt.Errorf("expected string object key, got %T", kTok)
			}
			if caseInsensitive {
				lower := strings.ToLower(key)
				if prev, exists := seenLower[lower]; exists {
					if prev == key {
						return nil, fmt.Errorf("duplicate json object key %q", key)
					}
					return nil, fmt.Errorf("case-colliding duplicate json object key %q (conflicts with %q)", key, prev)
				}
				seenLower[lower] = key
			} else if _, exists := obj[key]; exists {
				return nil, fmt.Errorf("duplicate json object key %q", key)
			}
			v, err := decodeValueWithOpts(dec, nextDepth, key, opts)
			if err != nil {
				return nil, err
			}
			obj[key] = v
		}
		endTok, err := dec.Token()
		if err != nil {
			return nil, fmt.Errorf("decode object closing brace: %w", err)
		}
		if endTok != json.Delim('}') {
			return nil, fmt.Errorf("expected '}', got %v", endTok)
		}
		return obj, nil

	case '[':
		arr := make([]any, 0)
		for dec.More() {
			v, err := decodeValueWithOpts(dec, nextDepth, parentKey, opts)
			if err != nil {
				return nil, err
			}
			arr = append(arr, v)
		}
		endTok, err := dec.Token()
		if err != nil {
			return nil, fmt.Errorf("decode array closing bracket: %w", err)
		}
		if endTok != json.Delim(']') {
			return nil, fmt.Errorf("expected ']', got %v", endTok)
		}
		return arr, nil

	default:
		return nil, fmt.Errorf("unexpected json delimiter %q", delim)
	}
}
