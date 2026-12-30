// Package strictjson provides fail-closed JSON decoding (duplicate-key,
// trailing-token, UTF-8/surrogate, depth/size, and null-slice/element
// rejection) and URL-secret redaction for HTTP errors.
package strictjson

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
	"unicode"
	"unicode/utf8"
)

const (
	// DefaultMaxBytes is the default maximum JSON payload size (16 MiB).
	DefaultMaxBytes int64 = 16 << 20
	// DefaultMaxDepth is the default maximum JSON nesting depth.
	DefaultMaxDepth = 64
	// MaxAllowedDepth is the hard upper bound on MaxDepth to prevent stack exhaustion.
	MaxAllowedDepth = 1024
)

// Options configures strict JSON decoding.
type Options struct {
	// MaxBytes caps the input size in bytes. Zero uses DefaultMaxBytes.
	MaxBytes int64
	// MaxDepth caps JSON container nesting depth. Zero uses DefaultMaxDepth.
	MaxDepth int
	// DisallowUnknownFields rejects JSON object keys that do not match the destination struct.
	DisallowUnknownFields bool
	// RejectNulls rejects any JSON null literal anywhere in the document (including root null).
	RejectNulls bool
	// RejectNullArrayElements rejects any JSON null element inside any array.
	RejectNullArrayElements bool
	// NonNullPaths rejects JSON null at any listed dot/wildcard path (for example,
	// "axioms", "steps", or "steps[*].clause").
	NonNullPaths []string
}

// DecodeReader reads a single JSON value from r and decodes it into dst under
// the strict validation rules configured in opts.
func DecodeReader(r io.Reader, dst any, opts Options) error {
	return decodeReader(r, dst, opts, nil)
}

func decodeReader(r io.Reader, dst any, opts Options, keys *KeySet) error {
	if isNilReader(r) {
		return errors.New("json reader is nil")
	}
	maxBytes, maxDepth, err := normalizeLimits(opts)
	if err != nil {
		return err
	}
	if err := validateDst(dst); err != nil {
		return err
	}
	buf, err := io.ReadAll(io.LimitReader(r, maxBytes+1))
	if err != nil {
		return fmt.Errorf("read json input: %w", err)
	}
	return validateAndDecode(buf, dst, maxBytes, maxDepth, opts, keys)
}

// DecodeBytes validates buf and decodes a single JSON value into dst under the
// strict validation rules configured in opts.
func DecodeBytes(buf []byte, dst any, opts Options) error {
	return decodeBytes(buf, dst, opts, nil)
}

func decodeBytes(buf []byte, dst any, opts Options, keys *KeySet) error {
	maxBytes, maxDepth, err := normalizeLimits(opts)
	if err != nil {
		return err
	}
	if err := validateDst(dst); err != nil {
		return err
	}
	return validateAndDecode(buf, dst, maxBytes, maxDepth, opts, keys)
}

func normalizeLimits(opts Options) (int64, int, error) {
	maxBytes := opts.MaxBytes
	if maxBytes == 0 {
		maxBytes = DefaultMaxBytes
	}
	if maxBytes < 0 || maxBytes == math.MaxInt64 {
		return 0, 0, fmt.Errorf("maxBytes must be in (0, MaxInt64), got %d", maxBytes)
	}
	maxDepth := opts.MaxDepth
	if maxDepth == 0 {
		maxDepth = DefaultMaxDepth
	}
	if maxDepth < 0 || maxDepth > MaxAllowedDepth {
		return 0, 0, fmt.Errorf("maxDepth must be in (0, %d], got %d", MaxAllowedDepth, maxDepth)
	}
	return maxBytes, maxDepth, nil
}

func validateDst(dst any) error {
	if dst == nil {
		return errors.New("json destination is nil")
	}
	v := reflect.ValueOf(dst)
	if v.Kind() != reflect.Pointer || v.IsNil() {
		return errors.New("json destination must be a non-nil pointer")
	}
	return nil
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

func validateAndDecode(buf []byte, dst any, maxBytes int64, maxDepth int, opts Options, keys *KeySet) error {
	if err := validateDocument(buf, maxBytes, maxDepth, opts, keys); err != nil {
		return err
	}
	dec := json.NewDecoder(bytes.NewReader(buf))
	if opts.DisallowUnknownFields {
		dec.DisallowUnknownFields()
	}
	return dec.Decode(dst)
}

func validateDocument(buf []byte, maxBytes int64, maxDepth int, opts Options, keys *KeySet) error {
	if int64(len(buf)) > maxBytes {
		return fmt.Errorf("json input exceeds maximum size of %d bytes", maxBytes)
	}
	if !utf8.Valid(buf) {
		return errors.New("json input is not valid UTF-8")
	}
	if err := rejectUnpairedJSONSurrogates(buf); err != nil {
		return err
	}

	nonNullSet := make(map[string]struct{}, len(opts.NonNullPaths))
	for _, p := range opts.NonNullPaths {
		nonNullSet[p] = struct{}{}
	}

	vdec := json.NewDecoder(bytes.NewReader(buf))
	vdec.UseNumber()
	if err := validateValue(vdec, 0, maxDepth, "", false, opts, nonNullSet, keys); err != nil {
		return err
	}
	extra, err := vdec.Token()
	if err != io.EOF {
		if err != nil {
			return fmt.Errorf("trailing invalid json data: %w", err)
		}
		return fmt.Errorf("unexpected trailing json token %v", extra)
	}

	return nil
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

func foldKey(s string) string {
	var b strings.Builder
	b.Grow(len(s))
	for _, r := range s {
		if r < utf8.RuneSelf {
			if r >= 'A' && r <= 'Z' {
				r += 'a' - 'A'
			}
			b.WriteByte(byte(r))
			continue
		}
		minR := r
		for f := unicode.SimpleFold(r); f != r; f = unicode.SimpleFold(f) {
			if f < minR {
				minR = f
			}
		}
		if minR >= 'A' && minR <= 'Z' {
			minR += 'a' - 'A'
		}
		b.WriteRune(minR)
	}
	return b.String()
}

func validateValue(
	dec *json.Decoder,
	depth, maxDepth int,
	path string,
	inArray bool,
	opts Options,
	nonNullSet map[string]struct{},
	keys *KeySet,
) error {
	tok, err := dec.Token()
	if err != nil {
		return fmt.Errorf("decode json token: %w", err)
	}
	if keys != nil && tok != json.Delim('{') {
		return errors.New("expected top-level json object")
	}
	if tok == nil {
		loc := path
		if loc == "" {
			loc = "root"
		}
		if opts.RejectNulls {
			return fmt.Errorf("json null value not allowed at %s", loc)
		}
		if inArray && opts.RejectNullArrayElements {
			return fmt.Errorf("json null array element not allowed at %s", loc)
		}
		if _, forbidden := nonNullSet[path]; forbidden {
			return fmt.Errorf("json null value not allowed at %s", loc)
		}
		return nil
	}

	delim, ok := tok.(json.Delim)
	if !ok {
		return nil
	}

	nextDepth := depth + 1
	if nextDepth > maxDepth {
		return fmt.Errorf("json nesting depth exceeds limit %d", maxDepth)
	}

	switch delim {
	case '{':
		seen := make(map[string]string)
		for dec.More() {
			kTok, err := dec.Token()
			if err != nil {
				return fmt.Errorf("decode object key: %w", err)
			}
			key, ok := kTok.(string)
			if !ok {
				return fmt.Errorf("expected string object key, got %T", kTok)
			}
			folded := foldKey(key)
			if prev, exists := seen[folded]; exists {
				if path == "" {
					if prev == key {
						return fmt.Errorf("duplicate json object key %q", key)
					}
					return fmt.Errorf("case-colliding duplicate json object key %q (conflicts with %q)", key, prev)
				}
				if prev == key {
					return fmt.Errorf("duplicate json object key %q at %s", key, path)
				}
				return fmt.Errorf("case-colliding duplicate json object key %q (conflicts with %q) at %s", key, prev, path)
			}
			seen[folded] = key

			childPath := key
			if path != "" {
				childPath = path + "." + key
			}
			if err := validateValue(dec, nextDepth, maxDepth, childPath, false, opts, nonNullSet, nil); err != nil {
				return err
			}
		}
		endTok, err := dec.Token()
		if err != nil {
			return fmt.Errorf("decode object closing brace: %w", err)
		}
		if endTok != json.Delim('}') {
			return fmt.Errorf("expected '}', got %v", endTok)
		}
		if keys != nil {
			keys.names = seen
		}
		return nil

	case '[':
		elemPath := path + "[*]"
		for dec.More() {
			if err := validateValue(dec, nextDepth, maxDepth, elemPath, true, opts, nonNullSet, nil); err != nil {
				return err
			}
		}
		endTok, err := dec.Token()
		if err != nil {
			return fmt.Errorf("decode array closing bracket: %w", err)
		}
		if endTok != json.Delim(']') {
			return fmt.Errorf("expected ']', got %v", endTok)
		}
		return nil

	default:
		return fmt.Errorf("unexpected json delimiter %q", delim)
	}
}
