package strictjson

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"net"
	"net/url"
	"strings"
	"testing"
)

func TestDecodeStrictRejectsDuplicatesTrailingNullsAndLimits(t *testing.T) {
	type step struct {
		Clause []int `json:"clause"`
	}
	type doc struct {
		Axioms [][]int `json:"axioms"`
		Steps  []step  `json:"steps"`
	}

	// Valid positive control including empty clause [].
	var ok doc
	if err := DecodeBytes(
		[]byte(`{"axioms":[[1],[-1]],"steps":[{"clause":[]}]}`),
		&ok,
		Options{DisallowUnknownFields: true, RejectNulls: true},
	); err != nil {
		t.Fatalf("valid JSON rejected: %v", err)
	}
	if len(ok.Axioms) != 2 || len(ok.Steps) != 1 || ok.Steps[0].Clause == nil || len(ok.Steps[0].Clause) != 0 {
		t.Fatalf("unexpected decoded doc: %+v", ok)
	}

	cases := []struct {
		name string
		raw  []byte
		opts Options
	}{
		{
			name: "top-level duplicate key",
			raw:  []byte(`{"axioms":[[1]],"axioms":[[-1]]}`),
			opts: Options{DisallowUnknownFields: true},
		},
		{
			name: "case-colliding duplicate key",
			raw:  []byte(`{"axioms":[[1]],"Axioms":[]}`),
			opts: Options{DisallowUnknownFields: true, RejectNulls: true},
		},
		{
			name: "nested duplicate key inside array object",
			raw:  []byte(`{"axioms":[[1]],"steps":[{"clause":[1],"clause":[]}]}`),
			opts: Options{DisallowUnknownFields: true},
		},
		{
			name: "nested case-colliding duplicate key inside array object",
			raw:  []byte(`{"axioms":[[1]],"steps":[{"clause":[1],"Clause":[]}]}`),
			opts: Options{DisallowUnknownFields: true},
		},
		{
			name: "unicode EqualFold colliding duplicate key",
			raw:  []byte("{\"axioms\":[[1]],\"steps\":[{\"clause\":[1],\"clau\u017fe\":[]}]}"),
			opts: Options{DisallowUnknownFields: true},
		},
		{
			name: "trailing token",
			raw:  []byte(`{"axioms":[[1]]} {"extra":1}`),
			opts: Options{DisallowUnknownFields: true},
		},
		{
			name: "unknown field",
			raw:  []byte(`{"axioms":[[1]],"unknown":true}`),
			opts: Options{DisallowUnknownFields: true},
		},
		{
			name: "null array element via RejectNullArrayElements",
			raw:  []byte(`{"axioms":[null]}`),
			opts: Options{RejectNullArrayElements: true},
		},
		{
			name: "null nested array element via RejectNullArrayElements",
			raw:  []byte(`{"axioms":[[1,null]]}`),
			opts: Options{RejectNullArrayElements: true},
		},
		{
			name: "null required slice field via NonNullPaths",
			raw:  []byte(`{"axioms":[[1]],"steps":[{"clause":null}]}`),
			opts: Options{NonNullPaths: []string{"axioms", "steps", "steps[*].clause"}},
		},
		{
			name: "root null via RejectNulls",
			raw:  []byte(`null`),
			opts: Options{RejectNulls: true},
		},
		{
			name: "invalid UTF-8",
			raw:  []byte("{\"axioms\":[[1]],\"name\":\"\xff\"}"),
			opts: Options{},
		},
		{
			name: "unpaired high surrogate",
			raw:  []byte(`{"axioms":[[1]],"name":"\uD800"}`),
			opts: Options{},
		},
		{
			name: "unpaired low surrogate",
			raw:  []byte(`{"axioms":[[1]],"name":"\uDC00"}`),
			opts: Options{},
		},
		{
			name: "exceeds max depth",
			raw:  []byte(`{"axioms":[[1]]}`),
			opts: Options{MaxDepth: 2},
		},
		{
			name: "exceeds max bytes",
			raw:  []byte(`{"axioms":[[1]]}`),
			opts: Options{MaxBytes: 8},
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			var got doc
			if err := DecodeBytes(tc.raw, &got, tc.opts); err == nil {
				t.Fatalf("expected error for %s, got nil (decoded=%+v)", tc.name, got)
			}
			var gotReader doc
			if err := DecodeReader(bytes.NewReader(tc.raw), &gotReader, tc.opts); err == nil {
				t.Fatalf("expected DecodeReader error for %s, got nil", tc.name)
			}
		})
	}
}

func TestDecodeStrictValidationErrors(t *testing.T) {
	var nilBuf *bytes.Reader
	var out struct{}
	if err := DecodeReader(nil, &out, Options{}); err == nil {
		t.Fatal("expected error on nil reader")
	}
	if err := DecodeReader(nilBuf, &out, Options{}); err == nil {
		t.Fatal("expected error on typed nil reader")
	}
	if err := DecodeBytes([]byte(`{}`), nil, Options{}); err == nil {
		t.Fatal("expected error on nil dst")
	}
	if err := DecodeBytes([]byte(`{}`), out, Options{}); err == nil {
		t.Fatal("expected error on non-pointer dst")
	}
	if err := DecodeBytes([]byte(`{}`), &out, Options{MaxBytes: -1}); err == nil {
		t.Fatal("expected error on negative MaxBytes")
	}
	if err := DecodeBytes([]byte(`{}`), &out, Options{MaxDepth: -1}); err == nil {
		t.Fatal("expected error on negative MaxDepth")
	}
	if err := DecodeBytes([]byte(`{}`), &out, Options{MaxDepth: MaxAllowedDepth + 1}); err == nil {
		t.Fatal("expected error on excessive MaxDepth")
	}
}

func TestRedactURLAndErrors(t *testing.T) {
	secretURL := "https://user:secret@host/path?token=xyz#frag"
	redacted := RedactURL(secretURL)
	for _, leak := range []string{"user", "secret", "token", "xyz", "frag"} {
		if strings.Contains(redacted, leak) {
			t.Fatalf("RedactURL(%q) = %q leaked %q", secretURL, redacted, leak)
		}
	}
	if !strings.Contains(redacted, "https://") || !strings.Contains(redacted, "host/path") {
		t.Fatalf("RedactURL(%q) = %q lost scheme/host/path", secretURL, redacted)
	}

	// Malformed URLs (including slash in password before @ and schemeless user:secret@host) must fail closed.
	for _, bad := range []string{
		"https://user:secret@host:badport/path?token=xyz",
		"https://user:pa/ss@host:badport/path?token=xyz",
		"user:secret@host/path?token=xyz",
	} {
		redactedBad := RedactURL(bad)
		for _, leak := range []string{"user", "secret", "pa/ss", "token", "xyz"} {
			if strings.Contains(redactedBad, leak) {
				t.Fatalf("RedactURL(%q) = %q leaked %q", bad, redactedBad, leak)
			}
		}
	}
	malformed := "https://user:secret@host:badport/path?token=xyz"

	// *url.Error and wrapped *url.Error preserve sentinel causes while redacting secrets.
	uErr := &url.Error{
		Op:  "Get",
		URL: secretURL,
		Err: context.DeadlineExceeded,
	}
	safeErr := RedactError(uErr)
	if !errors.Is(safeErr, context.DeadlineExceeded) {
		t.Fatalf("RedactError lost context.DeadlineExceeded sentinel: %v", safeErr)
	}
	for _, leak := range []string{"user", "secret", "token", "xyz", "frag"} {
		if strings.Contains(safeErr.Error(), leak) {
			t.Fatalf("RedactError(*url.Error) = %q leaked %q", safeErr.Error(), leak)
		}
	}

	wrapped := fmt.Errorf("fetch failed: %w", uErr)
	safeWrapped := RedactError(wrapped)
	if !errors.Is(safeWrapped, context.DeadlineExceeded) {
		t.Fatalf("RedactError(wrapped) lost context.DeadlineExceeded sentinel: %v", safeWrapped)
	}
	for _, leak := range []string{"user", "secret", "token", "xyz", "frag"} {
		if strings.Contains(safeWrapped.Error(), leak) {
			t.Fatalf("RedactError(wrapped) = %q leaked %q", safeWrapped.Error(), leak)
		}
	}

	// Plain error with embedded URL (e.g. from url.Parse) is redacted.
	_, parseErr := url.Parse("https://user:secret@host:badport/path?token=xyz")
	if parseErr == nil {
		t.Fatal("expected url.Parse to fail on badport")
	}
	safeParseErr := FormatHTTPError("GET", malformed, parseErr)
	for _, leak := range []string{"user", "secret", "token", "xyz"} {
		if strings.Contains(safeParseErr.Error(), leak) {
			t.Fatalf("FormatHTTPError = %q leaked %q", safeParseErr.Error(), leak)
		}
	}

	// Joined errors (errors.Join and multi-%w) preserve all sentinels and redact every child URL.
	sentinelA := errors.New("sentinel-a")
	sentinelB := errors.New("sentinel-b")
	joined := errors.Join(uErr, sentinelA, fmt.Errorf("other %s: %w", secretURL, sentinelB))
	safeJoined := RedactError(joined)
	for _, want := range []error{context.DeadlineExceeded, sentinelA, sentinelB} {
		if !errors.Is(safeJoined, want) {
			t.Fatalf("RedactError(joined) lost sentinel %v: %v", want, safeJoined)
		}
	}
	var gotURLErr *url.Error
	if !errors.As(safeJoined, &gotURLErr) {
		t.Fatalf("RedactError(joined) lost *url.Error: %v", safeJoined)
	}
	for _, leak := range []string{"user", "secret", "token", "xyz", "frag"} {
		if strings.Contains(safeJoined.Error(), leak) {
			t.Fatalf("RedactError(joined) = %q leaked %q", safeJoined.Error(), leak)
		}
		if strings.Contains(gotURLErr.Error(), leak) {
			t.Fatalf("unwrapped *url.Error = %q leaked %q", gotURLErr.Error(), leak)
		}
	}

	multiWrap := fmt.Errorf("outer %s: %w / %w", secretURL, sentinelA, sentinelB)
	safeMulti := RedactError(multiWrap)
	if !errors.Is(safeMulti, sentinelA) || !errors.Is(safeMulti, sentinelB) {
		t.Fatalf("RedactError(multiWrap) lost sentinels: %v", safeMulti)
	}
	for _, leak := range []string{"user", "secret", "token", "xyz", "frag"} {
		if strings.Contains(safeMulti.Error(), leak) {
			t.Fatalf("RedactError(multiWrap) = %q leaked %q", safeMulti.Error(), leak)
		}
	}

	// Typed transport errors (*net.OpError) wrapped inside *url.Error survive errors.As.
	netErr := &net.OpError{Op: "dial", Net: "tcp", Err: errors.New("refused")}
	wrappedNet := fmt.Errorf("wrap: %w", &url.Error{Op: "Get", URL: secretURL, Err: netErr})
	safeNet := RedactError(wrappedNet)
	var gotOpErr *net.OpError
	if !errors.As(safeNet, &gotOpErr) || gotOpErr != netErr {
		t.Fatalf("RedactError lost *net.OpError via errors.As: %v", safeNet)
	}
	for _, leak := range []string{"user", "secret", "token", "xyz", "frag"} {
		if strings.Contains(safeNet.Error(), leak) {
			t.Fatalf("RedactError(wrappedNet) = %q leaked %q", safeNet.Error(), leak)
		}
	}

	// Non-comparable error types (e.g., named slice error) must not panic in single or joined chains.
	nonComp := sliceError{"plain failure"}
	if got := RedactError(fmt.Errorf("wrap: %w", nonComp)); got == nil || !strings.Contains(got.Error(), "plain failure") {
		t.Fatalf("unexpected RedactError result for wrapped non-comparable error: %v", got)
	}
	if got := RedactError(errors.Join(nonComp, uErr)); got == nil || !strings.Contains(got.Error(), "plain failure") {
		t.Fatalf("unexpected RedactError result for joined non-comparable error: %v", got)
	} else {
		for _, leak := range []string{"user", "secret", "token", "xyz", "frag"} {
			if strings.Contains(got.Error(), leak) {
				t.Fatalf("RedactError(joined nonComp) = %q leaked %q", got.Error(), leak)
			}
		}
	}
}

type sliceError []string

func (s sliceError) Error() string { return strings.Join(s, "; ") }
