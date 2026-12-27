package certkit

import (
	"bufio"
	"errors"
	"strings"
	"testing"
	"text/tabwriter"
)

func TestValidateTheoremName(t *testing.T) {
	reserved := []string{"cert_check", "cert_check_spec", "cert_main"}
	for _, ok := range []string{"my_cert", "Cert_check", "cert_check2", "cert_main_alt"} {
		if err := ValidateTheoremName(ok, "theorem_name", reserved); err != nil {
			t.Fatalf("ValidateTheoremName(%q) error: %v", ok, err)
		}
	}
	if err := ValidateTheoremName("my_cert", "theorem_name", nil); err != nil {
		t.Fatalf("nil reserved list: %v", err)
	}
	for _, tc := range []struct {
		name string
		want string
	}{
		{"", "empty"},
		{"1bad", "must start"},
		{"a.b", "invalid byte"},
		{"theorem", "reserved"},
		{"sorry", "reserved"},
		{"Nat", "reserved"},
		{"at", "reserved Lean keyword"},
		{"calc", "reserved Lean keyword"},
		{"termination_by", "reserved Lean keyword"},
		{"decreasing_by", "reserved Lean keyword"},
		{"this", "reserved Lean keyword"},
		{"cert_check", "collides"},
		{"cert_check_spec", "collides"},
		{"cert_main", "collides"},
	} {
		err := ValidateTheoremName(tc.name, "theorem_name", reserved)
		if err == nil || !strings.Contains(err.Error(), tc.want) || !strings.HasPrefix(err.Error(), "theorem_name: ") {
			t.Fatalf("ValidateTheoremName(%q) = %v; want error containing %q", tc.name, err, tc.want)
		}
	}
	for keyword := range theoremNameExtraKeywords {
		if err := ValidateTheoremName(keyword, "theorem_name", nil); err == nil {
			t.Fatalf("extra keyword %q accepted", keyword)
		}
	}
}

func TestValidateDottedTheoremName(t *testing.T) {
	reserved := []string{"chabautyCertOK", "powInt", "Custom.ExactCollision"}
	exact256 := strings.Repeat("A", 128) + "." + strings.Repeat("B", 127) // 128 + 1 + 127 = 256
	for _, ok := range []string{
		"my_cert",
		"ChabautyDescent.Cert",
		"ChabautyDescentCert.main",
		"A.B.C_1",
		exact256,
	} {
		if err := ValidateDottedTheoremName(ok, "theorem_name", reserved); err != nil {
			t.Fatalf("ValidateDottedTheoremName(%q) error: %v", ok, err)
		}
	}
	if err := ValidateDottedTheoremName("ChabautyDescent.Cert", "theorem_name", nil); err != nil {
		t.Fatalf("nil reserved list: %v", err)
	}
	over256 := strings.Repeat("A", 128) + "." + strings.Repeat("B", 128) // 257 bytes
	segOver128 := "Ns." + strings.Repeat("x", 129)
	for _, tc := range []struct {
		name string
		want string
	}{
		{"", "empty"},
		{over256, "exceeds limit"},
		{segOver128, "exceeds limit"},
		{".Foo", "empty segment"},
		{"Foo.", "empty segment"},
		{"Foo..Bar", "empty segment"},
		{"1bad.Cert", "must start"},
		{"Foo.1bad", "must start"},
		{"Foo.bar-baz", "invalid byte"},
		{"theorem", "reserved"},
		{"syntax", "reserved"},
		{"Foo.def", "reserved"},
		{"Foo.syntax", "reserved"},
		{"macro.Bar", "reserved"},
		{"Nat.Cert", "reserved"},
		{"Foo.constant", "reserved"},
		{"throw.Cert", "reserved"},
		{"_root_", "reserved"},
		{"_root_.Cert", "reserved"},
		{"Foo._root_", "reserved"},
		{"Foo._root_.Cert", "reserved"},
		{"Foo.at", "reserved Lean keyword"},
		{"chabautyCertOK", "collides"},
		{"Foo.chabautyCertOK", "collides"},
		{"Foo.Bar.powInt", "collides"},
		{"Custom.ExactCollision", "collides"},
	} {
		err := ValidateDottedTheoremName(tc.name, "theorem_name", reserved)
		if err == nil || !strings.Contains(err.Error(), tc.want) || !strings.HasPrefix(err.Error(), "theorem_name: ") {
			t.Fatalf("ValidateDottedTheoremName(%q) = %v; want error containing %q", tc.name, err, tc.want)
		}
	}
}

type errWriter struct{ err error }

func (w errWriter) Write(p []byte) (int, error) { return 0, w.err }

type flushStub struct{ err error }

func (f *flushStub) Flush() error { return f.err }

type flushFunc func() error

func (f flushFunc) Flush() error { return f() }

type flushSlice []byte

func (flushSlice) Flush() error { return nil }

type flushMap map[string]int

func (flushMap) Flush() error { return nil }

type flushChan chan struct{}

func (flushChan) Flush() error { return nil }

type flushValue struct{}

func (flushValue) Flush() error { return nil }

func TestFlushChecked(t *testing.T) {
	sink := errors.New("disk full")

	tw := tabwriter.NewWriter(errWriter{sink}, 0, 4, 1, ' ', 0)
	if _, err := tw.Write([]byte("a\tb\n")); err != nil {
		t.Fatalf("buffered tabwriter write: %v", err)
	}
	if err := FlushChecked(tw); !errors.Is(err, sink) {
		t.Fatalf("tabwriter flush err = %v; want wrapped %v", err, sink)
	}

	bw := bufio.NewWriter(errWriter{sink})
	if _, err := bw.WriteString("pending"); err != nil {
		t.Fatalf("buffered write: %v", err)
	}
	if err := FlushChecked(bw); !errors.Is(err, sink) {
		t.Fatalf("bufio flush err = %v; want wrapped %v", err, sink)
	}

	var out strings.Builder
	ok := tabwriter.NewWriter(&out, 0, 4, 1, ' ', 0)
	if _, err := ok.Write([]byte("a\tb\n")); err != nil {
		t.Fatal(err)
	}
	if err := FlushChecked(ok); err != nil || out.String() != "a b\n" {
		t.Fatalf("clean flush: err=%v out=%q", err, out.String())
	}

	if err := FlushChecked(nil); err == nil {
		t.Fatal("nil interface accepted")
	}
	var typedNil *flushStub
	if err := FlushChecked(typedNil); err == nil {
		t.Fatal("typed nil pointer accepted")
	}
	var typedNilTab *tabwriter.Writer
	if err := FlushChecked(typedNilTab); err == nil {
		t.Fatal("typed nil *tabwriter.Writer accepted")
	}
	for name, w := range map[string]interface{ Flush() error }{
		"func":  flushFunc(nil),
		"slice": flushSlice(nil),
		"map":   flushMap(nil),
		"chan":  flushChan(nil),
	} {
		if err := FlushChecked(w); err == nil || err.Error() != "flush: nil writer" {
			t.Fatalf("typed nil %s writer: err = %v; want nil-writer error", name, err)
		}
	}
	for name, w := range map[string]interface{ Flush() error }{
		"func":   flushFunc(func() error { return nil }),
		"slice":  flushSlice{},
		"map":    flushMap{},
		"chan":   make(flushChan),
		"struct": flushValue{},
	} {
		if err := FlushChecked(w); err != nil {
			t.Fatalf("non-nil %s writer: err = %v", name, err)
		}
	}
	if err := FlushChecked(flushFunc(func() error { return sink })); !errors.Is(err, sink) {
		t.Fatalf("func flush err = %v; want wrapped %v", err, sink)
	}
	if err := FlushChecked(&flushStub{err: sink}); !errors.Is(err, sink) {
		t.Fatalf("stub flush err = %v", err)
	}
	if err := FlushChecked(&flushStub{}); err != nil {
		t.Fatalf("stub clean flush err = %v", err)
	}
}

func TestRequireUnique(t *testing.T) {
	if err := RequireUnique([]int{}, "ranks"); err != nil {
		t.Fatalf("empty: %v", err)
	}
	if err := RequireUnique([]int(nil), "ranks"); err != nil {
		t.Fatalf("nil: %v", err)
	}
	if err := RequireUnique([]int{3, 1, 2}, "ranks"); err != nil {
		t.Fatalf("distinct: %v", err)
	}
	err := RequireUnique([]int{3, 1, 2, 1}, "ranks")
	if err == nil || err.Error() != "ranks: duplicate entry at index 3 (first seen at index 1)" {
		t.Fatalf("duplicate ints: %v", err)
	}
	type facet [3]int
	if err := RequireUnique([]facet{{0, 1, 2}, {0, 1, 3}}, "facets"); err != nil {
		t.Fatalf("distinct facets: %v", err)
	}
	if err := RequireUnique([]facet{{0, 1, 2}, {0, 1, 2}}, "facets"); err == nil {
		t.Fatal("duplicate facets accepted")
	}
	err = RequireUnique([]string{"\x1b[2Jevil", "\x1b[2Jevil"}, "names")
	if err == nil || strings.Contains(err.Error(), "\x1b") {
		t.Fatalf("duplicate strings: err = %q; want error without echoed value", err)
	}
}

func TestRequireContiguousSteps(t *testing.T) {
	for _, tc := range []struct {
		name  string
		pairs [][2]int
		want  string
	}{
		{"nil", nil, "chain: empty step chain"},
		{"empty", [][2]int{}, "chain: empty step chain"},
		{"single", [][2]int{{4, 7}}, ""},
		{"self loop", [][2]int{{4, 4}}, ""},
		{"contiguous", [][2]int{{0, 1}, {1, 5}, {5, 2}}, ""},
		{"gap at start", [][2]int{{0, 1}, {2, 3}, {3, 4}}, "chain: step 1 does not start where step 0 ends"},
		{"gap at end", [][2]int{{0, 1}, {1, 2}, {3, 4}}, "chain: step 2 does not start where step 1 ends"},
		{"reversed step", [][2]int{{0, 1}, {0, 1}}, "chain: step 1 does not start where step 0 ends"},
	} {
		err := RequireContiguousSteps(tc.pairs, "chain")
		if tc.want == "" {
			if err != nil {
				t.Fatalf("%s: unexpected error %v", tc.name, err)
			}
			continue
		}
		if err == nil || err.Error() != tc.want {
			t.Fatalf("%s: err = %v; want %q", tc.name, err, tc.want)
		}
	}
	if err := RequireContiguousSteps([][2]string{{"a", "b"}, {"b", "c"}}, "words"); err != nil {
		t.Fatalf("string chain: %v", err)
	}
}
