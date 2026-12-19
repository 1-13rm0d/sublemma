package main

import (
	"crypto/sha256"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"sort"
	"strings"
	"time"

	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
)

type report struct {
	OK                 bool           `json:"ok"`
	Mode               string         `json:"mode"`
	Status             string         `json:"status"`
	NodeCount          int            `json:"node_count"`
	LeafCounts         map[string]int `json:"leaf_counts,omitempty"`
	PackedParts        int            `json:"packed_parts"`
	EstimatedLeanBytes int            `json:"estimated_lean_bytes"`
	EmittedPath        string         `json:"emitted_path,omitempty"`
	SpecSHA256         string         `json:"spec_sha256"`
	Error              string         `json:"error,omitempty"`
}

func main() {
	os.Exit(run(os.Args[1:], os.Stdin, os.Stdout, os.Stderr))
}

func run(args []string, stdin io.Reader, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("abundance-tree-cert", flag.ContinueOnError)
	fs.SetOutput(stderr)

	specPath := fs.String("spec", "", "JSON specification file, or - for stdin (quasi_perfect, unitary_perfect, odd_weird, ratio_window)")
	format := fs.String("format", "json", "report format: json or markdown")
	emitPath := fs.String("emit", "", "optional Lean certificate output path")
	wrapper := fs.String("wrapper", "standalone", "Lean wrapper: standalone or oma")
	force := fs.Bool("force", false, "replace an existing regular output file")
	timing := fs.Bool("timing", false, "print elapsed time to stderr")

	if err := fs.Parse(args); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return 0
		}
		return 2
	}
	if fs.NArg() > 0 {
		fmt.Fprintf(stderr, "unexpected positional argument: %s\n",
			safefile.SanitizeField(fs.Arg(0)))
		return 2
	}
	if *specPath == "" {
		fmt.Fprintln(stderr, "-spec is required (use - for stdin)")
		return 2
	}
	if *format != "json" && *format != "markdown" {
		fmt.Fprintln(stderr, "-format must be json or markdown")
		return 2
	}
	if *wrapper != "standalone" && *wrapper != "oma" {
		fmt.Fprintln(stderr, "-wrapper must be standalone or oma")
		return 2
	}

	if *timing {
		start := time.Now()
		defer func() {
			fmt.Fprintf(stderr, "elapsed: %s\n", time.Since(start))
		}()
	}

	raw, err := readSpecInput(*specPath, stdin)
	if err != nil {
		fmt.Fprintf(stderr, "read spec: %s\n", safefile.SanitizeField(err.Error()))
		return 2
	}
	spec, err := ParseSpec(raw)
	if err != nil {
		fmt.Fprintf(stderr, "invalid spec: %s\n", safefile.SanitizeField(err.Error()))
		return 2
	}

	result := report{
		Mode:       spec.Mode,
		SpecSHA256: fmt.Sprintf("%x", sha256.Sum256(raw)),
	}

	var tree *TreeNode
	var stats VerifyStats
	if spec.Tree != nil {
		tree = spec.Tree
		stats, err = VerifyTree(spec, tree)
		if err != nil {
			result.Status = "rejected"
		} else {
			result.Status = "verified"
			result.OK = true
		}
	} else {
		tree, stats, err = SearchTree(spec)
		switch {
		case err == nil:
			result.Status = "excluded"
			result.OK = true
		case errors.Is(err, ErrBudgetExceeded):
			result.Status = "budget_exceeded"
		case errors.Is(err, ErrInconclusive):
			result.Status = "inconclusive"
		default:
			result.Status = "error"
		}
	}
	result.NodeCount = stats.NodeCount
	result.LeafCounts = stats.LeafCounts

	if err != nil {
		result.Error = safefile.SanitizeField(err.Error())
	}

	if result.OK {
		emitWrapper := *wrapper
		if *emitPath == "" {
			emitWrapper = "standalone"
		}
		src, parts, emitErr := EmitLean(spec, tree, emitWrapper)
		if emitErr == nil {
			result.EstimatedLeanBytes = len(src)
			if *emitPath != "" {
				emitErr = safefile.PublishAtomic(*emitPath, []byte(src),
					safefile.PublishOptions{Mode: 0o644, Force: *force})
			}
		}
		if emitErr != nil {
			result.OK = false
			result.Status = "error"
			result.Error = safefile.SanitizeField(emitErr.Error())
		} else if *emitPath != "" {
			result.PackedParts = parts
			result.EmittedPath = *emitPath
		}
	}

	if err := writeReport(stdout, *format, result); err != nil {
		fmt.Fprintf(stderr, "write report: %s\n", safefile.SanitizeField(err.Error()))
		return 1
	}
	if !result.OK {
		return 1
	}
	return 0
}

func readSpecInput(path string, stdin io.Reader) ([]byte, error) {
	r := stdin
	if path != "-" {
		f, err := os.Open(path)
		if err != nil {
			return nil, err
		}
		defer f.Close()
		r = f
	}

	raw, err := io.ReadAll(io.LimitReader(r, maxSpecBytes+1))
	if err != nil {
		return nil, err
	}
	if int64(len(raw)) > maxSpecBytes {
		return nil, fmt.Errorf("spec exceeds %d bytes", maxSpecBytes)
	}
	return raw, nil
}

func writeReport(w io.Writer, format string, result report) error {
	if format == "json" {
		enc := json.NewEncoder(w)
		enc.SetIndent("", "  ")
		return enc.Encode(result)
	}

	keys := make([]string, 0, len(result.LeafCounts))
	for kind := range result.LeafCounts {
		keys = append(keys, kind)
	}
	sort.Strings(keys)

	leaves := make([]string, 0, len(keys))
	for _, kind := range keys {
		leaves = append(leaves, fmt.Sprintf("%s: %d", kind, result.LeafCounts[kind]))
	}
	leafSummary := strings.Join(leaves, ", ")
	if leafSummary == "" {
		leafSummary = "-"
	}

	var b strings.Builder
	b.WriteString("## Abundance tree certificate\n\n")
	b.WriteString("| Field | Value |\n")
	b.WriteString("| --- | --- |\n")
	fmt.Fprintf(&b, "| Mode | %s |\n", markdownCell(result.Mode))
	fmt.Fprintf(&b, "| Status | %s |\n", markdownCell(result.Status))
	fmt.Fprintf(&b, "| OK | %t |\n", result.OK)
	fmt.Fprintf(&b, "| Node count | %d |\n", result.NodeCount)
	fmt.Fprintf(&b, "| Leaf counts | %s |\n", markdownCell(leafSummary))
	fmt.Fprintf(&b, "| Packed parts | %d |\n", result.PackedParts)
	fmt.Fprintf(&b, "| Estimated Lean bytes | %d |\n", result.EstimatedLeanBytes)
	fmt.Fprintf(&b, "| Spec SHA-256 | `%s` |\n", result.SpecSHA256)
	if result.EmittedPath != "" {
		fmt.Fprintf(&b, "| Emitted path | %s |\n", markdownCell(result.EmittedPath))
	}
	if result.Error != "" {
		fmt.Fprintf(&b, "| Error | %s |\n", markdownCell(result.Error))
	}

	_, err := io.WriteString(w, b.String())
	return err
}

func markdownCell(s string) string {
	s = safefile.SanitizeField(s)
	return strings.NewReplacer(
		`\`, `\\`,
		`|`, `\|`,
		"\r", " ",
		"\n", " ",
	).Replace(s)
}
