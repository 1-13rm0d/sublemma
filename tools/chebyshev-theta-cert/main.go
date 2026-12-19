package main

import (
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"strings"
)

type outputSummary struct {
	OK           bool   `json:"ok"`
	Lo           uint64 `json:"lo"`
	Hi           uint64 `json:"hi"`
	SubW         uint64 `json:"sub_w"`
	SubsPerBlock uint64 `json:"subs_per_block"`
	Scale        uint64 `json:"scale"`
	Namespace    string `json:"namespace"`
	Theorem      string `json:"theorem"`
	SmallBound   uint64 `json:"small_bound"`
	SmallPrimes  int    `json:"small_primes"`
	TotalPrimes  int    `json:"total_primes"`
	AccSmall     string `json:"acc_small"`
	AccLo        string `json:"acc_lo"`
	AccHi        string `json:"acc_hi"`
	MinMarginNum string `json:"min_margin_scaled"`
	MinMarginAt  uint64 `json:"min_margin_at"`
	P1Blocks     int    `json:"p1_blocks"`
	P1TailLen    uint64 `json:"p1_tail_len"`
	P2Blocks     int    `json:"p2_blocks"`
	P2TailLen    uint64 `json:"p2_tail_len"`
	EmittedPath  string `json:"emitted_path,omitempty"`
	EmittedBytes int    `json:"emitted_bytes,omitempty"`
}

func decodeSpec(r io.Reader) (Spec, error) {
	dec := json.NewDecoder(io.LimitReader(r, 1<<20))
	dec.DisallowUnknownFields()
	var s Spec
	if err := dec.Decode(&s); err != nil {
		return Spec{}, fmt.Errorf("invalid JSON spec: %w", err)
	}
	if err := dec.Decode(&struct{}{}); err != io.EOF {
		return Spec{}, errors.New("trailing data after JSON spec")
	}
	return s, nil
}

func writeNoClobber(path string, data []byte) error {
	f, err := os.OpenFile(path, os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0o644)
	if err != nil {
		return err
	}
	if _, err := f.Write(data); err != nil {
		_ = f.Close()
		_ = os.Remove(path)
		return err
	}
	return f.Close()
}

func run(args []string, stdin io.Reader, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("chebyshev-theta-cert", flag.ContinueOnError)
	fs.SetOutput(stderr)

	specPath := fs.String("spec", "", "Path to JSON spec (or '-' for stdin); alternative to -lo/-hi flags.")
	loFlag := fs.Uint64("lo", 0, "Lower endpoint (exclusive).")
	hiFlag := fs.Uint64("hi", 0, "Upper endpoint (inclusive).")
	subWFlag := fs.Uint64("subw", 0, "Sub-block width (multiple of 64; default 512).")
	subsFlag := fs.Uint64("subs-per-block", 0, "Sub-blocks per kernel block (default 128).")
	scaleFlag := fs.Uint64("scale", 0, "Integer scaling factor (default 1000000).")
	nsFlag := fs.String("namespace", "", "Lean namespace (default ChebyshevThetaCert).")
	thmFlag := fs.String("theorem", "", "Lean theorem name.")
	format := fs.String("format", "json", "Output format: json or markdown.")
	emitPath := fs.String("emit", "", "Optional output path for standalone Lean 4 proof (no-clobber).")

	if err := fs.Parse(args); err != nil {
		return 2
	}
	if *format != "json" && *format != "markdown" {
		fmt.Fprintf(stderr, "invalid -format %q (want json or markdown)\n", *format)
		return 2
	}

	var spec Spec
	if *specPath != "" {
		if *specPath == "-" {
			var err error
			spec, err = decodeSpec(stdin)
			if err != nil {
				fmt.Fprintf(stderr, "%v\n", err)
				return 2
			}
		} else {
			f, err := os.Open(*specPath)
			if err != nil {
				fmt.Fprintf(stderr, "open spec: %v\n", err)
				return 2
			}
			defer f.Close()
			spec, err = decodeSpec(f)
			if err != nil {
				fmt.Fprintf(stderr, "%v\n", err)
				return 2
			}
		}
	} else {
		spec = Spec{
			Lo:           *loFlag,
			Hi:           *hiFlag,
			SubW:         *subWFlag,
			SubsPerBlock: *subsFlag,
			Scale:        *scaleFlag,
			Namespace:    *nsFlag,
			Theorem:      *thmFlag,
		}
	}

	if err := spec.NormalizeAndValidate(); err != nil {
		fmt.Fprintf(stderr, "invalid spec: %v\n", err)
		return 2
	}

	cert, err := Generate(spec)
	if err != nil {
		fmt.Fprintf(stderr, "certificate rejected: %v\n", err)
		return 1
	}

	summary := outputSummary{
		OK:           true,
		Lo:           cert.Spec.Lo,
		Hi:           cert.Spec.Hi,
		SubW:         cert.Spec.SubW,
		SubsPerBlock: cert.Spec.SubsPerBlock,
		Scale:        cert.Spec.Scale,
		Namespace:    cert.Spec.Namespace,
		Theorem:      cert.Spec.Theorem,
		SmallBound:   cert.SmallBound,
		SmallPrimes:  len(cert.SmallPrimes),
		TotalPrimes:  cert.TotalPrimes,
		AccSmall:     cert.AccSmall.String(),
		AccLo:        cert.AccLo.String(),
		AccHi:        cert.AccHi.String(),
		MinMarginNum: cert.MinMarginNum.String(),
		MinMarginAt:  cert.MinMarginAt,
		P1Blocks:     len(cert.P1Blocks),
		P2Blocks:     len(cert.P2Blocks),
	}
	if cert.P1Tail != nil {
		summary.P1TailLen = cert.P1Tail.Len
	}
	if cert.P2Tail != nil {
		summary.P2TailLen = cert.P2Tail.Len
	}

	if *emitPath != "" {
		leanSrc := []byte(cert.EmitLean())
		if err := writeNoClobber(*emitPath, leanSrc); err != nil {
			fmt.Fprintf(stderr, "emit Lean failed: %v\n", err)
			return 2
		}
		summary.EmittedPath = *emitPath
		summary.EmittedBytes = len(leanSrc)
	}

	if *format == "json" {
		enc := json.NewEncoder(stdout)
		enc.SetIndent("", "  ")
		if err := enc.Encode(summary); err != nil {
			fmt.Fprintf(stderr, "write json: %v\n", err)
			return 2
		}
	} else {
		var sb strings.Builder
		fmt.Fprintf(&sb, "## Chebyshev Theta Certificate: (%d, %d]\n\n", summary.Lo, summary.Hi)
		fmt.Fprintf(&sb, "- Theorem: `%s.%s`\n", summary.Namespace, summary.Theorem)
		fmt.Fprintf(&sb, "- Small primes: `%d` (<= `%d`), total primes: `%d`\n", summary.SmallPrimes, summary.SmallBound, summary.TotalPrimes)
		fmt.Fprintf(&sb, "- Scale: `%d`, sub-block width: `%d`, blocks: phase1=`%d` (tail `%d`), phase2=`%d` (tail `%d`)\n",
			summary.Scale, summary.SubW, summary.P1Blocks, summary.P1TailLen, summary.P2Blocks, summary.P2TailLen)
		fmt.Fprintf(&sb, "- Scaled bounds: `theta(lo) <= %s`, `theta(hi) <= %s`, min margin `%s` at `%d`\n",
			summary.AccLo, summary.AccHi, summary.MinMarginNum, summary.MinMarginAt)
		if summary.EmittedPath != "" {
			fmt.Fprintf(&sb, "- Emitted Lean: `%s` (`%d` bytes)\n", summary.EmittedPath, summary.EmittedBytes)
		}
		if _, err := io.WriteString(stdout, sb.String()); err != nil {
			fmt.Fprintf(stderr, "write markdown: %v\n", err)
			return 2
		}
	}
	return 0
}

func main() {
	os.Exit(run(os.Args[1:], os.Stdin, os.Stdout, os.Stderr))
}
