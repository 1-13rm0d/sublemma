package main

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"os"
	"strings"
	"time"
	"unicode"

	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
)

const (
	exitOK       = 0
	exitRejected = 1
	exitUsage    = 2
)

func main() {
	os.Exit(run(os.Args[1:], os.Stdin, os.Stdout, os.Stderr))
}

func run(args []string, stdin io.Reader, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("prime-bound-cert", flag.ContinueOnError)
	var flagErr bytes.Buffer
	fs.SetOutput(&flagErr)
	var specPath, format, emitPath string
	var showTiming bool
	fs.StringVar(&specPath, "spec", "", "path to JSON prime-bound certificate spec, or '-' for stdin (required)")
	fs.StringVar(&format, "format", "json", "output format: json or markdown")
	fs.StringVar(&emitPath, "emit", "", "optional path to write standalone Lean 4 proof (no-clobber, only when verified)")
	fs.BoolVar(&showTiming, "timing", false, "record generation/verification elapsed milliseconds on stderr (kept separate from deterministic stdout)")
	if err := fs.Parse(args); err != nil {
		writeSanitized(stderr, flagErr.String())
		return exitUsage
	}
	if fs.NArg() != 0 {
		writeSanitized(stderr, fmt.Sprintf("prime-bound-cert: unexpected positional arguments: %s\n", strings.Join(fs.Args(), " ")))
		return exitUsage
	}
	if specPath == "" {
		fmt.Fprintln(stderr, "prime-bound-cert: -spec is required")
		return exitUsage
	}
	if format != "json" && format != "markdown" {
		writeSanitized(stderr, fmt.Sprintf("prime-bound-cert: unsupported -format %q (want json or markdown)\n", format))
		return exitUsage
	}

	raw, err := readSpec(specPath, stdin)
	if err != nil {
		writeSanitized(stderr, fmt.Sprintf("prime-bound-cert: read spec: %v\n", err))
		return exitUsage
	}
	sum := sha256.Sum256(raw)
	shaHex := hex.EncodeToString(sum[:])

	spec, err := ParseSpec(raw)
	if err != nil {
		writeSanitized(stderr, fmt.Sprintf("prime-bound-cert: invalid spec: %v\n", err))
		return exitUsage
	}
	if emitPath != "" && (spec.Mode == "interval_witnesses" || spec.Mode == "cheapest_witness") {
		fmt.Fprintf(stderr, "prime-bound-cert: -emit is not supported in %s mode\n", spec.Mode)
		return exitUsage
	}

	t0 := time.Now()
	res := Verify(spec, raw, shaHex)
	genMS := time.Since(t0).Milliseconds()
	if showTiming {
		fmt.Fprintf(stderr, "prime-bound-cert: mode=%s generation_ms=%d\n", spec.Mode, genMS)
	}
	if res.OK && emitPath != "" {
		leanCode, err := EmitLean(spec, res)
		if err != nil {
			writeSanitized(stderr, fmt.Sprintf("prime-bound-cert: emit lean: %v\n", err))
			return exitUsage
		}
		if err := safefile.PublishAtomic(emitPath, []byte(leanCode), safefile.PublishOptions{Mode: 0o644}); err != nil {
			writeSanitized(stderr, fmt.Sprintf("prime-bound-cert: write %s: %v\n", emitPath, err))
			return exitUsage
		}
	}

	switch format {
	case "json":
		enc, err := json.MarshalIndent(sanitizeResult(res), "", "  ")
		if err != nil {
			writeSanitized(stderr, fmt.Sprintf("prime-bound-cert: marshal json: %v\n", err))
			return exitUsage
		}
		fmt.Fprintln(stdout, string(enc))
	case "markdown":
		fmt.Fprint(stdout, formatMarkdown(sanitizeResult(res)))
	}

	if !res.OK {
		return exitRejected
	}
	return exitOK
}

func readSpec(path string, stdin io.Reader) ([]byte, error) {
	if path == "-" {
		lr := io.LimitReader(stdin, maxSpecBytes+1)
		data, err := io.ReadAll(lr)
		if err != nil {
			return nil, err
		}
		if len(data) > maxSpecBytes {
			return nil, fmt.Errorf("stdin spec exceeds limit %d bytes", maxSpecBytes)
		}
		return data, nil
	}
	data, exists, err := safefile.ReadRegularBounded(path, maxSpecBytes, "spec")
	if err != nil {
		return nil, err
	}
	if !exists {
		return nil, os.ErrNotExist
	}
	return data, nil
}

func sanitizeString(s string) string {
	var b strings.Builder
	b.Grow(len(s))
	for _, r := range s {
		if r == '\n' || r == '\t' {
			b.WriteRune(r)
			continue
		}
		if unicode.Is(unicode.Cc, r) || unicode.Is(unicode.Cf, r) || unicode.Is(unicode.Cs, r) || unicode.Is(unicode.Zl, r) || unicode.Is(unicode.Zp, r) {
			continue
		}
		b.WriteRune(r)
	}
	return b.String()
}

func sanitizeResult(r Result) Result {
	r.Mode = sanitizeString(r.Mode)
	r.TheoremName = sanitizeString(r.TheoremName)
	r.Reason = sanitizeString(r.Reason)
	r.Detail = sanitizeString(r.Detail)
	return r
}

func writeSanitized(w io.Writer, s string) {
	fmt.Fprint(w, sanitizeString(s))
}

func formatMarkdown(r Result) string {
	var b strings.Builder
	status := "REJECTED"
	if r.OK {
		status = "VERIFIED"
	}
	fmt.Fprintf(&b, "## prime-bound-cert: %s (`%s`)\n\n", status, r.Mode)
	fmt.Fprintf(&b, "- Theorem: `%s`\n", r.TheoremName)
	fmt.Fprintf(&b, "- Input SHA-256: `%s` (%d bytes)\n", r.InputSHA256, r.CertBytes)
	if r.PrimeN != "" {
		fmt.Fprintf(&b, "- `n`: `%s` (factor product `F`: `%s`)\n", r.PrimeN, r.FactorProdF)
	}
	if r.SieveCount > 0 {
		fmt.Fprintf(&b, "- Sieve count: `%d` across `%d` blocks (max gap: `%d`)\n", r.SieveCount, len(r.Blocks), r.MaxGap)
	}
	if len(r.IntervalRows) > 0 {
		fmt.Fprintf(&b, "- Interval witness rows: `%d` (`%d` total witnesses)\n", len(r.IntervalRows), r.WitnessCount)
	} else if len(r.SelectedWitnesses) > 0 {
		fmt.Fprintf(&b, "- Selected cheapest witnesses: `%d` group(s)\n", len(r.SelectedWitnesses))
	} else if r.WitnessCount > 0 {
		fmt.Fprintf(&b, "- Prefix chain witnesses: `%d`\n", r.WitnessCount)
	}
	if r.EstimatedLeanBytes > 0 {
		fmt.Fprintf(&b, "- Estimated Lean size: `%d` bytes (`%d` bytes/target, max `%d` targets per 512 KiB, compact=`%t`)\n",
			r.EstimatedLeanBytes, r.BytesPerTarget, r.MaxTargetsPer512KiB, r.Compact)
	}
	if r.WeightedStatus != "" {
		fmt.Fprintf(&b, "- Weighted product bound: `%s` (upper bound `%s`, target `%s`, nontrivial factors: `%d`)\n",
			r.WeightedStatus, r.WeightedUpperBound, r.WeightedTarget, r.WeightedNontrivialCount)
	}
	if r.ForcedBatchStatus != "" {
		fmt.Fprintf(&b, "- Forced-exponent batch: `%s` (upper bound `%s`, target `%s`", r.ForcedBatchStatus, r.WeightedUpperBound, r.WeightedTarget)
		if r.ForcedCollisionPrime > 0 {
			fmt.Fprintf(&b, ", collision prime `%d`, incoming `%d`, cap `%d`", r.ForcedCollisionPrime, r.ForcedCollisionIncoming, r.ForcedCollisionCap)
		}
		b.WriteString(")\n")
	}
	if r.CompositeCover != nil {
		cc := r.CompositeCover
		fmt.Fprintf(&b, "- Composite cover: `k * 2^%d - 1` for `k in [%d, %d]` (`%d` total: `%d` GCD, `%d` base-`%d` Fermat, `%d` uncovered; `%d` blocks x `%d`)\n",
			cc.Exponent, cc.KMin, cc.KMax, cc.TotalMultipliers, cc.GCDCount, cc.FermatCount, cc.FermatBase, cc.UncoveredCount, cc.NumBlocks, cc.ChunkSize)
	}
	if r.SymbolicSeedChain != nil {
		sc := r.SymbolicSeedChain
		fmt.Fprintf(&b, "- Symbolic seed chain: `a %% (2*%d) = %d`, target `%s`, suppliers `%s` vs `%s` (`%d` certified primes, `%d` Pocklington certs)\n",
			sc.D, sc.D, sc.TargetPrime, sc.TerminalSuppliers[0], sc.TerminalSuppliers[1], sc.CertifiedPrimesCount, sc.PocklingtonCertsUsed)
	}
	if !r.OK {
		fmt.Fprintf(&b, "- Reason: `%s` — %s\n", r.Reason, r.Detail)
	}
	return b.String()
}
