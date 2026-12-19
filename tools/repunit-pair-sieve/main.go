package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"os"
	"runtime"
)

func main() {
	modFlag := flag.Int("mod", 5, "modulus ell for candidate primes r ≡ 1 (mod 2*ell)")
	maxR := flag.Int("max-r", 1500, "upper bound (inclusive) on candidate prime bases r")
	maxB := flag.Int("max-b", 34, "primary max even multiplier b for auxiliary primes z = b*r + 1")
	fallbackB := flag.Int("fallback-b", 0, "optional larger even multiplier b tried only for survivors of max-b")
	maxZ := flag.Int("max-z", 0, "optional cap on auxiliary primes z (0 = no cap beyond sieve limit)")
	workers := flag.Int("workers", runtime.NumCPU(), "number of worker goroutines")
	format := flag.String("format", "text", "output format: text or json")
	flag.Parse()

	cfg := Config{
		Mod:       *modFlag,
		MaxR:      *maxR,
		MaxB:      *maxB,
		FallbackB: *fallbackB,
		MaxZ:      *maxZ,
		Workers:   *workers,
	}
	rep, err := Run(cfg)
	if err != nil {
		fmt.Fprintf(os.Stderr, "repunit-pair-sieve: %v\n", err)
		os.Exit(1)
	}

	switch *format {
	case "json":
		enc := json.NewEncoder(os.Stdout)
		enc.SetIndent("", "  ")
		if err := enc.Encode(rep); err != nil {
			fmt.Fprintf(os.Stderr, "repunit-pair-sieve: %v\n", err)
			os.Exit(1)
		}
	case "text":
		fmt.Printf("mod=%d maxR=%d maxB=%d fallbackB=%d maxZ=%d sieveLimit=%d primes=%d pairs=%d survivors=%d duration=%dms\n",
			rep.Mod, rep.MaxR, rep.MaxB, rep.FallbackB, rep.MaxZ, rep.SieveLimit, rep.Primes, rep.Pairs, rep.Survivors, rep.DurationMS)
		if len(rep.SamplePairs) > 0 {
			fmt.Printf("sample_pairs=%v\n", rep.SamplePairs)
		}
	default:
		fmt.Fprintf(os.Stderr, "repunit-pair-sieve: unknown format %q (expected text or json)\n", *format)
		os.Exit(1)
	}
}
