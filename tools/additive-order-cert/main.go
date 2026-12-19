package main

import (
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"math"
	"os"
	"strconv"
)

func writeJSON(w io.Writer, v any) error {
	enc := json.NewEncoder(w)
	enc.SetIndent("", "  ")
	return enc.Encode(v)
}

// strictDecimalFlag enforces base-10 integer parsing and rejects duplicates.
type strictDecimalFlag struct {
	name string
	set  bool
	val  int
}

func (f *strictDecimalFlag) String() string {
	return strconv.Itoa(f.val)
}

func (f *strictDecimalFlag) Set(s string) error {
	if f.set {
		return fmt.Errorf("duplicate flag -%s", f.name)
	}
	v, err := strconv.ParseInt(s, 10, 64)
	if err != nil {
		return fmt.Errorf("invalid base-10 integer %q: %w", s, err)
	}
	if strconv.FormatInt(v, 10) != s {
		return fmt.Errorf("non-canonical base-10 integer %q", s)
	}
	if v > math.MaxInt || v < math.MinInt {
		return fmt.Errorf("integer %q out of range", s)
	}
	f.val = int(v)
	f.set = true
	return nil
}

// strictStringFlag rejects duplicate occurrences of a string flag.
type strictStringFlag struct {
	name string
	set  bool
	val  string
}

func (f *strictStringFlag) String() string { return f.val }

func (f *strictStringFlag) Set(s string) error {
	if f.set {
		return fmt.Errorf("duplicate flag -%s", f.name)
	}
	f.val = s
	f.set = true
	return nil
}

// strictBoolFlag rejects duplicate occurrences of a bool flag.
type strictBoolFlag struct {
	name string
	set  bool
	val  bool
}

func (f *strictBoolFlag) IsBoolFlag() bool { return true }
func (f *strictBoolFlag) String() string   { return strconv.FormatBool(f.val) }

func (f *strictBoolFlag) Set(s string) error {
	if f.set {
		return fmt.Errorf("duplicate flag -%s", f.name)
	}
	v, err := strconv.ParseBool(s)
	if err != nil {
		return fmt.Errorf("invalid bool %q: %w", s, err)
	}
	f.val = v
	f.set = true
	return nil
}

func parseStrict(fs *flag.FlagSet, args []string) error {
	if err := fs.Parse(args); err != nil {
		return err
	}
	if fs.NArg() != 0 {
		err := fmt.Errorf("unexpected positional argument(s): %v", fs.Args())
		fmt.Fprintf(fs.Output(), "error: %v\n", err)
		return err
	}
	return nil
}

// strictInt64Flag enforces canonical base-10 int64 parsing and rejects duplicates.
type strictInt64Flag struct {
	name string
	set  bool
	val  int64
}

func (f *strictInt64Flag) String() string {
	return strconv.FormatInt(f.val, 10)
}

func (f *strictInt64Flag) Set(s string) error {
	if f.set {
		return fmt.Errorf("duplicate flag -%s", f.name)
	}
	v, err := parseStrictInt64(s)
	if err != nil {
		return err
	}
	f.val = v
	f.set = true
	return nil
}

func runCLI(args []string, stdout, stderr io.Writer) int {
	if len(args) < 1 {
		fmt.Fprintf(stderr, "usage: additive-order-cert <weights|amp|md|pair-shift|cyclic|binary|enum> [flags]\n")
		return 2
	}
	cmd := args[0]
	rest := args[1:]

	switch cmd {
	case "weights":
		fs := flag.NewFlagSet("weights", flag.ContinueOnError)
		fs.SetOutput(stderr)
		wFlag := strictStringFlag{name: "w"}
		fs.Var(&wFlag, "w", "comma-separated positive int64 weights")
		if err := parseStrict(fs, rest); err != nil {
			return 2
		}
		w, err := ParseInt64CSV(wFlag.val)
		if err != nil {
			fmt.Fprintf(stderr, "invalid -w: %v\n", err)
			return 1
		}
		res, err := EvalWeights(w)
		if err != nil {
			fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		if err := writeJSON(stdout, res); err != nil {
			fmt.Fprintf(stderr, "error encoding json: %v\n", err)
			return 1
		}
		return 0

	case "amp":
		fs := flag.NewFlagSet("amp", flag.ContinueOnError)
		fs.SetOutput(stderr)
		aFlag := strictStringFlag{name: "a"}
		eFlag := strictStringFlag{name: "eps"}
		fs.Var(&aFlag, "a", "comma-separated positive int64 level weights")
		fs.Var(&eFlag, "eps", "comma-separated int64 perturbation weights")
		if err := parseStrict(fs, rest); err != nil {
			return 2
		}
		a, err := ParseInt64CSV(aFlag.val)
		if err != nil {
			fmt.Fprintf(stderr, "invalid -a: %v\n", err)
			return 1
		}
		eps, err := ParseInt64CSV(eFlag.val)
		if err != nil {
			fmt.Fprintf(stderr, "invalid -eps: %v\n", err)
			return 1
		}
		res, err := EvalAmplification(a, eps)
		if err != nil {
			fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		if err := writeJSON(stdout, res); err != nil {
			fmt.Fprintf(stderr, "error encoding json: %v\n", err)
			return 1
		}
		return 0

	case "md":
		fs := flag.NewFlagSet("md", flag.ContinueOnError)
		fs.SetOutput(stderr)
		aFlag := strictStringFlag{name: "a"}
		eFlag := strictStringFlag{name: "eps"}
		dFlag := strictInt64Flag{name: "d"}
		fs.Var(&aFlag, "a", "comma-separated positive int64 level weights")
		fs.Var(&eFlag, "eps", "comma-separated int64 perturbation weights")
		fs.Var(&dFlag, "d", "positive int64 shift d")
		if err := parseStrict(fs, rest); err != nil {
			return 2
		}
		if !dFlag.set {
			fmt.Fprintf(stderr, "error: missing required flag -d\n")
			return 2
		}
		a, err := ParseInt64CSV(aFlag.val)
		if err != nil {
			fmt.Fprintf(stderr, "invalid -a: %v\n", err)
			return 1
		}
		eps, err := ParseInt64CSV(eFlag.val)
		if err != nil {
			fmt.Fprintf(stderr, "invalid -eps: %v\n", err)
			return 1
		}
		res, err := EvalMD(a, eps, dFlag.val)
		if err != nil {
			fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		if err := writeJSON(stdout, res); err != nil {
			fmt.Fprintf(stderr, "error encoding json: %v\n", err)
			return 1
		}
		return 0

	case "pair-shift":
		fs := flag.NewFlagSet("pair-shift", flag.ContinueOnError)
		fs.SetOutput(stderr)
		aFlag := strictStringFlag{name: "a"}
		eFlag := strictStringFlag{name: "eps"}
		cFlag := strictInt64Flag{name: "c"}
		fs.Var(&aFlag, "a", "comma-separated positive int64 level weights")
		fs.Var(&eFlag, "eps", "comma-separated int64 perturbation weights")
		fs.Var(&cFlag, "c", "positive int64 shift c (evaluates M_{-c} + M_{c+1})")
		if err := parseStrict(fs, rest); err != nil {
			return 2
		}
		if !cFlag.set {
			fmt.Fprintf(stderr, "error: missing required flag -c\n")
			return 2
		}
		a, err := ParseInt64CSV(aFlag.val)
		if err != nil {
			fmt.Fprintf(stderr, "invalid -a: %v\n", err)
			return 1
		}
		eps, err := ParseInt64CSV(eFlag.val)
		if err != nil {
			fmt.Fprintf(stderr, "invalid -eps: %v\n", err)
			return 1
		}
		res, err := EvalPairShift(a, eps, cFlag.val)
		if err != nil {
			fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		if err := writeJSON(stdout, res); err != nil {
			fmt.Fprintf(stderr, "error encoding json: %v\n", err)
			return 1
		}
		return 0

	case "cyclic":
		fs := flag.NewFlagSet("cyclic", flag.ContinueOnError)
		fs.SetOutput(stderr)
		aFlag := strictStringFlag{name: "a"}
		eFlag := strictStringFlag{name: "eps"}
		mFlag := strictInt64Flag{name: "m"}
		rFlag := strictInt64Flag{name: "r"}
		fs.Var(&aFlag, "a", "comma-separated positive int64 level weights")
		fs.Var(&eFlag, "eps", "comma-separated int64 perturbation weights")
		fs.Var(&mFlag, "m", "positive int64 modulus m")
		fs.Var(&rFlag, "r", "cyclic shift r in [0, m)")
		if err := parseStrict(fs, rest); err != nil {
			return 2
		}
		if !mFlag.set {
			fmt.Fprintf(stderr, "error: missing required flag -m\n")
			return 2
		}
		if !rFlag.set {
			fmt.Fprintf(stderr, "error: missing required flag -r\n")
			return 2
		}
		a, err := ParseInt64CSV(aFlag.val)
		if err != nil {
			fmt.Fprintf(stderr, "invalid -a: %v\n", err)
			return 1
		}
		eps, err := ParseInt64CSV(eFlag.val)
		if err != nil {
			fmt.Fprintf(stderr, "invalid -eps: %v\n", err)
			return 1
		}
		res, err := EvalCyclicCount(a, eps, mFlag.val, rFlag.val)
		if err != nil {
			fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		if err := writeJSON(stdout, res); err != nil {
			fmt.Fprintf(stderr, "error encoding json: %v\n", err)
			return 1
		}
		return 0

	case "binary":
		fs := flag.NewFlagSet("binary", flag.ContinueOnError)
		fs.SetOutput(stderr)
		nFlag := strictDecimalFlag{name: "n"}
		fs.Var(&nFlag, "n", "binary amplifier parameter n in [1, 18]")
		if err := parseStrict(fs, rest); err != nil {
			return 2
		}
		if !nFlag.set {
			fmt.Fprintf(stderr, "error: %v\n", errors.New("missing required flag -n"))
			return 2
		}
		a, eps, q, err := BuildBinaryAmplifier(nFlag.val)
		if err != nil {
			fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		res, err := EvalAmplification(a, eps)
		if err != nil {
			fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		expected := 2 * Fib(nFlag.val+1).Int64()
		if nFlag.val%2 == 1 {
			expected++
		}
		if int64(res.L) != expected {
			fmt.Fprintf(stderr, "binary formula mismatch: got L=%d, expected %d\n", res.L, expected)
			return 1
		}
		if err := writeJSON(stdout, map[string]any{
			"n":          nFlag.val,
			"q":          q,
			"expected_L": expected,
			"amp":        res,
		}); err != nil {
			fmt.Fprintf(stderr, "error encoding json: %v\n", err)
			return 1
		}
		return 0

	case "enum":
		fs := flag.NewFlagSet("enum", flag.ContinueOnError)
		fs.SetOutput(stderr)
		kFlag := strictDecimalFlag{name: "k"}
		tFlag := strictDecimalFlag{name: "target"}
		noISFlag := strictBoolFlag{name: "no-is"}
		fs.Var(&kFlag, "k", "dimension k in [2, 7]")
		fs.Var(&tFlag, "target", "minimum F threshold (>= 0)")
		fs.Var(&noISFlag, "no-is", "disable even-k independent-set pruning")
		if err := parseStrict(fs, rest); err != nil {
			return 2
		}
		if !kFlag.set {
			fmt.Fprintf(stderr, "error: missing required flag -k\n")
			return 2
		}
		res, err := EnumerateAdditive(kFlag.val, tFlag.val, !noISFlag.val)
		if err != nil {
			fmt.Fprintf(stderr, "error: %v\n", err)
			return 1
		}
		if err := writeJSON(stdout, res); err != nil {
			fmt.Fprintf(stderr, "error encoding json: %v\n", err)
			return 1
		}
		return 0

	default:
		fmt.Fprintf(stderr, "unknown subcommand %q (expected weights, amp, md, pair-shift, cyclic, binary, or enum)\n", cmd)
		return 2
	}
}

func main() {
	os.Exit(runCLI(os.Args[1:], os.Stdout, os.Stderr))
}
