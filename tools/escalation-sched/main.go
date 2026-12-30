// Command escalation-sched computes exact inspection, routing and restart policies.
package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"math/big"
	"os"
	"regexp"
	"strings"

	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
	"github.com/1-13rm0d/sublemma/tools/internal/strictjson"
)

// Immutable arithmetic. A nil pointer distinguishes omission from zero.
type rat struct{ *big.Rat }

func num(n int64) rat                      { return rat{big.NewRat(n, 1)} }
func (x rat) add(y rat) rat                { return rat{new(big.Rat).Add(x.Rat, y.Rat)} }
func (x rat) sub(y rat) rat                { return rat{new(big.Rat).Sub(x.Rat, y.Rat)} }
func (x rat) mul(y rat) rat                { return rat{new(big.Rat).Mul(x.Rat, y.Rat)} }
func (x rat) div(y rat) rat                { return rat{new(big.Rat).Quo(x.Rat, y.Rat)} }
func (x rat) cmp(y rat) int                { return x.Cmp(y.Rat) }
func (x rat) positive() bool               { return x.Rat != nil && x.Sign() > 0 }
func (x rat) MarshalJSON() ([]byte, error) { return json.Marshal(x.RatString()) }

var decimal = regexp.MustCompile(`^[+-]?[0-9]+(/[0-9]+|([.][0-9]+)?([eE][+-]?[0-9]{1,4})?)$`)

func parse(s string) (rat, error) {
	if len(s) <= 1024 && decimal.MatchString(s) {
		// SetString interprets leading zeros in fractions as octal.
		if a, b, ok := strings.Cut(s, "/"); ok {
			n, _ := new(big.Int).SetString(a, 10)
			d, _ := new(big.Int).SetString(b, 10)
			if d.Sign() > 0 {
				return rat{new(big.Rat).SetFrac(n, d)}, nil
			}
		} else if r, ok := new(big.Rat).SetString(s); ok {
			return rat{r}, nil
		}
	}
	return rat{}, errors.New("invalid rational")
}
func (x *rat) UnmarshalJSON(b []byte) error {
	s := string(b)
	if b[0] == '"' {
		if err := json.Unmarshal(b, &s); err != nil {
			return err
		}
	}
	r, err := parse(s)
	*x = r
	return err
}

var fieldName = regexp.MustCompile(`^[a-z_]+$`)

func decode(data []byte, dst any) error {
	err := strictjson.DecodeBytes(data, dst, strictjson.Options{DisallowUnknownFields: true, RejectNulls: true})
	if err != nil {
		return err
	}
	// encoding/json also accepts case-folded field names. All schema keys
	// are lowercase ASCII, including after JSON escape decoding.
	d := json.NewDecoder(bytes.NewReader(data))
	d.UseNumber()
	for {
		t, e := d.Token()
		if e == io.EOF {
			return nil
		}
		if e != nil {
			return e
		}
		if s, ok := t.(string); ok && !fieldName.MatchString(s) {
			rest := bytes.TrimLeft(data[d.InputOffset():], " \t\r\n")
			if len(rest) > 0 && rest[0] == ':' {
				return errors.New("invalid field name")
			}
		}
	}
}

func run(args []string, in io.Reader) (any, error) {
	if len(args) == 0 {
		return nil, errors.New("expected weitzman, luby, simulate, ucb or d2")
	}
	mode := args[0]
	if mode != "weitzman" && mode != "luby" && mode != "simulate" && mode != "ucb" && mode != "d2" {
		return nil, errors.New("unknown command")
	}
	f := flag.NewFlagSet(mode, flag.ContinueOnError)
	f.SetOutput(io.Discard)
	fields := map[string]any{}
	register := func(k string) {
		f.Func(k, k, func(s string) error {
			if _, seen := fields[k]; seen || s == "" {
				return errors.New("empty or repeated flag")
			}
			if k == "step" || k == "steps" {
				fields[k] = json.Number(s)
			} else {
				fields[k] = s
			}
			return nil
		})
	}
	register("in")
	if mode == "luby" {
		for _, k := range []string{"step", "steps", "unit", "budget"} {
			register(k)
		}
	}
	if err := f.Parse(args[1:]); err != nil {
		return nil, err
	}
	if f.NArg() != 0 {
		return nil, errors.New("unexpected arguments")
	}
	var data []byte
	var err error
	path, fromFile := fields["in"].(string)
	if fromFile && len(fields) > 1 {
		return nil, errors.New("cannot mix flags and JSON")
	}
	if len(fields) == 0 {
		path = "-"
	}
	if path != "" {
		data, _, _, err = safefile.ReadSpec(path, in, strictjson.DefaultMaxBytes)
	} else {
		data, err = json.Marshal(fields)
	}
	if err != nil {
		return nil, err
	}
	if mode == "d2" {
		var s d2Spec
		if err := decode(data, &s); err != nil {
			return nil, err
		}
		return s.evaluate()
	}
	if mode == "ucb" {
		var s ucbSpec
		if err := decode(data, &s); err != nil {
			return nil, err
		}
		return replayUCB(s, 4096)
	}
	if mode == "simulate" {
		var keys map[string]json.RawMessage
		if err := decode(data, &keys); err != nil {
			return nil, err
		}
		if keys["runtime_dist"] != nil {
			var s struct {
				Dist   []runtime `json:"runtime_dist"`
				Cutoff *int64    `json:"cutoff"`
			}
			if err := decode(data, &s); err != nil {
				return nil, err
			}
			return analyze(s.Dist, s.Cutoff)
		}
	}
	if mode == "luby" {
		var s schedule
		if err := decode(data, &s); err != nil {
			return nil, err
		}
		return generate(s)
	}
	var p problem
	if err := decode(data, &p); err != nil {
		return nil, err
	}
	return solve(p, mode == "simulate")
}

func main() {
	result, err := run(os.Args[1:], os.Stdin)
	if err == nil {
		err = json.NewEncoder(os.Stdout).Encode(result)
	}
	if err != nil {
		fmt.Fprintln(os.Stderr, "escalation-sched:", err)
		os.Exit(1)
	}
}
