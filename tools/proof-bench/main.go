package main

import (
	"bytes"
	"crypto/sha256"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"os"
	"strings"

	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
	"github.com/1-13rm0d/sublemma/tools/internal/strictjson"
)

const limit = 256 << 20

var overlap = errors.New("benchmark overlap")

func main() { os.Exit(cli(os.Args[1:])) }

func cli(args []string) int {
	err := dispatch(args)
	if err == nil || errors.Is(err, flag.ErrHelp) {
		return 0
	}
	fmt.Fprintln(os.Stderr, err)
	if errors.Is(err, overlap) {
		return 1
	}
	return 2
}

func dispatch(args []string) error {
	if len(args) > 0 {
		f := flag.NewFlagSet(args[0], flag.ContinueOnError)
		switch f.Name() {
		case "stop":
			return stop(f, args[1:])
		case "telemetry":
			return telemetry(f, args[1:])
		case "seal", "check-leak":
			return audit(f, args[1:])
		case "score":
			return score(f, args[1:])
		case "run":
			return run(f, args[1:])
		}
	}
	return errors.New("usage: proof-bench seal|check-leak|score|run|stop|telemetry [flags]")
}

func parse(f *flag.FlagSet, args []string) error {
	if err := f.Parse(args); err != nil {
		return err
	}
	if f.NArg() != 0 {
		return errors.New("unexpected positional arguments")
	}
	return nil
}

func paths(f *flag.FlagSet, name string) *[]string {
	var files []string
	f.Func(name, "JSON or JSONL paths (repeat or comma separate)", func(s string) error {
		for _, p := range strings.Split(s, ",") {
			if strings.TrimSpace(p) == "" {
				return errors.New("empty path")
			}
			files = append(files, strings.TrimSpace(p))
		}
		return nil
	})
	return &files
}

func read(path string) ([]byte, error) {
	b, ok, err := safefile.ReadRegularBounded(path, limit, "input")
	if err != nil {
		return nil, err
	}
	if !ok || len(bytes.TrimSpace(b)) == 0 {
		return nil, fmt.Errorf("%q missing or empty", path)
	}
	return b, nil
}

func digest(s string) string { return fmt.Sprintf("%x", sha256.Sum256([]byte(s))) }

func decode(b []byte, v any) error {
	return strictjson.DecodeBytes(b, v, strictjson.Options{MaxBytes: limit, DisallowUnknownFields: true, RejectNulls: true})
}

func emit(v any) error { return json.NewEncoder(os.Stdout).Encode(v) }
