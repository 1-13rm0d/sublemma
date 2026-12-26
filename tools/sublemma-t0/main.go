package main

import (
	"context"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"math"
	"net/url"
	"os"
	"path/filepath"
	"strings"
	"time"

	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
	"github.com/1-13rm0d/sublemma/tools/internal/toolindex"
)

func main() {
	if err := run(os.Args[1:], os.Stdin, os.Stdout); err != nil {
		if errors.Is(err, flag.ErrHelp) {
			return
		}
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}

func run(args []string, in io.Reader, out io.Writer) error {
	f := flag.NewFlagSet("sublemma-t0", flag.ContinueOnError)
	statement := f.String("statement", "", "Lean file or - for stdin")
	query := f.String("query", "", "routing text or tool request")
	path := f.String("index", "index.json", "tool index")
	domain := f.String("domain", "", "domain hint")
	minScore := f.Float64("min-score", 3, "minimum dispatch score")
	budget := f.Duration("budget", 30*time.Second, "overall time budget")
	base := f.String("lean-url", "", "HTTP(S) Lean service base URL")
	verify := f.Bool("verify-local", false, "run local Lean")
	bin := f.String("lean-bin", "", "local Lean executable")
	dest := f.String("out", "", "atomic verdict file (default stdout)")
	force := f.Bool("force", false, "allow replacement")
	if err := f.Parse(args); err != nil {
		return err
	}
	if f.NArg() != 0 || (*statement == "" && strings.TrimSpace(*query) == "") {
		return errors.New("expected --statement or --query and no positional arguments")
	}
	if *budget <= 0 || !(*minScore > 0) || math.IsInf(*minScore, 0) {
		return errors.New("invalid budget or min-score")
	}
	ctx, cancel := context.WithTimeout(context.Background(), *budget)
	defer cancel()
	p := pipeline{minScore: *minScore, runner: commands{}}
	if *bin != "" && !*verify {
		return errors.New("--lean-bin requires --verify-local")
	}
	if *base != "" {
		u, err := url.Parse(*base)
		if *verify || err != nil || u.Hostname() == "" || u.User != nil || strings.ContainsAny(*base, "?#") || (u.Scheme != "https" && u.Scheme != "http") {
			return errors.New("expected HTTP(S) --lean-url without credentials, query, fragment or --verify-local")
		}
		p.verifier = remote(strings.TrimRight(*base, "/"))
	} else if *verify {
		if strings.ContainsRune(*bin, filepath.Separator) {
			abs, err := filepath.Abs(*bin)
			if err != nil {
				return err
			}
			*bin = abs
		}
		p.verifier = local(*bin)
	}
	idx, err := toolindex.Load(*path)
	if err != nil {
		return err
	}
	p.index = idx
	opts := safefile.PublishOptions{Force: *force, IntersectMode: true, NoAliasPaths: []string{*path}}
	var src *string
	if *statement != "" {
		const max = 1 << 20
		var data []byte
		if *statement == "-" {
			if file, ok := in.(*os.File); ok {
				info, err := file.Stat()
				if err != nil {
					return err
				}
				opts.NoAliasInfos = []os.FileInfo{info}
			}
			data, err = readStdin(ctx, in, max)
		} else {
			// Walk the original components before cleaning, including symlink/.. .
			parent := ""
			if filepath.IsAbs(*statement) {
				parent = "/"
			}
			parts := strings.Split(*statement, "/")
			for _, part := range parts[:len(parts)-1] {
				if part == "" || part == "." {
					continue
				}
				parent = filepath.Join(parent, part)
				info, err := os.Lstat(parent)
				if err != nil {
					return err
				}
				if !info.IsDir() {
					return errors.New("statement parent must be a real directory")
				}
			}
			var exists bool
			data, exists, err = safefile.ReadRegularBounded(*statement, max, "statement")
			if err == nil && !exists {
				return os.ErrNotExist
			}
			opts.NoAliasPaths = append(opts.NoAliasPaths, *statement)
		}
		if err != nil {
			return err
		}
		s := string(data)
		src = &s
	}
	r := p.run(ctx, src, *query, *domain)
	b, err := json.Marshal(r)
	if err != nil {
		return err
	}
	b = append(b, '\n')
	if *dest != "" {
		return safefile.PublishAtomic(*dest, b, opts)
	}
	_, err = out.Write(b)
	return err
}

func readStdin(ctx context.Context, in io.Reader, max int64) ([]byte, error) {
	type read struct {
		data []byte
		err  error
	}
	done := make(chan read, 1)
	go func() {
		b, err := io.ReadAll(io.LimitReader(in, max+1))
		if int64(len(b)) > max {
			err = errors.New("statement exceeds size limit")
		}
		done <- read{b, err}
	}()
	select {
	case <-ctx.Done():
		return nil, ctx.Err()
	case r := <-done:
		return r.data, r.err
	}
}
