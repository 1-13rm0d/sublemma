package main

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"sync"
	"time"

	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
)

type metrics struct {
	Module string  `json:"module,omitempty"`
	Wall   int64   `json:"wall_ms"`
	Peak   int64   `json:"peak_rss_kb"`
	Raw    int     `json:"raw_transitions"`
	Count  int     `json:"dedup_transitions"`
	Rate   float64 `json:"transitions_per_sec"`
	Hash   string  `json:"output_sha256"`
}
type report struct {
	Modules []*metrics `json:"modules,omitempty"`
	Total   metrics    `json:"total"`
}

type config struct {
	lake, lean, mine, out, report, block string
	modules, files                       []string
	timeout                              time.Duration
	jobs                                 int
}

func split(dst *[]string) func(string) error {
	return func(s string) error {
		for _, v := range strings.Split(s, ",") {
			v = strings.TrimSpace(v)
			if v == "" {
				return errors.New("empty list element")
			}
			*dst = append(*dst, v)
		}
		return nil
	}
}

func hasEmptyComponent(name string) bool {
	return name == "" || strings.Trim(name, ".") != name || strings.Contains(name, "..")
}

func (c config) sources(blocks blocklist) (map[string]string, error) {
	paths := map[string]string{}
	root, err := filepath.Abs(filepath.Join(c.lake, ".lake/packages/mathlib"))
	if err != nil {
		return nil, err
	}
	for _, mod := range c.modules {
		if c.lake == "" || strings.ContainsAny(mod, "/\\") || hasEmptyComponent(mod) {
			return nil, fmt.Errorf("invalid module or missing -lake-dir: %q", mod)
		}
		paths[mod] = filepath.Join(root, strings.ReplaceAll(mod, ".", "/")+".lean")
	}
	for _, file := range c.files {
		path, err := filepath.Abs(file)
		if err != nil {
			return nil, err
		}
		name := filepath.Base(path)
		if rel, err := filepath.Rel(root, path); c.lake != "" && err == nil && filepath.IsLocal(rel) {
			name = strings.ReplaceAll(filepath.ToSlash(rel), "/", ".")
		}
		mod, ok := strings.CutSuffix(name, ".lean")
		if !ok || hasEmptyComponent(mod) {
			return nil, fmt.Errorf("invalid file %q", file)
		}
		if prev, ok := paths[mod]; ok && prev != path {
			return nil, fmt.Errorf("ambiguous module %q", mod)
		}
		paths[mod] = path
	}
	if len(paths) == 0 || c.out == "" || c.timeout <= 0 {
		return nil, errors.New("need sources, -out and positive timeout")
	}
	inputs := []string{c.mine, c.block}
	for mod, path := range paths {
		if err := blocks.check(mod); err != nil {
			return nil, err
		}
		inputs = append(inputs, path)
	}
	for _, output := range []string{c.out, c.report} {
		if output == "" {
			continue
		}
		for _, input := range inputs {
			if input != "" {
				if err := safefile.RejectAlias(input, output); err != nil {
					return nil, err
				}
			}
		}
	}
	if c.report != "" {
		a, err := filepath.Abs(c.report)
		if err != nil {
			return nil, err
		}
		b, err := filepath.Abs(c.out)
		if err != nil {
			return nil, err
		}
		if a == b {
			return nil, errors.New("outputs alias")
		}
		if _, err := os.Stat(c.out); err == nil {
			if err := safefile.RejectAlias(c.out, c.report); err != nil {
				return nil, err
			}
		} else if !os.IsNotExist(err) {
			return nil, err
		}
	}
	return paths, nil
}

func (c config) mineOne(parent context.Context, mod, path string, blocks blocklist) ([]row, *metrics, error) {
	ctx, cancel := context.WithTimeout(parent, c.timeout)
	defer cancel()
	args := []string{c.lean, "--run", c.mine, path, mod}
	if c.lake != "" {
		args = append([]string{"lake", "env"}, args...)
	}
	cmd := exec.CommandContext(ctx, args[0], args[1:]...)
	cmd.Dir = c.lake
	cmd.Stderr = os.Stderr
	cmd.WaitDelay = time.Second
	configure(cmd)
	start := time.Now()
	data, err := cmd.Output()
	elapsed := time.Since(start)
	if ctx.Err() != nil {
		return nil, nil, ctx.Err()
	}
	if err != nil {
		return nil, nil, err
	}
	rows, err := readRowsContext(parent, bytes.NewReader(data), mod, blocks)
	return rows, &metrics{Module: mod, Raw: len(rows), Wall: elapsed.Milliseconds(), Peak: peakRSS(cmd)}, err
}

func (m *metrics) finish(data []byte) {
	m.Hash = digest(data)
	m.Rate = float64(m.Count) * 1000 / float64(max(m.Wall, 1))
}

func (c config) extract(blocks blocklist) (report, error) {
	var rep report
	if c.jobs < 1 || c.jobs > 64 {
		return rep, errors.New("-jobs must be between 1 and 64")
	}
	var err error
	c.mine, err = filepath.Abs(c.mine)
	if err != nil {
		return rep, err
	}
	if strings.ContainsRune(c.lean, filepath.Separator) {
		c.lean, err = filepath.Abs(c.lean)
		if err != nil {
			return rep, err
		}
	}
	paths, err := c.sources(blocks)
	if err != nil {
		return rep, err
	}
	var names []string
	for mod := range paths {
		names = append(names, mod)
	}
	slices.Sort(names)
	start := time.Now()
	results, err := c.mineModules(names, paths, blocks)
	if err != nil {
		return rep, err
	}
	var all []row
	for _, result := range results {
		m := result.metrics
		rep.Modules = append(rep.Modules, m)
		rep.Total.Peak = max(rep.Total.Peak, m.Peak)
		all = append(all, result.rows...)
	}
	rep.Total.Raw = len(all)
	all = dedup(all)
	var buf bytes.Buffer
	enc := json.NewEncoder(&buf)
	for _, m := range rep.Modules {
		offset := buf.Len()
		for len(all) > 0 && all[0].Module == m.Module {
			lineStart := buf.Len()
			if err := enc.Encode(all[0]); err != nil {
				return rep, err
			}
			if buf.Len()-lineStart-1 > maxLine {
				return rep, errors.New("encoded row exceeds validation limit")
			}
			all = all[1:]
			m.Count++
		}
		m.finish(buf.Bytes()[offset:])
		rep.Total.Count += m.Count
	}
	rep.Total.Wall = time.Since(start).Milliseconds()
	rep.Total.finish(buf.Bytes())
	if err := safefile.WriteAtomic(c.out, buf.Bytes(), 0600); err != nil {
		return rep, err
	}
	if c.report != "" {
		err = safefile.WriteJSONAtomic(c.report, rep)
	}
	return rep, err
}

type moduleResult struct {
	rows    []row
	metrics *metrics
	err     error
}

func (c config) mineModules(names []string, paths map[string]string, blocks blocklist) ([]moduleResult, error) {
	ctx, cancel := context.WithCancelCause(context.Background())
	defer cancel(nil)
	results := make([]moduleResult, len(names))
	queue := make(chan int)
	var wg sync.WaitGroup
	for range min(c.jobs, len(names)) {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for i := range queue {
				if ctx.Err() != nil {
					return
				}
				mod := names[i]
				r := &results[i]
				r.rows, r.metrics, r.err = c.mineOne(ctx, mod, paths[mod], blocks)
				if r.err != nil {
					cancel(fmt.Errorf("%s: %w", mod, r.err))
					return
				}
			}
		}()
	}
dispatch:
	for i := range names {
		select {
		case queue <- i:
		case <-ctx.Done():
			break dispatch
		}
	}
	close(queue)
	wg.Wait()
	return results, context.Cause(ctx)
}

func run(args []string) error {
	if len(args) == 0 || (args[0] != "validate" && args[0] != "extract") {
		return errors.New("usage: tactic-mine extract|validate [flags]")
	}
	f := flag.NewFlagSet(args[0], flag.ContinueOnError)
	var c config
	var in string
	asJSON := f.Bool("json", false, "print JSON summary")
	f.StringVar(&c.block, "blocklist", "", "proof-bench blocklist")
	if args[0] == "validate" {
		f.StringVar(&in, "in", "", "input JSONL")
	} else {
		mine := "tactic-mine/Mine.lean"
		if _, err := os.Stat("Mine.lean"); err == nil {
			mine = "Mine.lean"
		}
		f.StringVar(&c.mine, "mine-lean", mine, "extractor script")
		f.StringVar(&c.lean, "lean-bin", "lean", "Lean executable")
		f.StringVar(&c.lake, "lake-dir", "", "Lake project")
		f.StringVar(&c.out, "out", "", "output JSONL")
		f.StringVar(&c.report, "report", "", "metrics JSON")
		f.IntVar(&c.jobs, "jobs", 1, "maximum concurrent modules (1..64)")
		f.DurationVar(&c.timeout, "timeout", 180*time.Second, "per-module timeout")
		f.Func("files", "Lean paths, repeatable or comma-separated", split(&c.files))
		f.Func("modules", "Mathlib modules, repeatable or comma-separated", split(&c.modules))
	}
	if err := f.Parse(args[1:]); err != nil {
		return err
	}
	if f.NArg() != 0 {
		return errors.New("unexpected arguments")
	}
	blocks, err := loadBlocks(c.block)
	if err != nil {
		return err
	}
	var rep report
	if args[0] == "validate" {
		file, err := os.Open(in)
		if err != nil {
			return err
		}
		defer file.Close()
		rows, err := readRows(file, "", blocks)
		if err != nil {
			return err
		}
		if *asJSON {
			return json.NewEncoder(os.Stdout).Encode(map[string]int{"validated": len(rows)})
		}
		rep.Total.Count = len(rows)
	} else {
		rep, err = c.extract(blocks)
		if err != nil {
			return err
		}
		if *asJSON {
			return json.NewEncoder(os.Stdout).Encode(rep)
		}
	}
	fmt.Printf("%d transitions\n", rep.Total.Count)
	return nil
}

func main() {
	if err := run(os.Args[1:]); err != nil && !errors.Is(err, flag.ErrHelp) {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
