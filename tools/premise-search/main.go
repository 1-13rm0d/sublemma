package main

import (
	"bufio"
	"bytes"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"math"
	"os"
	"reflect"
	"strings"
	"time"
	"unicode/utf8"

	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
)

type stringListFlag []string

func (s *stringListFlag) String() string { return strings.Join(*s, ",") }
func (s *stringListFlag) Set(val string) error {
	v := strings.TrimSpace(val)
	if v == "" {
		return errors.New("flag value must not be empty")
	}
	*s = append(*s, v)
	return nil
}

type batchQueryInput struct {
	ID                string   `json:"id,omitempty"`
	Query             string   `json:"query"`
	Toolchain         string   `json:"toolchain,omitempty"`
	TokenBudget       *int     `json:"token_budget,omitempty"`
	TopK              int      `json:"top_k,omitempty"`
	ExcludeProblemIDs []string `json:"exclude_problem_ids,omitempty"`
	ExcludeSHA256s    []string `json:"exclude_sha256s,omitempty"`
}

type queryResponse struct {
	ID        string      `json:"id,omitempty"`
	Toolchain string      `json:"toolchain"`
	Query     string      `json:"query"`
	ElapsedMS float64     `json:"elapsed_ms"`
	ResultCnt int         `json:"result_count"`
	Results   []SearchHit `json:"results"`
}

func main() {
	if err := run(os.Args[1:], os.Stdin, os.Stdout, os.Stderr); err != nil {
		fmt.Fprintf(os.Stderr, "premise-search: %v\n", err)
		os.Exit(1)
	}
}

func parseCSVSet(raw string) map[string]bool {
	out := make(map[string]bool)
	for _, part := range strings.Split(raw, ",") {
		p := strings.TrimSpace(part)
		if p != "" {
			out[p] = true
		}
	}
	return out
}

func run(args []string, stdin io.Reader, stdout, stderr io.Writer) error {
	fs := flag.NewFlagSet("premise-search", flag.ContinueOnError)
	fs.SetOutput(stderr)

	var catalogs stringListFlag
	fs.Var(&catalogs, "catalog", "repeatable path to schema_version:1 JSONL catalog")
	templatesDir := fs.String("templates-dir", "", "optional templates/*.md directory (excludes README.md)")
	buildIndexPath := fs.String("build-index", "", "write prebuilt binary index to path and exit (or query if --query/--queries set)")
	serveAddr := fs.String("serve", "", "serve HTTP on loopback host:port or unix:path (requires --index)")
	indexPath := fs.String("index", "", "load prebuilt binary index instead of parsing JSONL catalogs")
	toolchain := fs.String("toolchain", defaultToolchain, "target Lean toolchain (canonical leanprover/lean4:<tag> or vX.Y.Z)")
	queryStr := fs.String("query", "", "single Lean statement/keyword query")
	queriesPath := fs.String("queries", "", "batch JSONL queries file path (or - for stdin)")
	scanMode := fs.String("scan-mode", "bmw", "search traversal: bmw or linear")
	topK := fs.Int("top-k", 10, "maximum number of ranked results per query")
	tokenBudget := fs.Int("token-budget", 0, "pack the top-k hits within this estimated token budget (0 disables packing)")
	excludeNames := fs.String("exclude-name", "main,solution", "comma-separated declaration names to exclude")
	excludeProblemIDs := fs.String("exclude-problem-id", "", "comma-separated problem_id values to exclude from results")
	excludeSHA256s := fs.String("exclude-sha256", "", "comma-separated source_sha256 values to exclude from results")
	sublemmaBoost := fs.Float64("sublemma-boost", defaultSublemmaBoost, "ranking boost multiplier for sublemma_lemma rungs")
	allowCrossSublemma := fs.Bool("allow-cross-toolchain-sublemma", true, "surface verified sublemma_lemma rungs across toolchains with explicit cross_toolchain tag")
	format := fs.String("format", "json", "output format: json, jsonl, or markdown")
	outPath := fs.String("out", "", "optional output file path (written atomically)")

	if err := fs.Parse(args); err != nil {
		return err
	}
	if fs.NArg() != 0 {
		return errors.New("premise-search accepts no positional arguments")
	}
	if *scanMode != "linear" && *scanMode != "bmw" {
		return fmt.Errorf("invalid --scan-mode %q (expected bmw or linear)", *scanMode)
	}
	if *tokenBudget < 0 {
		return errors.New("--token-budget must be non-negative")
	}
	if *topK <= 0 {
		return errors.New("--top-k must be positive")
	}
	if math.IsNaN(*sublemmaBoost) || math.IsInf(*sublemmaBoost, 0) || *sublemmaBoost <= 0 {
		return errors.New("--sublemma-boost must be a finite positive number")
	}
	canonicalTC, err := normalizeToolchain(*toolchain)
	if err != nil {
		return err
	}
	switch *format {
	case "json", "jsonl", "markdown":
	default:
		return fmt.Errorf("unsupported --format %q (expected json, jsonl, or markdown)", *format)
	}
	set := make(map[string]bool)
	fs.Visit(func(f *flag.Flag) { set[f.Name] = true })
	serving := set["serve"]
	if serving {
		if *indexPath == "" {
			return errors.New("--serve requires --index")
		}
		for _, name := range []string{"catalog", "templates-dir", "build-index", "query", "queries", "out"} {
			if set[name] {
				return fmt.Errorf("--serve cannot be combined with --%s", name)
			}
		}
		if err := validateServeAddr(*serveAddr); err != nil {
			return err
		}
	}
	if *indexPath != "" && (len(catalogs) > 0 || *templatesDir != "") {
		return errors.New("--index cannot be combined with --catalog or --templates-dir")
	}
	if *indexPath == "" && len(catalogs) == 0 && *templatesDir == "" {
		return errors.New("specify at least one --catalog, --templates-dir, or --index")
	}
	if *queryStr != "" && *queriesPath != "" {
		return errors.New("specify at most one of --query or --queries")
	}
	if !serving && *buildIndexPath == "" && *queryStr == "" && *queriesPath == "" {
		return errors.New("specify --query, --queries, or --build-index")
	}

	var idx *Index
	var inputPaths []string
	if *indexPath != "" {
		inputPaths = append(inputPaths, *indexPath)
		idx, err = LoadIndex(*indexPath)
		if err != nil {
			return err
		}
	} else {
		var entries []CatalogEntry
		for _, cp := range catalogs {
			inputPaths = append(inputPaths, cp)
			if err := loadCatalogFile(cp, func(e CatalogEntry) error {
				entries = append(entries, e)
				return nil
			}); err != nil {
				return err
			}
		}
		var templates []templateEntry
		if *templatesDir != "" {
			templates, err = loadTemplatesDir(*templatesDir)
			if err != nil {
				return err
			}
		}
		idx = BuildIndex(entries, templates, BuildOptions{
			ExcludeNames: parseCSVSet(*excludeNames),
		})
	}

	if *queriesPath != "" && *queriesPath != "-" {
		inputPaths = append(inputPaths, *queriesPath)
	}
	if *buildIndexPath != "" {
		if err := SaveIndex(*buildIndexPath, idx, inputPaths); err != nil {
			return err
		}
		inputPaths = append(inputPaths, *buildIndexPath)
		if *queryStr == "" && *queriesPath == "" {
			summary := map[string]any{
				"index_path": *buildIndexPath,
				"doc_count":  len(idx.Docs),
				"term_count": len(idx.TermLists),
			}
			b, _ := json.MarshalIndent(summary, "", "  ")
			b = append(b, '\n')
			if *outPath != "" {
				for _, inPath := range inputPaths {
					if err := safefile.RejectAlias(inPath, *outPath); err != nil {
						return fmt.Errorf("--out invalid: %w", err)
					}
				}
				return safefile.WriteAtomic(*outPath, b, 0o644)
			}
			_, err := stdout.Write(b)
			return err
		}
	}

	baseExclProblems := parseCSVSet(*excludeProblemIDs)
	baseExclSHAs := parseCSVSet(*excludeSHA256s)

	defaults := SearchQuery{
		ScanMode:                    *scanMode,
		Query:                       *queryStr,
		Toolchain:                   canonicalTC,
		TopK:                        *topK,
		TokenBudget:                 *tokenBudget,
		SublemmaBoost:               *sublemmaBoost,
		AllowCrossToolchainSublemma: *allowCrossSublemma,
		ExcludeProblemIDs:           baseExclProblems,
		ExcludeSHA256s:              baseExclSHAs,
	}
	if serving {
		return serveIndex(*serveAddr, idx, defaults, stderr)
	}
	var outBuf bytes.Buffer
	if *queryStr != "" {
		t0 := time.Now()
		hits, err := idx.Search(defaults)
		if err != nil {
			return err
		}
		resp := queryResponse{
			Toolchain: canonicalTC,
			Query:     *queryStr,
			ElapsedMS: float64(time.Since(t0).Microseconds()) / 1000.0,
			ResultCnt: len(hits),
			Results:   hits,
		}
		if err := writeSingleOutput(&outBuf, resp, *format); err != nil {
			return err
		}
	} else if *queriesPath != "" {
		var r io.Reader
		if *queriesPath == "-" {
			r = stdin
		} else {
			data, ok, rerr := safefile.ReadRegularBounded(*queriesPath, 64<<20, "queries")
			if rerr != nil {
				return rerr
			}
			if !ok {
				return fmt.Errorf("queries file %q does not exist", *queriesPath)
			}
			r = bytes.NewReader(data)
		}
		sc := bufio.NewScanner(r)
		sc.Buffer(make([]byte, 64*1024), maxCatalogLineBytes)
		lineNo := 0
		var responses []queryResponse
		for sc.Scan() {
			lineNo++
			line := bytes.TrimSpace(sc.Bytes())
			if len(line) == 0 {
				continue
			}
			bq, err := decodeBatchQuery(line)
			if err != nil {
				return fmt.Errorf("queries line %d: %w", lineNo, err)
			}
			tc := canonicalTC
			if strings.TrimSpace(bq.Toolchain) != "" {
				tc, err = normalizeToolchain(bq.Toolchain)
				if err != nil {
					return fmt.Errorf("queries line %d: %w", lineNo, err)
				}
			}
			k := *topK
			if bq.TopK != 0 {
				if bq.TopK < 0 {
					return fmt.Errorf("queries line %d: top_k must be positive", lineNo)
				}
				k = bq.TopK
			}
			budget := *tokenBudget
			if bq.TokenBudget != nil {
				budget = *bq.TokenBudget
			}
			exclP := mergeSets(baseExclProblems, bq.ExcludeProblemIDs)
			exclS := mergeSets(baseExclSHAs, bq.ExcludeSHA256s)
			t0 := time.Now()
			hits, err := idx.Search(SearchQuery{
				ScanMode:                    *scanMode,
				ID:                          bq.ID,
				Query:                       bq.Query,
				Toolchain:                   tc,
				TopK:                        k,
				TokenBudget:                 budget,
				SublemmaBoost:               *sublemmaBoost,
				AllowCrossToolchainSublemma: *allowCrossSublemma,
				ExcludeProblemIDs:           exclP,
				ExcludeSHA256s:              exclS,
			})
			if err != nil {
				return fmt.Errorf("queries line %d: %w", lineNo, err)
			}
			responses = append(responses, queryResponse{
				ID:        bq.ID,
				Toolchain: tc,
				Query:     bq.Query,
				ElapsedMS: float64(time.Since(t0).Microseconds()) / 1000.0,
				ResultCnt: len(hits),
				Results:   hits,
			})
		}
		if err := sc.Err(); err != nil {
			return fmt.Errorf("read queries: %w", err)
		}
		if *format == "jsonl" {
			for _, resp := range responses {
				b, err := json.Marshal(resp)
				if err != nil {
					return err
				}
				outBuf.Write(b)
				outBuf.WriteByte('\n')
			}
		} else if *format == "json" {
			b, err := json.MarshalIndent(responses, "", "  ")
			if err != nil {
				return err
			}
			outBuf.Write(b)
			outBuf.WriteByte('\n')
		} else {
			for _, resp := range responses {
				if err := writeSingleOutput(&outBuf, resp, "markdown"); err != nil {
					return err
				}
			}
		}
	}

	if *outPath != "" {
		for _, inPath := range inputPaths {
			if err := safefile.RejectAlias(inPath, *outPath); err != nil {
				return fmt.Errorf("--out invalid: %w", err)
			}
		}
		if err := safefile.WriteAtomic(*outPath, outBuf.Bytes(), 0o644); err != nil {
			return fmt.Errorf("write --out %q: %w", *outPath, err)
		}
		return nil
	}
	_, err = stdout.Write(outBuf.Bytes())
	return err
}

func mergeSets(base map[string]bool, extra []string) map[string]bool {
	if len(extra) == 0 {
		return base
	}
	out := make(map[string]bool, len(base)+len(extra))
	for k := range base {
		out[k] = true
	}
	for _, s := range extra {
		s = strings.TrimSpace(s)
		if s != "" {
			out[s] = true
		}
	}
	return out
}

func decodeBatchQuery(line []byte) (batchQueryInput, error) {
	var bq batchQueryInput
	if err := decodeQueryObject(line, &bq); err != nil {
		return bq, err
	}
	if bq.TokenBudget != nil && *bq.TokenBudget < 0 {
		return bq, errors.New("token_budget must be non-negative")
	}
	return bq, nil
}

func decodeQueryObject(line []byte, dstStruct any) error {
	if !utf8.Valid(line) {
		return errors.New("invalid UTF-8")
	}
	d := json.NewDecoder(bytes.NewReader(line))
	if tok, err := d.Token(); err != nil || tok != json.Delim('{') {
		return errors.New("expected JSON object")
	}
	fields := make(map[string]any, 7)
	v := reflect.ValueOf(dstStruct).Elem()
	t := v.Type()
	for i := 0; i < v.NumField(); i++ {
		name, _, _ := strings.Cut(t.Field(i).Tag.Get("json"), ",")
		fields[name] = v.Field(i).Addr().Interface()
	}
	seen := make(map[string]bool, len(fields))
	for d.More() {
		rawKey, err := d.Token()
		key, ok := rawKey.(string)
		if err != nil || !ok {
			return errors.New("invalid JSON key")
		}
		if seen[key] {
			return fmt.Errorf("duplicate key %q", key)
		}
		dst, known := fields[key]
		if !known {
			return fmt.Errorf("unknown field %q", key)
		}
		seen[key] = true
		var rawVal json.RawMessage
		if err := d.Decode(&rawVal); err != nil {
			return fmt.Errorf("decode %q: %w", key, err)
		}
		if bytes.Equal(bytes.TrimSpace(rawVal), []byte("null")) {
			return fmt.Errorf("null value for field %q", key)
		}
		if ss, isStrSlice := dst.(*[]string); isStrSlice {
			if err := decodeNonNullStringSlice(rawVal, ss); err != nil {
				return fmt.Errorf("unmarshal %q: %w", key, err)
			}
			continue
		}
		if err := json.Unmarshal(rawVal, dst); err != nil {
			return fmt.Errorf("unmarshal %q: %w", key, err)
		}
	}
	if tok, err := d.Token(); err != nil || tok != json.Delim('}') {
		return errors.New("unterminated JSON object")
	}
	if _, err := d.Token(); err != io.EOF {
		return errors.New("trailing data after JSON object")
	}
	return nil
}

func escapeMDCell(s string) string {
	clean := safefile.SanitizeField(s)
	clean = strings.ReplaceAll(clean, "|", "\\|")
	clean = strings.ReplaceAll(clean, "`", "'")
	return clean
}

func writeSingleOutput(w io.Writer, resp queryResponse, format string) error {
	switch format {
	case "jsonl":
		b, err := json.Marshal(resp)
		if err != nil {
			return err
		}
		_, err = w.Write(append(b, '\n'))
		return err
	case "json":
		b, err := json.MarshalIndent(resp, "", "  ")
		if err != nil {
			return err
		}
		_, err = w.Write(append(b, '\n'))
		return err
	case "markdown":
		if resp.ID != "" {
			fmt.Fprintf(w, "### Query `%s` (`%s`, %.2f ms)\n\n", escapeMDCell(resp.ID), escapeMDCell(resp.Toolchain), resp.ElapsedMS)
		} else {
			fmt.Fprintf(w, "### Premise Search (`%s`, %.2f ms)\n\n", escapeMDCell(resp.Toolchain), resp.ElapsedMS)
		}
		fmt.Fprintln(w, "| Rank | Name | Origin | Toolchain | Score | Module |")
		fmt.Fprintln(w, "|---:|---|---|---|---:|---|")
		for _, h := range resp.Results {
			tc := h.LeanToolchain
			if h.CrossToolchain {
				tc += " (cross)"
			}
			fmt.Fprintf(w, "| %d | `%s` | `%s` | `%s` | %.4f | `%s` |\n",
				h.Rank, escapeMDCell(h.DeclName), escapeMDCell(h.Origin), escapeMDCell(tc), h.Score, escapeMDCell(h.Module))
		}
		fmt.Fprintln(w)
		return nil
	default:
		return fmt.Errorf("unsupported format %q", format)
	}
}
