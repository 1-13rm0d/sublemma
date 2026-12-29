package main

import (
	"cmp"
	"errors"
	"fmt"
	"math"
	"path"
	"slices"
	"strings"
	"unicode"
	"unicode/utf8"

	"github.com/1-13rm0d/sublemma/tools/internal/leanlex"
)

type Member struct {
	DeclName       string `json:"decl_name"`
	DeclKind       string `json:"decl_kind"`
	Visibility     string `json:"visibility"`
	Origin         string `json:"origin"`
	LineCount      int    `json:"line_count"`
	StartLine      int    `json:"start_line"`
	EndLine        int    `json:"end_line"`
	LeanToolchain  string `json:"lean_toolchain"`
	AxiomsVerified bool   `json:"axioms_verified"`
	SourcePath     string `json:"source_path"`
	Root           string `json:"problem_root"`
}
type candidate struct {
	Member
	module, short, sig string
	tokens, constants  []string
	compute            bool
}

type ScanOptions struct {
	// Nil excludes main and solution. An empty map disables name filtering.
	ExcludeNames map[string]bool
}

var defaultExcludeNames = map[string]bool{"main": true, "solution": true}

func shortName(name string) string {
	return name[strings.LastIndexByte(name, '.')+1:]
}

func eligible(e CatalogEntry, excluded map[string]bool) bool {
	if excluded == nil {
		excluded = defaultExcludeNames
	}
	switch e.DeclKind {
	case "def", "abbrev", "theorem", "lemma":
	default:
		return false
	}
	return !e.HasSorry && path.Base(e.SourcePath) != "Challenge.lean" && !excluded[shortName(e.DeclName)] && !(e.Origin == "mathstore_own" && e.ArtifactKind == "genuine_disproof" && !e.AxiomsVerified)
}

func root(e CatalogEntry) string {
	switch e.Origin {
	case "mathstore_own":
		p, _, _ := strings.Cut(e.SourcePath, "#")
		return cmp.Or(e.ProblemID, e.Module, p)
	case "sublemma_proof":
		p, ok := strings.CutPrefix(e.SourcePath, "proofs/")
		slug, _, _ := strings.Cut(p, "/")
		if ok && slug != "" {
			return "proofs/" + slug
		}
		return ""
	}
	return cmp.Or(e.Module, e.SourcePath)
}

func unique(ss []string) []string {
	slices.Sort(ss)
	return slices.Compact(ss)
}

func normalize(src string) (string, []string) {
	names := map[string]string{}
	words := []string{}
	for _, t := range leanlex.Lex(src) {
		if t.Kind == leanlex.TokenLineComment || t.Kind == leanlex.TokenBlockComment {
			continue
		}
		w := src[t.Start:t.End]
		r, _ := utf8.DecodeRuneInString(w)
		if t.Kind == leanlex.TokenIdent && unicode.IsLower(r) && !strings.Contains(w, ".") {
			switch w {
			case "fun", "let", "in", "if", "then", "else", "by", "match", "with", "forall", "exists", "have", "show", "from", "do", "where":
			default:
				if _, ok := names[w]; !ok {
					names[w] = fmt.Sprintf("v%d", len(names))
				}
				w = names[w]
			}
		}
		words = append(words, w)
	}
	return strings.Join(words, " "), unique(words)
}

func prepare(e CatalogEntry) candidate {
	c := candidate{
		Member: Member{
			DeclName: e.DeclName, DeclKind: e.DeclKind, Visibility: e.Visibility, Origin: e.Origin,
			LineCount: e.LineCount, StartLine: e.StartLine, EndLine: e.EndLine, LeanToolchain: e.LeanToolchain,
			AxiomsVerified: e.AxiomsVerified, SourcePath: e.SourcePath, Root: root(e),
		},
		module: e.Module, short: shortName(e.DeclName),
	}
	c.sig, c.tokens = normalize(e.TypeSignature)
	for _, w := range e.ConstantsUsed {
		r, _ := utf8.DecodeRuneInString(w)
		if unicode.IsUpper(r) || strings.Contains(w, ".") {
			c.constants = append(c.constants, w)
		}
	}
	c.constants = unique(c.constants)
	hits := map[string]bool{}
	for _, ws := range [][]string{c.tokens, e.ConstantsUsed} {
		for _, w := range ws {
			head, _, _ := strings.Cut(w, ".")
			switch head {
			case "decide", "native_decide":
				c.compute = true
			case "Decidable", "BitVec", "ZMod", "Fin", "List", "Array", "Bool":
				hits[head] = true
			}
			if w == "Finset.univ" || strings.HasPrefix(w, "Finset.univ.") {
				hits["Finset.univ"] = true
			}
		}
	}
	c.compute = c.compute || len(hits) >= 2
	return c
}

func jaccard(a, b []string) float64 {
	if len(a) == 0 || len(b) == 0 {
		return 0
	}
	common := 0
	for i, j := 0, 0; i < len(a) && j < len(b); {
		switch strings.Compare(a[i], b[j]) {
		case -1:
			i++
		case 1:
			j++
		default:
			common++
			i++
			j++
		}
	}
	return float64(common) / float64(len(a)+len(b)-common)
}

func similarity(a, b candidate) float64 {
	s, k := jaccard(a.tokens, b.tokens), jaccard(a.constants, b.constants)
	named := a.short == b.short && a.short != "aux" && a.short != ""
	if min(len(a.tokens), len(b.tokens)) <= 5 && !named {
		s *= .25
	}
	if a.sig == b.sig && len(a.tokens) > 5 {
		return 1
	}
	score := .5*s + .5*k
	if named && (s >= .3 || k > 0) {
		score += .22
	}
	return min(1, score)
}

type Cluster struct {
	Rank      int      `json:"rank"`
	ID        string   `json:"cluster_id"`
	Pattern   string   `json:"pattern_summary"`
	Existing  bool     `json:"already_in_lemmas"`
	Reuse     int      `json:"reuse_count"`
	Saved     int64    `json:"est_lines_saved"`
	Score     int64    `json:"mdl_score"`
	Dest      string   `json:"proposed_dest"`
	Why       string   `json:"dest_rationale"`
	Chains    []string `json:"lean_toolchains"`
	Mismatch  bool     `json:"toolchain_mismatch"`
	Shared    []string `json:"shared_constants"`
	Signature string   `json:"normalized_signature"`
	Average   float64  `json:"avg_similarity"`
	Members   []Member `json:"members"`
}
type Counts struct {
	Total    int `json:"total_entries_read"`
	Eligible int `json:"eligible_entries"`
	Excluded int `json:"excluded_entries"`
}
type MDLConfig struct {
	CHdr    int64 `json:"c_hdr"`
	CCall   int64 `json:"c_call"`
	MinGain int64 `json:"min_mdl_gain"`
}

var defaultMDL = MDLConfig{CHdr: 4, CCall: 1, MinGain: 1}

func (cfg MDLConfig) validate() error {
	if cfg.CHdr < 0 || cfg.CCall < 0 || cfg.MinGain < 0 {
		return errors.New("MDL costs and minimum gain must be nonnegative")
	}
	return nil
}

func mdlGain(total, smallest int64, k int, cfg MDLConfig) (int64, error) {
	if err := cfg.validate(); err != nil {
		return 0, err
	}
	if k < 1 || smallest < 0 || total < smallest {
		return 0, errors.New("invalid MDL group")
	}
	if cfg.CCall > (math.MaxInt64-cfg.CHdr)/int64(k) {
		return 0, errors.New("MDL overhead overflow")
	}
	overhead := cfg.CHdr + int64(k)*cfg.CCall
	// Gross savings and overhead are both in [0, MaxInt64], so their
	// difference and its negation are representable.
	return (total - smallest) - overhead, nil
}

type Report struct {
	Version int `json:"schema_version"`
	Counts
	MDLConfig
	RejectedBloatClusters          int       `json:"rejected_bloat_clusters"`
	RejectedTieClusters            int       `json:"rejected_tie_clusters"`
	RejectedBelowThresholdClusters int       `json:"rejected_below_threshold_clusters"`
	PreventedBloatLines            int64     `json:"prevented_bloat_lines"`
	Threshold                      float64   `json:"min_similarity"`
	Top                            int       `json:"top_limit"`
	New                            []Cluster `json:"new_candidates"`
	Existing                       []Cluster `json:"already_in_lemmas_matches"`
}

func compareBool(a, b bool) int {
	if a == b {
		return 0
	}
	if a {
		return 1
	}
	return -1
}

func compare(a, b candidate) int {
	if d := cmp.Or(
		cmp.Compare(a.Origin, b.Origin),
		cmp.Compare(a.module, b.module),
		cmp.Compare(a.SourcePath, b.SourcePath),
		cmp.Compare(a.StartLine, b.StartLine),
		cmp.Compare(a.DeclName, b.DeclName),
	); d != 0 {
		return d
	}
	// Repeated locations can carry different catalog metadata.
	return cmp.Or(
		cmp.Compare(a.sig, b.sig), slices.Compare(a.constants, b.constants),
		cmp.Compare(a.Root, b.Root), cmp.Compare(a.DeclKind, b.DeclKind),
		cmp.Compare(a.Visibility, b.Visibility), cmp.Compare(a.LineCount, b.LineCount),
		cmp.Compare(a.EndLine, b.EndLine), cmp.Compare(a.LeanToolchain, b.LeanToolchain),
		compareBool(a.AxiomsVerified, b.AxiomsVerified),
		compareBool(a.compute, b.compute),
	)
}

func cluster(group []candidate, id int, avg float64, cfg MDLConfig) (Cluster, error) {
	seed := group[0]
	c := Cluster{
		ID: fmt.Sprintf("C%06d", id), Pattern: seed.short,
		Signature: seed.sig, Average: avg, Chains: []string{},
		Shared: append([]string{}, seed.constants...),
	}
	for _, m := range group[1:] {
		if m.short != seed.short {
			c.Pattern += " ↔ " + m.short
			break
		}
	}
	roots := map[string]bool{}
	smallest := seed.LineCount
	var total int64
	computational := 0
	for _, m := range group {
		roots[m.Root] = true
		c.Members = append(c.Members, m.Member)
		c.Existing = c.Existing || m.Origin == "sublemma_lemma"
		if m.LeanToolchain != "" {
			c.Chains = append(c.Chains, m.LeanToolchain)
		}
		c.Shared = slices.DeleteFunc(c.Shared, func(w string) bool { _, ok := slices.BinarySearch(m.constants, w); return !ok })
		if m.compute || m.DeclKind == "def" || m.DeclKind == "abbrev" {
			computational++
		}
		smallest = min(smallest, m.LineCount)
		if m.LineCount < 0 || math.MaxInt64-total < int64(m.LineCount) {
			return c, errors.New("line count overflow")
		}
		total += int64(m.LineCount)
	}
	c.Chains = unique(c.Chains)
	c.Mismatch = len(c.Chains) > 1
	c.Reuse = len(roots)
	c.Saved = total - int64(smallest)
	gain, err := mdlGain(total, int64(smallest), len(group), cfg)
	if err != nil {
		return c, err
	}
	c.Score = gain
	switch {
	case computational > len(group)/2:
		c.Dest, c.Why = "tools/", "Mostly definitions or finite computations"
	case total/int64(len(group)) >= 40:
		c.Dest, c.Why = "templates/", "Proofs average at least 40 lines"
	default:
		c.Dest, c.Why = "lemmas/", "Compact reusable helpers"
	}
	return c, nil
}

func (r *Report) addGroup(group []candidate, id int, avg float64) error {
	c, err := cluster(group, id, avg, r.MDLConfig)
	if err != nil {
		return err
	}
	switch {
	case c.Score >= r.MinGain:
		if c.Existing {
			r.Existing = append(r.Existing, c)
		} else {
			r.New = append(r.New, c)
		}
	case c.Score < 0:
		if r.PreventedBloatLines > math.MaxInt64+c.Score {
			return errors.New("prevented bloat overflow")
		}
		r.PreventedBloatLines -= c.Score
		r.RejectedBloatClusters++
	case c.Score == 0:
		r.RejectedTieClusters++
	default:
		r.RejectedBelowThresholdClusters++
	}
	return nil
}

func rank(rows []candidate, n, top int, threshold float64) (Report, error) {
	report, _, err := rankWithStats(rows, n, top, threshold, scanModeAuto, defaultMDL)
	return report, err
}

func rankWithStats(rows []candidate, n, top int, threshold float64, mode scanMode, cfg MDLConfig) (Report, scanStats, error) {
	stats := scanStats{totalPairs: int64(len(rows)) * int64(len(rows)-1) / 2}
	r := Report{Version: 1, Counts: Counts{n, len(rows), n - len(rows)}, MDLConfig: cfg,
		Threshold: threshold, Top: top, New: []Cluster{}, Existing: []Cluster{}}
	slices.SortFunc(rows, compare)
	used := make([]bool, len(rows))
	var index *scanIndex
	if mode == scanModeLSH || (mode == scanModeAuto && len(rows) >= autoLSHThreshold) {
		if b, width := selectLSHParams(threshold); b > 0 {
			index = newScanIndex(rows, b, width)
		}
	}
	// Compare every member directly to a fixed seed. Reserve same-name
	// matches first so generic signature overlap cannot absorb known copies.
	for _, named := range []bool{true, false} {
		for i, a := range rows {
			if used[i] || a.Root == "" {
				continue
			}
			group := []candidate{a}
			sum := 0.0
			var hits []int
			count := len(rows) - i - 1
			if index != nil {
				hits = index.gather(rows, used, i, named)
				count = len(hits)
			}
			for k := range count {
				j := i + 1 + k
				if index != nil {
					j = hits[k]
					if j <= i {
						continue
					}
				}
				b := rows[j]
				if used[j] || b.Root == "" || a.Root == b.Root || (named && a.short != b.short) {
					continue
				}
				stats.candidatesChecked++
				if sim := similarity(a, b); sim >= threshold {
					group = append(group, b)
					used[j] = true
					sum += sim
				}
			}
			if len(group) == 1 {
				continue
			}
			used[i] = true
			if err := r.addGroup(group, i+1, sum/float64(len(group)-1)); err != nil {
				return r, stats, err
			}
		}
	}
	for _, section := range []*[]Cluster{&r.New, &r.Existing} {
		slices.SortFunc(*section, func(a, b Cluster) int {
			return cmp.Or(cmp.Compare(b.Score, a.Score), cmp.Compare(b.Reuse, a.Reuse), cmp.Compare(b.Saved, a.Saved), cmp.Compare(a.ID, b.ID))
		})
		*section = (*section)[:min(top, len(*section))]
		for i := range *section {
			(*section)[i].Rank = i + 1
		}
	}
	return r, stats, nil
}
