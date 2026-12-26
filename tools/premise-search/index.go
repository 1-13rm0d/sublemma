package main

import (
	"bytes"
	"encoding/gob"
	"fmt"
	"math"
	"sort"
	"strings"

	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
)

const (
	indexFormatVersion = 1

	bm25K1 = 1.2
	bm25B  = 0.75

	defaultBM25Weight    = 0.65
	defaultJaccardWeight = 0.35
	defaultSublemmaBoost = 1.25
)

// Posting records one document occurrence and term frequency in the inverted index.
type Posting struct {
	DocID uint32
	TF    uint16
}

// DocRecord stores normalized searchable metadata for one premise or template.
type DocRecord struct {
	DeclName       string
	DeclKind       string
	Visibility     string
	Module         string
	Origin         string
	TypeSignature  string
	LeanToolchain  string
	AxiomsVerified bool
	SourcePath     string
	SourceSHA256   string
	ProblemID      string
	Docstring      string
	DocLen         int
	ConstWeightSum float64
}

// Index is a serializable inverted index supporting sub-100ms hybrid BM25 +
// IDF-weighted Lean constant Jaccard retrieval.
type Index struct {
	FormatVersion int
	Docs          []DocRecord
	AvgDocLen     float64
	Postings      map[string][]Posting
	TermIDF       map[string]float64
	ConstPostings map[string][]uint32
	ConstIDF      map[string]float64
}

// BuildOptions controls hygiene filtering during index construction.
type BuildOptions struct {
	ExcludeNames map[string]bool
}

// DefaultExcludeNames returns the default wrapper names excluded from retrieval
// (matching consolidate-scan: main, solution).
func DefaultExcludeNames() map[string]bool {
	return map[string]bool{
		"main":     true,
		"solution": true,
	}
}

func declLeafName(declName string) string {
	if idx := strings.LastIndexByte(declName, '.'); idx >= 0 {
		return declName[idx+1:]
	}
	return declName
}

// BuildIndex constructs an inverted Index from catalog entries and templates,
// excluding has_sorry == true, visibility == "private", and ExcludeNames.
func BuildIndex(entries []CatalogEntry, templates []templateEntry, opts BuildOptions) *Index {
	idx := &Index{
		FormatVersion: indexFormatVersion,
		Postings:      make(map[string][]Posting),
		TermIDF:       make(map[string]float64),
		ConstPostings: make(map[string][]uint32),
		ConstIDF:      make(map[string]float64),
	}

	var docConsts [][]string
	totalLen := 0

	for _, e := range entries {
		if e.HasSorry {
			continue
		}
		if strings.EqualFold(strings.TrimSpace(e.Visibility), "private") {
			continue
		}
		if opts.ExcludeNames[e.DeclName] || opts.ExcludeNames[declLeafName(e.DeclName)] {
			continue
		}

		// Build weighted BM25 term stream: identifier name boosted (2x), signature, module, docstring.
		var tokens []string
		splitIdentSubtokens(e.DeclName, &tokens)
		splitIdentSubtokens(e.DeclName, &tokens)
		if e.Module != "" {
			splitIdentSubtokens(e.Module, &tokens)
		}
		sigTerms, sigConsts := tokenizeLeanText(e.TypeSignature)
		tokens = append(tokens, sigTerms...)
		if e.Docstring != "" {
			tokens = append(tokens, tokenizeProse(e.Docstring)...)
		}

		// Merge explicit constants_used with signature constants.
		constSet := make(map[string]bool, len(e.ConstantsUsed)+len(sigConsts))
		for _, c := range e.ConstantsUsed {
			c = strings.TrimSpace(c)
			if c != "" && !leanKeywords[c] {
				constSet[c] = true
			}
		}
		for _, c := range sigConsts {
			if c != "" && !leanKeywords[c] {
				constSet[c] = true
			}
		}
		consts := make([]string, 0, len(constSet))
		for c := range constSet {
			consts = append(consts, c)
		}
		sort.Strings(consts)

		docID := uint32(len(idx.Docs))
		docLen := len(tokens)
		if docLen == 0 {
			docLen = 1
		}
		totalLen += docLen

		idx.Docs = append(idx.Docs, DocRecord{
			DeclName:       e.DeclName,
			DeclKind:       e.DeclKind,
			Visibility:     e.Visibility,
			Module:         e.Module,
			Origin:         e.Origin,
			TypeSignature:  e.TypeSignature,
			LeanToolchain:  e.LeanToolchain,
			AxiomsVerified: e.AxiomsVerified,
			SourcePath:     e.SourcePath,
			SourceSHA256:   e.SourceSHA256,
			ProblemID:      e.ProblemID,
			Docstring:      e.Docstring,
			DocLen:         docLen,
		})
		docConsts = append(docConsts, consts)

		tf := termFreqs(tokens)
		for term, count := range tf {
			idx.Postings[term] = append(idx.Postings[term], Posting{DocID: docID, TF: count})
		}
		for _, c := range consts {
			idx.ConstPostings[c] = append(idx.ConstPostings[c], docID)
		}
	}

	for _, tmpl := range templates {
		var tokens []string
		splitIdentSubtokens(tmpl.Name, &tokens)
		tokens = append(tokens, tokenizeProse(tmpl.Title)...)
		tokens = append(tokens, tokenizeProse(tmpl.Title)...)
		tokens = append(tokens, tokenizeProse(tmpl.Body)...)
		leanTerms, leanConsts := tokenizeLeanText(tmpl.Body)
		tokens = append(tokens, leanTerms...)

		docID := uint32(len(idx.Docs))
		docLen := len(tokens)
		if docLen == 0 {
			docLen = 1
		}
		totalLen += docLen

		idx.Docs = append(idx.Docs, DocRecord{
			DeclName:      tmpl.Name,
			DeclKind:      "template",
			Visibility:    "public",
			Module:        "templates",
			Origin:        originTemplate,
			TypeSignature: tmpl.Title,
			SourcePath:    tmpl.SourcePath,
			DocLen:        docLen,
		})
		docConsts = append(docConsts, leanConsts)

		tf := termFreqs(tokens)
		for term, count := range tf {
			idx.Postings[term] = append(idx.Postings[term], Posting{DocID: docID, TF: count})
		}
		for _, c := range leanConsts {
			idx.ConstPostings[c] = append(idx.ConstPostings[c], docID)
		}
	}

	n := float64(len(idx.Docs))
	if n > 0 {
		idx.AvgDocLen = float64(totalLen) / n
	} else {
		idx.AvgDocLen = 1.0
	}

	// Precompute BM25 IDF and constant IDF weights.
	for term, plist := range idx.Postings {
		df := float64(len(plist))
		idx.TermIDF[term] = math.Log((n-df+0.5)/(df+0.5) + 1.0)
	}
	for c, plist := range idx.ConstPostings {
		df := float64(len(plist))
		idx.ConstIDF[c] = math.Log((n+1.0)/(df+1.0)) + 1.0
	}
	for i, consts := range docConsts {
		var sum float64
		for _, c := range consts {
			sum += idx.ConstIDF[c]
		}
		idx.Docs[i].ConstWeightSum = sum
	}
	return idx
}

// SaveIndex writes a binary gob index atomically via safefile.WriteAtomic.
func SaveIndex(path string, idx *Index, inputPaths []string) error {
	for _, inPath := range inputPaths {
		if inPath == "" {
			continue
		}
		if err := safefile.RejectAlias(inPath, path); err != nil {
			return fmt.Errorf("--build-index invalid: %w", err)
		}
	}
	var buf bytes.Buffer
	if err := gob.NewEncoder(&buf).Encode(idx); err != nil {
		return fmt.Errorf("encode index: %w", err)
	}
	if err := safefile.WriteAtomic(path, buf.Bytes(), 0o644); err != nil {
		return fmt.Errorf("write index %q: %w", path, err)
	}
	return nil
}

// LoadIndex loads a prebuilt binary gob index safely via safefile.ReadRegularBounded.
func LoadIndex(path string) (*Index, error) {
	data, ok, err := safefile.ReadRegularBounded(path, maxIndexFileBytes, "index")
	if err != nil {
		return nil, fmt.Errorf("read index %q: %w", path, err)
	}
	if !ok {
		return nil, fmt.Errorf("index %q does not exist", path)
	}
	var idx Index
	if err := gob.NewDecoder(bytes.NewReader(data)).Decode(&idx); err != nil {
		return nil, fmt.Errorf("decode index %q: %w", path, err)
	}
	if idx.FormatVersion != indexFormatVersion {
		return nil, fmt.Errorf("unsupported index format version %d (want %d)", idx.FormatVersion, indexFormatVersion)
	}
	if err := validateIndex(&idx); err != nil {
		return nil, fmt.Errorf("corrupt index %q: %w", path, err)
	}
	return &idx, nil
}

func isFiniteNonNeg(v float64) bool {
	return !math.IsNaN(v) && !math.IsInf(v, 0) && v >= 0
}

func validateIndex(idx *Index) error {
	if math.IsNaN(idx.AvgDocLen) || math.IsInf(idx.AvgDocLen, 0) || idx.AvgDocLen <= 0 {
		return fmt.Errorf("invalid AvgDocLen %v", idx.AvgDocLen)
	}
	nDocs := uint32(len(idx.Docs))
	for i, d := range idx.Docs {
		if d.DocLen <= 0 {
			return fmt.Errorf("doc %d has invalid DocLen %d", i, d.DocLen)
		}
		if !isFiniteNonNeg(d.ConstWeightSum) {
			return fmt.Errorf("doc %d has invalid ConstWeightSum %v", i, d.ConstWeightSum)
		}
	}
	for term, v := range idx.TermIDF {
		if !isFiniteNonNeg(v) {
			return fmt.Errorf("term %q has invalid IDF %v", term, v)
		}
	}
	for term, plist := range idx.Postings {
		if !isFiniteNonNeg(idx.TermIDF[term]) {
			return fmt.Errorf("term %q has invalid IDF %v", term, idx.TermIDF[term])
		}
		for _, p := range plist {
			if p.DocID >= nDocs {
				return fmt.Errorf("term %q posting DocID %d out of range (%d docs)", term, p.DocID, nDocs)
			}
		}
	}
	for c, v := range idx.ConstIDF {
		if !isFiniteNonNeg(v) {
			return fmt.Errorf("constant %q has invalid IDF %v", c, v)
		}
	}
	for c, plist := range idx.ConstPostings {
		if !isFiniteNonNeg(idx.ConstIDF[c]) {
			return fmt.Errorf("constant %q has invalid IDF %v", c, idx.ConstIDF[c])
		}
		for _, docID := range plist {
			if docID >= nDocs {
				return fmt.Errorf("constant %q posting DocID %d out of range (%d docs)", c, docID, nDocs)
			}
		}
	}
	return nil
}

// SearchQuery configures one premise/template search request.
type SearchQuery struct {
	ID                          string
	Query                       string
	Toolchain                   string
	TopK                        int
	SublemmaBoost               float64
	BM25Weight                  float64
	JaccardWeight               float64
	AllowCrossToolchainSublemma bool
	ExcludeProblemIDs           map[string]bool
	ExcludeSHA256s              map[string]bool
}

// SearchHit is one ranked retrieval result.
type SearchHit struct {
	Rank           int     `json:"rank"`
	DeclName       string  `json:"decl_name"`
	DeclKind       string  `json:"decl_kind"`
	Module         string  `json:"module"`
	Origin         string  `json:"origin"`
	LeanToolchain  string  `json:"lean_toolchain,omitempty"`
	CrossToolchain bool    `json:"cross_toolchain"`
	Score          float64 `json:"score"`
	BM25Score      float64 `json:"bm25_score"`
	JaccardScore   float64 `json:"jaccard_score"`
	TypeSignature  string  `json:"type_signature"`
	SourcePath     string  `json:"source_path"`
	SourceSHA256   string  `json:"source_sha256,omitempty"`
	ProblemID      string  `json:"problem_id,omitempty"`
	docID          uint32
}

func originPriority(origin string) int {
	switch origin {
	case originSublemmaLemma:
		return 0
	case originTemplate:
		return 1
	case originMathstoreOwn:
		return 2
	case originSublemmaProof:
		return 3
	case originMathlib4:
		return 4
	default:
		return 5
	}
}

// Search executes hybrid BM25 + IDF-weighted Jaccard retrieval over the index
// with mandatory toolchain filtering and deterministic tie-breaking.
func (idx *Index) Search(req SearchQuery) ([]SearchHit, error) {
	if idx == nil || len(idx.Docs) == 0 {
		return []SearchHit{}, nil
	}
	canonicalTC, err := normalizeToolchain(req.Toolchain)
	if err != nil {
		return nil, err
	}
	topK := req.TopK
	if topK <= 0 {
		topK = 10
	}
	bm25W := req.BM25Weight
	jaccardW := req.JaccardWeight
	if math.IsNaN(bm25W) || math.IsInf(bm25W, 0) || bm25W < 0 {
		return nil, fmt.Errorf("invalid BM25Weight %v", bm25W)
	}
	if math.IsNaN(jaccardW) || math.IsInf(jaccardW, 0) || jaccardW < 0 {
		return nil, fmt.Errorf("invalid JaccardWeight %v", jaccardW)
	}
	if bm25W == 0 && jaccardW == 0 {
		bm25W = defaultBM25Weight
		jaccardW = defaultJaccardWeight
	}
	subBoost := req.SublemmaBoost
	if math.IsNaN(subBoost) || math.IsInf(subBoost, 0) || subBoost < 0 {
		return nil, fmt.Errorf("invalid SublemmaBoost %v", subBoost)
	}
	if subBoost == 0 {
		subBoost = defaultSublemmaBoost
	}

	leanTerms, qConsts := tokenizeLeanText(req.Query)
	proseTerms := tokenizeProse(req.Query)
	allQTerms := append(leanTerms, proseTerms...)
	if len(allQTerms) == 0 && len(qConsts) == 0 {
		return []SearchHit{}, nil
	}
	qTermFreq := termFreqs(allQTerms)
	sortedQTerms := make([]string, 0, len(qTermFreq))
	for term := range qTermFreq {
		sortedQTerms = append(sortedQTerms, term)
	}
	sort.Strings(sortedQTerms)

	// Accumulate BM25 scores in sorted term order for deterministic IEEE-754 sums.
	bm25Scores := make(map[uint32]float64, 256)
	avgDL := idx.AvgDocLen
	if avgDL <= 0 {
		avgDL = 1.0
	}
	for _, term := range sortedQTerms {
		plist := idx.Postings[term]
		if len(plist) == 0 {
			continue
		}
		idf := idx.TermIDF[term]
		for _, p := range plist {
			dl := float64(idx.Docs[p.DocID].DocLen)
			tf := float64(p.TF)
			num := tf * (bm25K1 + 1.0)
			den := tf + bm25K1*(1.0-bm25B+bm25B*(dl/avgDL))
			bm25Scores[p.DocID] += idf * (num / den)
		}
	}

	// Accumulate IDF-weighted Jaccard intersection over query Lean constants.
	constInter := make(map[uint32]float64, 256)
	var queryConstWeightSum float64
	for _, c := range qConsts {
		w, ok := idx.ConstIDF[c]
		if !ok {
			continue
		}
		queryConstWeightSum += w
		for _, docID := range idx.ConstPostings[c] {
			constInter[docID] += w
		}
	}

	// Candidate union of BM25 and constant-overlap hits.
	candSet := make(map[uint32]struct{}, len(bm25Scores)+len(constInter))
	for docID := range bm25Scores {
		candSet[docID] = struct{}{}
	}
	for docID := range constInter {
		candSet[docID] = struct{}{}
	}

	// Filter candidates and compute max BM25 among eligible candidates for normalization.
	eligible := make([]uint32, 0, len(candSet))
	var maxBM25 float64
	for docID := range candSet {
		doc := &idx.Docs[docID]
		if doc.ProblemID != "" && req.ExcludeProblemIDs[doc.ProblemID] {
			continue
		}
		if doc.SourceSHA256 != "" && req.ExcludeSHA256s[doc.SourceSHA256] {
			continue
		}
		if !passesToolchainFilter(doc, canonicalTC, req.AllowCrossToolchainSublemma) {
			continue
		}
		eligible = append(eligible, docID)
		if s := bm25Scores[docID]; s > maxBM25 {
			maxBM25 = s
		}
	}

	hits := make([]SearchHit, 0, len(eligible))
	for _, docID := range eligible {
		doc := &idx.Docs[docID]
		rawBM25 := bm25Scores[docID]
		var normBM25 float64
		if maxBM25 > 0 {
			normBM25 = rawBM25 / maxBM25
		}
		var jaccard float64
		if inter := constInter[docID]; inter > 0 {
			union := queryConstWeightSum + doc.ConstWeightSum - inter
			if union > 0 {
				jaccard = inter / union
			}
		}
		boost := 1.0
		if doc.Origin == originSublemmaLemma {
			boost = subBoost
		}
		combined := (bm25W*normBM25 + jaccardW*jaccard) * boost
		if combined <= 0 {
			continue
		}
		crossTC := doc.Origin == originSublemmaLemma && doc.LeanToolchain != canonicalTC
		hits = append(hits, SearchHit{
			DeclName:       doc.DeclName,
			DeclKind:       doc.DeclKind,
			Module:         doc.Module,
			Origin:         doc.Origin,
			LeanToolchain:  doc.LeanToolchain,
			CrossToolchain: crossTC,
			Score:          math.Round(combined*1e6) / 1e6,
			BM25Score:      math.Round(rawBM25*1e6) / 1e6,
			JaccardScore:   math.Round(jaccard*1e6) / 1e6,
			TypeSignature:  doc.TypeSignature,
			SourcePath:     doc.SourcePath,
			SourceSHA256:   doc.SourceSHA256,
			ProblemID:      doc.ProblemID,
			docID:          docID,
		})
	}

	// Deterministic tie-breaking: score desc, origin priority asc, decl_name asc,
	// module asc, source_path asc, source_sha256 asc, docID asc.
	sort.Slice(hits, func(i, j int) bool {
		a, b := hits[i], hits[j]
		if a.Score != b.Score {
			return a.Score > b.Score
		}
		pa, pb := originPriority(a.Origin), originPriority(b.Origin)
		if pa != pb {
			return pa < pb
		}
		if a.DeclName != b.DeclName {
			return a.DeclName < b.DeclName
		}
		if a.Module != b.Module {
			return a.Module < b.Module
		}
		if a.SourcePath != b.SourcePath {
			return a.SourcePath < b.SourcePath
		}
		if a.SourceSHA256 != b.SourceSHA256 {
			return a.SourceSHA256 < b.SourceSHA256
		}
		return a.docID < b.docID
	})

	if len(hits) > topK {
		hits = hits[:topK]
	}
	for i := range hits {
		hits[i].Rank = i + 1
	}
	return hits, nil
}

func passesToolchainFilter(doc *DocRecord, targetTC string, allowCrossSublemma bool) bool {
	if doc.Origin == originTemplate {
		return true
	}
	if doc.Origin == originSublemmaLemma {
		if doc.LeanToolchain == targetTC {
			return true
		}
		return allowCrossSublemma
	}
	// Strictly fail-closed for mathlib4, mathstore_own, and sublemma_proof:
	// must match targetTC exactly (zero cross-toolchain Mathlib leakage).
	return doc.LeanToolchain == targetTC
}
