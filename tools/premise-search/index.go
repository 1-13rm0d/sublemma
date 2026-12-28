package main

import (
	"bytes"
	"encoding/gob"
	"fmt"
	"math"
	"sort"
	"strings"
	"sync"

	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
)

const (
	indexFormatVersion = 3
	defaultBlockWidth  = 32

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

type termList struct {
	IDs *EF
	TF  []uint16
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
	BlockWidth    uint32
	DocMeta       []DocMeta
	OriginMask    []byte
	TermBlocks    map[string][]BlockMaxPostingList
	ConstBlocks   map[string][]ConstBlockMaxList
	TermMaxBM25   map[string]float64
	ConstMinMass  map[string]float64
	FormatVersion int
	Docs          []DocRecord
	AvgDocLen     float64
	TermLists     map[string]termList
	TermIDF       map[string]float64
	ConstLists    map[string]*EF
	ConstIDF      map[string]float64

	scratchPool sync.Pool // unexported: ignored by encoding/gob
}

type searchScratch struct {
	bm25     []float64
	inter    []float64
	seen     []uint32
	gen      uint32
	touched  []uint32
	eligible []uint32
}

func (idx *Index) acquireScratch(nDocs int) *searchScratch {
	if raw := idx.scratchPool.Get(); raw != nil {
		sc := raw.(*searchScratch)
		if len(sc.bm25) == nDocs {
			if sc.gen == math.MaxUint32 {
				clear(sc.seen)
				sc.gen = 0
			}
			sc.gen++
			sc.touched = sc.touched[:0]
			sc.eligible = sc.eligible[:0]
			return sc
		}
	}
	return &searchScratch{
		bm25:     make([]float64, nDocs),
		inter:    make([]float64, nDocs),
		seen:     make([]uint32, nDocs),
		gen:      1,
		touched:  make([]uint32, 0, 1024),
		eligible: make([]uint32, 0, 1024),
	}
}

func (idx *Index) releaseScratch(sc *searchScratch) {
	for _, docID := range sc.touched {
		sc.bm25[docID] = 0
		sc.inter[docID] = 0
	}
	sc.touched = sc.touched[:0]
	sc.eligible = sc.eligible[:0]
	idx.scratchPool.Put(sc)
}

type scoredDoc struct {
	docID   uint32
	score   float64
	rawBM25 float64
	jaccard float64
}

func scoredDocBetter(docs []DocRecord, a, b scoredDoc) bool {
	if a.score != b.score {
		return a.score > b.score
	}
	da, db := &docs[a.docID], &docs[b.docID]
	pa, pb := originPriority(da.Origin), originPriority(db.Origin)
	if pa != pb {
		return pa < pb
	}
	if da.DeclName != db.DeclName {
		return da.DeclName < db.DeclName
	}
	if da.Module != db.Module {
		return da.Module < db.Module
	}
	if da.SourcePath != db.SourcePath {
		return da.SourcePath < db.SourcePath
	}
	if da.SourceSHA256 != db.SourceSHA256 {
		return da.SourceSHA256 < db.SourceSHA256
	}
	return a.docID < b.docID
}

// siftDownWorst maintains a min-heap where heap[0] is the worst candidate
// (least preferred according to scoredDocBetter) among the current top-K.
func siftDownWorst(docs []DocRecord, h []scoredDoc, i int) {
	n := len(h)
	for {
		left := 2*i + 1
		if left >= n {
			return
		}
		worst := left
		if right := left + 1; right < n && scoredDocBetter(docs, h[left], h[right]) {
			worst = right
		}
		if !scoredDocBetter(docs, h[i], h[worst]) {
			return
		}
		h[i], h[worst] = h[worst], h[i]
		i = worst
	}
}

func siftUpWorst(docs []DocRecord, h []scoredDoc, i int) {
	for i > 0 {
		parent := (i - 1) / 2
		if !scoredDocBetter(docs, h[parent], h[i]) {
			return
		}
		h[parent], h[i] = h[i], h[parent]
		i = parent
	}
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
		TermLists:     make(map[string]termList),
		TermIDF:       make(map[string]float64),
		ConstLists:    make(map[string]*EF),
		ConstIDF:      make(map[string]float64),
	}

	terms := make(map[string][]uint32)
	constants := make(map[string][]uint32)
	var docConsts [][]string
	totalLen := 0
	addPostings := func(docID uint32, tokens, consts []string) {
		docConsts = append(docConsts, consts)

		tf := termFreqs(tokens)
		for term, count := range tf {
			terms[term] = append(terms[term], docID)
			l := idx.TermLists[term]
			l.TF = append(l.TF, count)
			idx.TermLists[term] = l
		}
		for _, c := range consts {
			constants[c] = append(constants[c], docID)
		}
	}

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
		addPostings(docID, tokens, consts)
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
		addPostings(docID, tokens, leanConsts)
	}

	n := float64(len(idx.Docs))
	if n > 0 {
		idx.AvgDocLen = float64(totalLen) / n
	} else {
		idx.AvgDocLen = 1.0
	}

	// Precompute BM25 IDF and constant IDF weights.
	compress := func(ids []uint32) *EF {
		e, err := encodeEF(ids, uint32(len(idx.Docs)))
		if err != nil {
			// Internal invariant: addPostings emits unique IDs in document order.
			panic(err)
		}
		return e
	}
	for term, plist := range terms {
		l := idx.TermLists[term]
		l.IDs = compress(plist)
		idx.TermLists[term] = l
		df := float64(len(plist))
		idx.TermIDF[term] = math.Log((n-df+0.5)/(df+0.5) + 1.0)
	}
	for c, plist := range constants {
		idx.ConstLists[c] = compress(plist)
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
	idx.buildBlocks(defaultBlockWidth)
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
	if buf.Len() > maxIndexFileBytes {
		return fmt.Errorf("encoded index exceeds %d bytes", maxIndexFileBytes)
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
		return nil, fmt.Errorf("unsupported index format version %d (want %d), rebuild with --build-index", idx.FormatVersion, indexFormatVersion)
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
	if len(idx.TermLists) != len(idx.TermIDF) || len(idx.ConstLists) != len(idx.ConstIDF) {
		return fmt.Errorf("missing posting lists")
	}
	for term, l := range idx.TermLists {
		if err := l.IDs.validate(nDocs); err != nil {
			return fmt.Errorf("term %q: %w", term, err)
		}
		if _, ok := idx.TermIDF[term]; !ok || len(l.TF) == 0 || len(l.TF) != l.IDs.N {
			return fmt.Errorf("invalid term list %q", term)
		}
		for _, tf := range l.TF {
			if tf == 0 {
				return fmt.Errorf("zero TF for %q", term)
			}
		}
	}
	for c, l := range idx.ConstLists {
		if err := l.validate(nDocs); err != nil {
			return fmt.Errorf("constant %q: %w", c, err)
		}
		if v, ok := idx.ConstIDF[c]; !ok || !isFiniteNonNeg(v) || l.N == 0 {
			return fmt.Errorf("invalid constant %q", c)
		}
	}
	return idx.validateBlocks()
}

// SearchQuery configures one premise/template search request.
type SearchQuery struct {
	ScanMode                    string
	ID                          string
	Query                       string
	Toolchain                   string
	TopK                        int
	TokenBudget                 int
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
	if req.TokenBudget < 0 {
		return nil, fmt.Errorf("token budget must be non-negative")
	}
	if req.ScanMode != "" && req.ScanMode != "linear" && req.ScanMode != "bmw" {
		return nil, fmt.Errorf("invalid scan mode %q", req.ScanMode)
	}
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

	req.TopK, req.Toolchain, req.BM25Weight, req.JaccardWeight, req.SublemmaBoost = topK, canonicalTC, bm25W, jaccardW, subBoost
	r := ranking{idx: idx, SearchQuery: req, heap: make([]scoredDoc, 0, min(topK, len(idx.Docs), 1024))}
	for _, c := range qConsts {
		r.mass += idx.ConstIDF[c]
	}
	if req.ScanMode == "linear" || !idx.hasBlocks() {
		r.linear(sortedQTerms, qConsts)
	} else {
		r.bmw(sortedQTerms, qConsts)
	}
	topHeap := r.heap
	// Deterministic final order: score desc, origin priority asc, decl_name asc,
	// module asc, source_path asc, source_sha256 asc, docID asc.
	sort.Slice(topHeap, func(i, j int) bool {
		return scoredDocBetter(idx.Docs, topHeap[i], topHeap[j])
	})

	hits := make([]SearchHit, len(topHeap))
	for i, w := range topHeap {
		doc := &idx.Docs[w.docID]
		crossTC := doc.Origin == originSublemmaLemma && doc.LeanToolchain != canonicalTC
		hits[i] = SearchHit{
			Rank:           i + 1,
			DeclName:       doc.DeclName,
			DeclKind:       doc.DeclKind,
			Module:         doc.Module,
			Origin:         doc.Origin,
			LeanToolchain:  doc.LeanToolchain,
			CrossToolchain: crossTC,
			Score:          w.score,
			BM25Score:      math.Round(w.rawBM25*1e6) / 1e6,
			JaccardScore:   math.Round(w.jaccard*1e6) / 1e6,
			TypeSignature:  doc.TypeSignature,
			SourcePath:     doc.SourcePath,
			SourceSHA256:   doc.SourceSHA256,
			ProblemID:      doc.ProblemID,
			docID:          w.docID,
		}
	}

	if req.TokenBudget > 0 {
		hits = idx.packHits(hits, sortedQTerms, qConsts, req.TokenBudget)
	}
	return hits, nil
}

type ranking struct {
	SearchQuery
	idx           *Index
	mass, maxBM25 float64
	heap          []scoredDoc
}

func (r *ranking) eligible(id uint32) bool {
	doc := &r.idx.Docs[id]
	return (doc.ProblemID == "" || !r.ExcludeProblemIDs[doc.ProblemID]) &&
		(doc.SourceSHA256 == "" || !r.ExcludeSHA256s[doc.SourceSHA256]) &&
		passesToolchainFilter(doc, r.Toolchain, r.AllowCrossToolchainSublemma)
}

func (r *ranking) linear(sortedQTerms, qConsts []string) {
	idx := r.idx
	// Accumulate BM25 scores and IDF-weighted Jaccard intersections using
	// pooled flat arrays (zero per-query map hashing) in sorted term order
	// for deterministic IEEE-754 sums.
	sc := idx.acquireScratch(len(idx.Docs))

	bm25Scores := sc.bm25
	constInter := sc.inter
	seen := sc.seen
	gen := sc.gen
	touched := sc.touched

	avgDL := idx.AvgDocLen
	if avgDL <= 0 {
		avgDL = 1.0
	}
	invAvgDL := bm25B / avgDL
	for _, term := range sortedQTerms {
		plist := idx.TermLists[term]
		if plist.IDs == nil {
			continue
		}
		idf := idx.TermIDF[term]
		idfScale := idf * (bm25K1 + 1.0)
		plist.IDs.scan(func(i int, docID uint32) {
			if seen[docID] != gen {
				seen[docID] = gen
				touched = append(touched, docID)
			}
			bm25Scores[docID] += idx.contribution(Posting{docID, plist.TF[i]}, idfScale, invAvgDL)
		})
	}

	for _, c := range qConsts {
		w, ok := idx.ConstIDF[c]
		if !ok {
			continue
		}

		ids := idx.ConstLists[c]
		ids.scan(func(_ int, docID uint32) {
			if seen[docID] != gen {
				seen[docID] = gen
				touched = append(touched, docID)
			}
			constInter[docID] += w
		})
	}
	sc.touched = touched

	for _, id := range touched {
		if r.eligible(id) {
			sc.eligible = append(sc.eligible, id)
			r.maxBM25 = max(r.maxBM25, bm25Scores[id])
		}
	}
	for _, id := range sc.eligible {
		r.offer(id, bm25Scores[id], constInter[id])
	}
	idx.releaseScratch(sc)
}

func (r *ranking) offer(docID uint32, rawBM25, inter float64) {
	doc := &r.idx.Docs[docID]
	var normBM25 float64
	if rawBM25 > 0 && r.maxBM25 > 0 {
		normBM25 = rawBM25 / r.maxBM25
	}
	var jaccard float64
	if inter > 0 {
		union := r.mass + doc.ConstWeightSum - inter
		if union > 0 {
			jaccard = inter / union
		}
	}
	boost := 1.0
	if doc.Origin == originSublemmaLemma {
		boost = r.SublemmaBoost
	}
	combined := (r.BM25Weight*normBM25 + r.JaccardWeight*jaccard) * boost
	if combined <= 0 {
		return
	}
	cand := scoredDoc{
		docID:   docID,
		score:   math.Round(combined*1e6) / 1e6,
		rawBM25: rawBM25,
		jaccard: jaccard,
	}
	if len(r.heap) < r.TopK {
		r.heap = append(r.heap, cand)
		siftUpWorst(r.idx.Docs, r.heap, len(r.heap)-1)
	} else if scoredDocBetter(r.idx.Docs, cand, r.heap[0]) {
		r.heap[0] = cand
		siftDownWorst(r.idx.Docs, r.heap, 0)
	}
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
