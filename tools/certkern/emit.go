package certkern

// Standalone `PEqualNP.Defs`-only Lean emitter for 13-edge C4-free search
// certificates.
//
// The fixed kernel (all proofs, all computable defs) is a template extracted
// at run time from any merged exemplar certificate (`MakeTemplate`), with
// every per-graph region replaced by a {{KEY}} marker.  The template
// extracted from L_meta_136408, L_meta_136410, and L_meta_136400 is
// byte-identical, so the kernel is graph-independent.  The per-graph payload
// (row data, tables, hint lists, zk theorems, table/proof assembly, formula)
// is rendered from a Spec.

import (
	"errors"
	"fmt"
	"math/big"
	"regexp"
	"sort"
	"strconv"
	"strings"

	"github.com/1-13rm0d/sublemma/tools/internal/leanlex"
)

// MaxEmitBytes is the size limit for an emitted file.
const MaxEmitBytes = 512 << 10

// MsSpec is one cvT entry: t and its (H mask, ph) partition.
type MsSpec struct {
	T int        `json:"t"`
	M []MaskSpec `json:"M"`
}

// MaskSpec is one H mask of an `mFull` partition.
type MaskSpec struct {
	H  *big.Int `json:"H"`
	Ph int      `json:"ph"`
}

// Chunk is one r-table chunk `r<Level>_<Idx>`, checked by one zk theorem.
type Chunk struct {
	Level int   `json:"level"`
	Idx   int   `json:"idx"`
	Rows  []Row `json:"rows"`
}

// Name is the Lean name of the chunk.
func (c Chunk) Name() string { return fmt.Sprintf("r%d_%d", c.Level, c.Idx) }

// Special is a row proved by its own hint list q<Z> and a cvT split.
type Special struct {
	Z  int64    `json:"Z"`
	L  int      `json:"L"`
	Q  []Pair   `json:"Q"`
	TT [][]int  `json:"tt"`
	Ms []MsSpec `json:"Ms"`
}

// Spec is the complete per-graph payload of a certificate.
type Spec struct {
	Unit     string    `json:"unit"`  // e.g. L_meta_136408
	Edges    [][2]int  `json:"edges"` // 13 edges, in formula order
	Free     []int     `json:"free"`  // 64 free rows (x parts)
	Chunks   []Chunk   `json:"chunks"`
	Specials []Special `json:"specials"`
	SlQ      []Pair    `json:"slQ"`
	RootK    int       `json:"rootK"` // proves Imp [] 0 (RootK+1)
	RootTT   [][]int   `json:"rootTT"`
	RootMs   []MsSpec  `json:"rootMs"`
}

// EmitOpts controls literal formatting.
type EmitOpts struct {
	// HexDigits: integer literals in zk theorems with more than this many
	// decimal digits are written in hex (0 = never; exemplar-compatible).
	HexDigits int
}

// DefaultEmit writes H masks with more than 20 decimal digits in hex.
var DefaultEmit = EmitOpts{HexDigits: 20}

// ---------------------------------------------------------------- template

var (
	reIdent       = regexp.MustCompile(`^[A-Za-z_][A-Za-z0-9_]{0,127}$`)
	reUnit        = regexp.MustCompile(`(?m)^namespace PEqualNP\.Outside\.(\w+)$`)
	reFormula     = regexp.MustCompile(`(?m)^def f \(x : Fin 10 → Bool\) : Bool := (.*)$`)
	reChunk       = regexp.MustCompile(`^def r(\d+)_(\d+) : `)
	reChunkNm     = regexp.MustCompile(`^r([0-9]+)_([0-9]+)$`)
	reTabLine     = regexp.MustCompile(`^(def r\d+_\d+|def q\d+|abbrev T\d+) : `)
	reTableHeader = regexp.MustCompile(`^abbrev T[1-9][0-9]* : List \(ℕ × ℕ\) := `)
	reZkLine      = regexp.MustCompile(`^theorem zk\d+ : `)
	reTProof      = regexp.MustCompile(`^lemma (t\d+|rw\d+|hQ) : ∀ e ∈ `)
	reEdge        = regexp.MustCompile(`\(x (\d+) && x (\d+)\)`)
	valueKeys     = []string{"NN", "AA", "HX", "HY", "segsX", "segsY", "rawP", "TG", "EF", "slQ"}
	blockKeys     = []string{"TABLES", "ZKS", "TPROOFS", "IROOT"}
)

const setOpts = "set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n"

// MakeTemplate turns an exemplar certificate into the graph-independent kernel.
func MakeTemplate(src string) (string, error) {
	if strings.Contains(src, "{{") {
		return "", errors.New("exemplar already contains a {{ marker")
	}
	um := reUnit.FindStringSubmatch(src)
	fm := reFormula.FindStringSubmatch(src)
	if um == nil || fm == nil {
		return "", errors.New("exemplar has no `namespace PEqualNP.Outside.<Unit>` / `def f` line")
	}
	reU := regexp.MustCompile(`\b` + regexp.QuoteMeta(um[1]) + `\b`)
	s := reU.ReplaceAllLiteralString(src, "{{UNIT}}")
	s = strings.ReplaceAll(s, fm[1], "{{FORMULA}}")
	lines := strings.Split(s, "\n")
	var out []string
	seen := map[string]int{}
	for i := 0; i < len(lines); i++ {
		ln := lines[i]
		replaced := false
		for _, k := range valueKeys {
			if strings.HasPrefix(ln, "def "+k+" : ") {
				j := strings.Index(ln, " := ")
				if j < 0 {
					return "", fmt.Errorf("line %d: def %s has no `:=`", i+1, k)
				}
				out = append(out, ln[:j+4]+"{{"+k+"}}")
				seen[k]++
				replaced = true
			}
		}
		if replaced {
			continue
		}
		switch {
		case reChunk.MatchString(ln) && seen["TABLES"] == 0:
			for i < len(lines) && reTabLine.MatchString(lines[i]) {
				i++
			}
			i--
			if !strings.HasPrefix(lines[i], "abbrev T1 : ") {
				return "", fmt.Errorf("table block does not end with T1 (line %d)", i+1)
			}
			out = append(out, "{{TABLES}}")
			seen["TABLES"]++
		case ln == "set_option maxRecDepth 100000 in" && i+2 < len(lines) && strings.HasPrefix(lines[i+2], "theorem zk0 : "):
			for i+2 < len(lines) && lines[i] == "set_option maxRecDepth 100000 in" && lines[i+1] == "set_option maxHeartbeats 0 in" && reZkLine.MatchString(lines[i+2]) {
				i += 3
			}
			i--
			out = append(out, "{{ZKS}}")
			seen["ZKS"]++
		case reTProof.MatchString(ln):
			for i < len(lines) && reTProof.MatchString(lines[i]) {
				i++
			}
			i--
			out = append(out, "{{TPROOFS}}")
			seen["TPROOFS"]++
		case strings.HasPrefix(ln, "lemma iroot : Imp [] 0 17 := "):
			out = append(out, "{{IROOT}}")
			seen["IROOT"]++
		default:
			out = append(out, ln)
		}
	}
	for _, k := range append(append([]string{}, valueKeys...), blockKeys...) {
		if seen[k] != 1 {
			return "", fmt.Errorf("template marker %s seen %d times (want 1)", k, seen[k])
		}
	}
	return strings.Join(out, "\n"), nil
}

// checkTemplate verifies every marker is present and no unknown marker is.
func checkTemplate(tmpl string) error {
	rest := tmpl
	for _, k := range append(append([]string{"UNIT", "FORMULA"}, valueKeys...), blockKeys...) {
		m := "{{" + k + "}}"
		if !strings.Contains(rest, m) {
			return fmt.Errorf("template lacks marker %s", m)
		}
		rest = strings.ReplaceAll(rest, m, "")
	}
	if strings.Contains(rest, "{{") {
		return errors.New("template contains an unknown {{ marker")
	}
	return nil
}

// ---------------------------------------------------------------- validation

// ValidateSpec checks a (possibly untrusted) payload before rendering, so
// every emitted literal is well-formed and every identifier is safe.
func ValidateSpec(sp *Spec) error {
	if sp == nil {
		return errors.New("nil spec")
	}
	if !reIdent.MatchString(sp.Unit) {
		return fmt.Errorf("unit %q is not a Lean identifier", sp.Unit)
	}
	if len(sp.Edges) != 13 {
		return fmt.Errorf("the kernel template needs 13 edges, got %d", len(sp.Edges))
	}
	if err := ValidateEdges(sp.Edges); err != nil {
		return err
	}
	if err := ValidateFree(ParseGraph(sp.Edges), sp.Free); err != nil {
		return err
	}
	if sp.RootK != RootBound-1 {
		return fmt.Errorf("kernel template is fixed to Imp [] 0 %d (rootK=%d), got %d", RootBound, RootBound-1, sp.RootK)
	}
	if len(sp.Chunks) == 0 || len(sp.Chunks) > 4096 {
		return fmt.Errorf("need 1..4096 chunks, got %d", len(sp.Chunks))
	}
	names := map[string]bool{}
	hasL1 := false
	for _, c := range sp.Chunks {
		if c.Level < 1 || c.Level > 10 || c.Idx < 0 || c.Idx > 1<<20 {
			return fmt.Errorf("chunk level %d / idx %d out of range", c.Level, c.Idx)
		}
		if names[c.Name()] {
			return fmt.Errorf("duplicate chunk %s", c.Name())
		}
		names[c.Name()] = true
		hasL1 = hasL1 || c.Level == 1
		if len(c.Rows) > 1<<16 {
			return fmt.Errorf("chunk %s has %d rows > 65536", c.Name(), len(c.Rows))
		}
		for _, r := range c.Rows {
			if !ValidZ(r.E.Z) || r.E.L < 0 || r.E.L > MaxBound || len(r.Hints) > maxHintsPerRow {
				return fmt.Errorf("chunk %s: invalid row (%d, %d)", c.Name(), r.E.Z, r.E.L)
			}
			for _, h := range r.Hints {
				if !ValidZ(h) {
					return fmt.Errorf("chunk %s: invalid hint %d", c.Name(), h)
				}
			}
		}
	}
	if !hasL1 {
		return errors.New("chunks must include level 1 (the template's table chain ends with T1)")
	}
	if len(sp.Specials) > 64 {
		return fmt.Errorf("%d specials > 64", len(sp.Specials))
	}
	seenZ := map[int64]bool{}
	for _, s := range sp.Specials {
		if !ValidZ(s.Z) || s.Z == 0 || s.L < 1 || s.L > MaxBound {
			return fmt.Errorf("special (%d, %d) out of range", s.Z, s.L)
		}
		if seenZ[s.Z] {
			return fmt.Errorf("duplicate special Z=%d", s.Z)
		}
		seenZ[s.Z] = true
		if err := validPairs(s.Q, fmt.Sprintf("q%d", s.Z)); err != nil {
			return err
		}
		if err := validTT(s.TT, s.L-1); err != nil {
			return fmt.Errorf("special %d: %v", s.Z, err)
		}
		if err := validMs(s.Ms, s.L-1, 214); err != nil {
			return fmt.Errorf("special %d: %v", s.Z, err)
		}
	}
	if err := validPairs(sp.SlQ, "slQ"); err != nil {
		return err
	}
	if err := validTT(sp.RootTT, sp.RootK); err != nil {
		return fmt.Errorf("root: %v", err)
	}
	if err := validMs(sp.RootMs, sp.RootK, 214); err != nil {
		return fmt.Errorf("root: %v", err)
	}
	if len(sp.RootTT)+len(sp.RootMs) == 0 {
		return errors.New("root has no tt groups and no Ms splits")
	}
	return nil
}

// ---------------------------------------------------------------- rendering

func (o EmitOpts) num(x *big.Int) string {
	s := x.String()
	if o.HexDigits > 0 && len(s) > o.HexDigits {
		return "0x" + x.Text(16)
	}
	return s
}

func hexLit(x *big.Int) string { return "0x" + x.Text(16) }

func joinInts(xs []int) string {
	s := make([]string, len(xs))
	for i, x := range xs {
		s[i] = strconv.Itoa(x)
	}
	return "[" + strings.Join(s, ", ") + "]"
}

func pairsLit(P []Pair) string {
	s := make([]string, len(P))
	for i, p := range P {
		s[i] = fmt.Sprintf("(%d, %d)", p.Z, p.L)
	}
	return "[" + strings.Join(s, ", ") + "]"
}

func rowsLit(R []Row) string {
	s := make([]string, len(R))
	for i, r := range R {
		h := make([]string, len(r.Hints))
		for j, x := range r.Hints {
			h[j] = strconv.FormatInt(x, 10)
		}
		s[i] = fmt.Sprintf("((%d, %d), [%s])", r.E.Z, r.E.L, strings.Join(h, ", "))
	}
	return "[" + strings.Join(s, ", ") + "]"
}

func (o EmitOpts) msLit(Ms []MsSpec) string {
	s := make([]string, len(Ms))
	for i, m := range Ms {
		ps := make([]string, len(m.M))
		for j, x := range m.M {
			ps[j] = fmt.Sprintf("(%s, %d)", o.num(x.H), x.Ph)
		}
		s[i] = fmt.Sprintf("(%d, [%s])", m.T, strings.Join(ps, ", "))
	}
	return "[" + strings.Join(s, ", ") + "]"
}

func ttLit(tt [][]int) string {
	s := make([]string, len(tt))
	for i, t := range tt {
		s[i] = joinInts(t)
	}
	return "[" + strings.Join(s, ", ") + "]"
}

// nest renders right-nested chains `(a op (b op base))` iteratively.
func nest(items []string, op, base string) string {
	acc := base
	for i := len(items) - 1; i >= 0; i-- {
		acc = "(" + items[i] + op + acc + ")"
	}
	return acc
}

// wrap2 renders `(f a (f b base))` iteratively.
func wrap2(f string, items []string, base string) string {
	acc := base
	for i := len(items) - 1; i >= 0; i-- {
		acc = "(" + f + " " + items[i] + " " + acc + ")"
	}
	return acc
}

func fcList(items []string) string { return wrap2("fc0", items, "fn0") }

// Formula is the `f` body for an edge list.
func Formula(edges [][2]int) string {
	s := make([]string, len(edges))
	for i, e := range edges {
		s[i] = fmt.Sprintf("(x %d && x %d)", e[0], e[1])
	}
	return strings.Join(s, " || ")
}

func efLit(edges [][2]int) string {
	acc := ""
	for i, e := range edges {
		t := fmt.Sprintf("(rawP.getD %d 0 &&& rawP.getD %d 0)", e[0], e[1])
		if i == 0 {
			acc = t
		} else {
			acc = "(" + acc + " ||| " + t + ")"
		}
	}
	return acc
}

func segsLit(S []Seg) string {
	s := make([]string, len(S))
	for i, x := range S {
		s[i] = fmt.Sprintf("(%d, %d)", x.A, x.B)
	}
	return "[" + strings.Join(s, ", ") + "]"
}

// levels returns the distinct chunk levels, deepest first.
func (sp *Spec) levels() []int {
	m := map[int]bool{}
	for _, c := range sp.Chunks {
		m[c.Level] = true
	}
	var ls []int
	for l := range m {
		ls = append(ls, l)
	}
	sort.Sort(sort.Reverse(sort.IntSlice(ls)))
	return ls
}

// Emit renders the complete single-file certificate.  The output is not
// size-checked here; run CheckEmitted on it.
func Emit(tmpl string, sp *Spec, o EmitOpts) (string, error) {
	if err := checkTemplate(tmpl); err != nil {
		return "", err
	}
	if err := ValidateSpec(sp); err != nil {
		return "", err
	}
	if o.HexDigits < 0 {
		return "", fmt.Errorf("hex digits must be >= 0, got %d", o.HexDigits)
	}
	d := BuildRows(ParseGraph(sp.Edges), sp.Free)
	val := map[string]string{
		"NN": strconv.Itoa(int(d.NN)), "AA": hexLit(d.AA), "HX": hexLit(d.HX), "HY": hexLit(d.HY), "TG": hexLit(d.TG),
		"segsX": segsLit(d.SegsX), "segsY": segsLit(d.SegsY), "EF": efLit(sp.Edges), "slQ": pairsLit(sp.SlQ),
	}
	rp := make([]string, len(d.RawP))
	for i, w := range d.RawP {
		rp[i] = hexLit(w)
	}
	val["rawP"] = "[" + strings.Join(rp, ", ") + "]"

	chunks := append([]Chunk{}, sp.Chunks...)
	sort.SliceStable(chunks, func(a, b int) bool {
		x, y := chunks[a], chunks[b]
		if x.Level != y.Level {
			return x.Level > y.Level
		}
		return x.Idx < y.Idx
	})
	var tab, zks, prf []string
	zk := 0
	newZk := func(expr string, want bool) string {
		n := fmt.Sprintf("zk%d", zk)
		zk++
		zks = append(zks, fmt.Sprintf("%stheorem %s : %s = %v := by decide +kernel", setOpts, n, expr, want))
		return n
	}
	prevT, prevP := "ac0", "ai0"
	for _, L := range sp.levels() {
		var items, pitems []string
		for _, c := range chunks {
			if c.Level != L {
				continue
			}
			tab = append(tab, fmt.Sprintf("def %s : List ((ℕ × ℕ) × List ℕ) := %s", c.Name(), rowsLit(c.Rows)))
			items = append(items, c.Name()+".map Prod.fst")
			n := newZk(fmt.Sprintf("%s.all (okU topC %s)", c.Name(), prevT), true)
			pitems = append(pitems, fmt.Sprintf("(okAllP topC_ok %s %s)", n, prevP))
		}
		if L == 1 {
			for _, s := range sp.Specials {
				q := fmt.Sprintf("q%d", s.Z)
				tab = append(tab, fmt.Sprintf("def %s : List (ℕ × ℕ) := %s", q, pairsLit(s.Q)))
				items = append(items, fmt.Sprintf("[(%d, %d)]", s.Z, s.L))
				K := s.L - 1
				zs := newZk(fmt.Sprintf("subT %s %s", prevT, q), true)
				zc := newZk(fmt.Sprintf("(pOk %d %s && Nat.ble %d 16 && cvT %d %s %s)", s.Z, q, s.L, s.L, o.msLit(s.Ms), ttLit(s.TT)), true)
				var tts, mss []string
				for _, ts := range s.TT {
					tts = append(tts, newZk(fmt.Sprintf("chkT topC [] %s (1, 0) %d %d %s FF 1", q, s.Z, K, joinInts(ts)), false))
				}
				for _, m := range s.Ms {
					var ms []string
					for _, x := range m.M {
						ms = append(ms, newZk(fmt.Sprintf("chkG topC [] %s (1, 0) %d %d %d %s %d", q, s.Z, K, m.T, o.num(x.H), x.Ph), false))
					}
					mss = append(mss, fcList(ms))
				}
				rw := fmt.Sprintf("rw%d", s.Z)
				prf = append(prf, fmt.Sprintf("lemma %s : ∀ e ∈ [(%d, %d)], Imp [] e.1 e.2 := rowS (subT_ok %s %s) %s %s %s", rw, s.Z, s.L, zs, prevP, zc, fcList(tts), fcList(mss)))
				pitems = append(pitems, rw)
			}
		}
		T := fmt.Sprintf("T%d", L)
		tab = append(tab, fmt.Sprintf("abbrev %s : List (ℕ × ℕ) := %s", T, nest(items, " ++ ", prevT)))
		prf = append(prf, fmt.Sprintf("lemma t%d : ∀ e ∈ %s, Imp [] e.1 e.2 := %s", L, T, wrap2("apI", pitems, prevP)))
		prevT, prevP = T, fmt.Sprintf("t%d", L)
	}
	zq := newZk(fmt.Sprintf("subT %s slQ", prevT), true)
	prf = append(prf, fmt.Sprintf("lemma hQ : ∀ e ∈ slQ, Imp [] e.1 e.2 := subT_ok %s %s", zq, prevP))
	zl := newZk(fmt.Sprintf("laC gtypes slQ %d fbl %s %s", sp.RootK, o.msLit(sp.RootMs), ttLit(sp.RootTT)), true)
	var tts, mss []string
	for _, ts := range sp.RootTT {
		tts = append(tts, newZk(fmt.Sprintf("chkT topC [] slQ fbl 0 %d %s FF 1", sp.RootK, joinInts(ts)), false))
	}
	for _, m := range sp.RootMs {
		var ms []string
		for _, x := range m.M {
			ms = append(ms, newZk(fmt.Sprintf("chkG topC [] slQ fbl 0 %d %d %s %d", sp.RootK, m.T, o.num(x.H), x.Ph), false))
		}
		mss = append(mss, fcList(ms))
	}
	val["IROOT"] = fmt.Sprintf("lemma iroot : Imp [] 0 17 := iroot_min (N := 16) fun L hL h0 => laS hQ %s %s %s hL (allT hL h0)", zl, fcList(tts), fcList(mss))
	val["TABLES"] = strings.Join(tab, "\n")
	val["ZKS"] = strings.Join(zks, "\n")
	val["TPROOFS"] = strings.Join(prf, "\n")
	val["UNIT"] = sp.Unit
	val["FORMULA"] = Formula(sp.Edges)
	pairs := make([]string, 0, 2*len(val))
	for k, v := range val {
		pairs = append(pairs, "{{"+k+"}}", v)
	}
	out := strings.NewReplacer(pairs...).Replace(tmpl)
	if i := strings.Index(out, "{{"); i >= 0 {
		return "", fmt.Errorf("unfilled marker near %.20q", out[i:])
	}
	return out, nil
}

// ---------------------------------------------------------------- extraction

// SpecFromCert recovers the payload Spec of a parsed exemplar certificate
// (src is the file text c was loaded from).
func SpecFromCert(c *Cert, src string) (*Spec, error) {
	if c == nil || c.K == nil {
		return nil, errors.New("nil certificate")
	}
	sp := &Spec{RootK: RootBound - 1}
	um := reUnit.FindStringSubmatch(src)
	fm := reFormula.FindStringSubmatch(src)
	if um == nil || fm == nil {
		return nil, errors.New("no `namespace PEqualNP.Outside.<Unit>` / `def f` line")
	}
	sp.Unit = um[1]
	for _, m := range reEdge.FindAllStringSubmatch(fm[1], -1) {
		a, err1 := strconv.Atoi(m[1])
		b, err2 := strconv.Atoi(m[2])
		if err1 != nil || err2 != nil {
			return nil, fmt.Errorf("bad formula edge %q", m[0])
		}
		sp.Edges = append(sp.Edges, [2]int{a, b})
	}
	if len(c.K.RawP) != 10 {
		return nil, fmt.Errorf("rawP has %d words, want 10", len(c.K.RawP))
	}
	sp.Free = c.FreeRows()
	for name, rows := range c.Rows {
		m := reChunkNm.FindStringSubmatch(name)
		if m == nil {
			return nil, fmt.Errorf("row table %q is not an r<level>_<idx> chunk", name)
		}
		l, err1 := strconv.Atoi(m[1])
		i, err2 := strconv.Atoi(m[2])
		if err1 != nil || err2 != nil {
			return nil, fmt.Errorf("chunk name %q", name)
		}
		sp.Chunks = append(sp.Chunks, Chunk{Level: l, Idx: i, Rows: rows})
	}
	sort.Slice(sp.Chunks, func(a, b int) bool {
		x, y := sp.Chunks[a], sp.Chunks[b]
		if x.Level != y.Level {
			return x.Level > y.Level
		}
		return x.Idx < y.Idx
	})
	toMs := func(s string) ([]MsSpec, error) {
		ms, err := msT(s)
		if err != nil {
			return nil, err
		}
		r := make([]MsSpec, 0, len(ms))
		for _, m := range ms {
			x := MsSpec{T: m.T}
			for _, p := range m.M {
				if !p[1].IsInt64() || p[1].Int64() > 1 {
					return nil, fmt.Errorf("Ms t=%d: ph %s not in {0,1}", m.T, p[1].String())
				}
				x.M = append(x.M, MaskSpec{H: new(big.Int).Set(p[0]), Ph: int(p[1].Int64())})
			}
			r = append(r, x)
		}
		return r, nil
	}
	roots := 0
	for _, z := range c.Zks {
		e := strings.TrimSpace(z.Expr)
		switch {
		case strings.HasPrefix(e, "(pOk "):
			if !strings.HasSuffix(e, ")") {
				return nil, fmt.Errorf("%s: unbalanced special", z.Name)
			}
			parts := strings.Split(e[1:len(e)-1], " && ")
			if len(parts) != 3 {
				return nil, fmt.Errorf("%s: special has %d conjuncts, want 3", z.Name, len(parts))
			}
			a0, a1, a2 := splitArgs(parts[0]), splitArgs(parts[1]), splitArgs(parts[2])
			if len(a0) != 3 || a0[0] != "pOk" || len(a1) != 3 || a1[0] != "Nat.ble" || len(a2) != 4 || a2[0] != "cvT" {
				return nil, fmt.Errorf("%s: special is not `pOk Z q && Nat.ble L 16 && cvT L Ms tt`", z.Name)
			}
			Z, err := strconv.ParseInt(a0[1], 10, 64)
			if err != nil {
				return nil, fmt.Errorf("%s: Z: %v", z.Name, err)
			}
			L, err := strconv.Atoi(a1[1])
			if err != nil {
				return nil, fmt.Errorf("%s: L: %v", z.Name, err)
			}
			ms, err := toMs(a2[2])
			if err != nil {
				return nil, fmt.Errorf("%s: %v", z.Name, err)
			}
			tt, err := ttL(a2[3])
			if err != nil {
				return nil, fmt.Errorf("%s: %v", z.Name, err)
			}
			Q, ok := c.Pairs[a0[2]]
			if !ok {
				return nil, fmt.Errorf("%s: unknown hint list %s", z.Name, a0[2])
			}
			sp.Specials = append(sp.Specials, Special{Z: Z, L: L, Q: Q, TT: tt, Ms: ms})
		case strings.HasPrefix(e, "laC "):
			a := splitArgs(e)
			if len(a) != 7 {
				return nil, fmt.Errorf("%s: laC has %d args, want 6", z.Name, len(a)-1)
			}
			k, err := strconv.Atoi(a[3])
			if err != nil {
				return nil, fmt.Errorf("%s: root K: %v", z.Name, err)
			}
			sp.RootK = k
			if sp.RootMs, err = toMs(a[5]); err != nil {
				return nil, fmt.Errorf("%s: %v", z.Name, err)
			}
			if sp.RootTT, err = ttL(a[6]); err != nil {
				return nil, fmt.Errorf("%s: %v", z.Name, err)
			}
			roots++
		}
	}
	if roots != 1 {
		return nil, fmt.Errorf("found %d laC root theorems, want 1", roots)
	}
	slq, ok := c.Pairs["slQ"]
	if !ok {
		return nil, errors.New("no slQ hint list")
	}
	sp.SlQ = slq
	return sp, ValidateSpec(sp)
}

// CheckEmitted enforces the file format rules on an emitted file:
// <= 512 KiB, imports only PEqualNP.Defs, no #print / sorry / axiom, every
// helper inside `namespace PEqualNP.Outside.<Unit>`.
func CheckEmitted(s string) error {
	if len(s) > MaxEmitBytes {
		return fmt.Errorf("emitted file is %d bytes > %d (512 KiB)", len(s), MaxEmitBytes)
	}
	lines := strings.Split(s, "\n")
	ns := ""
	start := -1
	end := -1
	for i, ln := range lines {
		if strings.HasPrefix(ln, "import ") && ln != "import PEqualNP.Defs" {
			return fmt.Errorf("line %d: foreign import %q", i+1, ln)
		}
		if strings.HasPrefix(ln, "namespace ") {
			if ns != "" || !strings.HasPrefix(ln, "namespace PEqualNP.Outside.") {
				return fmt.Errorf("line %d: unexpected %q", i+1, ln)
			}
			ns = strings.TrimPrefix(ln, "namespace ")
			start = i
		}
		if ns != "" && ln == "end "+ns {
			end = i
		}
	}
	if ns == "" || end < 0 {
		return errors.New("no namespace block")
	}
	for _, ln := range lines[end+1:] {
		t := strings.TrimSpace(ln)
		if t == "" || strings.HasPrefix(ln, "  ") || strings.HasPrefix(ln, "theorem "+ns+" : ") {
			continue
		}
		return fmt.Errorf("top-level content outside namespace: %.60q", ln)
	}
	// Emit needs the single PEqualNP.Defs import, table abbreviations, and
	// scoped resource options. Blank only the exact allowed import line(s)
	// before the namespace and normalize only the exact generated headers inside
	// the namespace, retaining all expressions and proofs for the strict shared
	// lint pass (with AllowImports: false).
	for i := 0; i < start; i++ {
		if lines[i] == "import PEqualNP.Defs" {
			lines[i] = ""
		}
	}
	for i := start + 1; i < end; i++ {
		if reTableHeader.MatchString(lines[i]) {
			lines[i] = "def" + strings.TrimPrefix(lines[i], "abbrev")
		}
		if i >= start+3 && reZkLine.MatchString(lines[i]) &&
			lines[i-2]+"\n"+lines[i-1]+"\n" == setOpts {
			clean := strings.TrimRight(leanlex.BlankComments(lines[i], leanlex.BlankOptions{
				MultilineStrings: true,
				FullCharLiterals: true,
			}), " \t\r")
			if strings.HasSuffix(clean, " := by decide +kernel") {
				lines[i-2], lines[i-1] = "", ""
			}
		}
	}
	s = strings.Join(lines, "\n")
	return leanlex.LintArtifact(s, leanlex.LintOptions{})
}
