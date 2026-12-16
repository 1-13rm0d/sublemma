package certkern

import (
	"bufio"
	"fmt"
	"math"
	"math/big"
	"os"
	"regexp"
	"strings"

	"github.com/1-13rm0d/sublemma/tools/internal/leanlex"
)

// Val is a parsed Lean literal: a number, a list, or a tuple.
type Val struct {
	Num   N
	List  []Val
	Tuple []Val
	Kind  byte // 'n', 'l', 't'
}

const (
	maxParseDepth   = 64
	maxTableDepth   = 64
	maxTableEntries = 100000
)

type lexer struct {
	s     string
	i     int
	depth int
}

func (lx *lexer) ws() {
	for lx.i < len(lx.s) && (lx.s[lx.i] == ' ' || lx.s[lx.i] == '\n' || lx.s[lx.i] == '\t') {
		lx.i++
	}
}

func (lx *lexer) val() (Val, error) {
	if lx.depth > maxParseDepth {
		return Val{}, fmt.Errorf("literal nesting depth exceeds %d", maxParseDepth)
	}
	lx.depth++
	defer func() { lx.depth-- }()
	lx.ws()
	if lx.i >= len(lx.s) {
		return Val{}, fmt.Errorf("eof")
	}
	switch c := lx.s[lx.i]; {
	case c == '[':
		lx.i++
		v := Val{Kind: 'l'}
		lx.ws()
		if lx.i >= len(lx.s) {
			return v, fmt.Errorf("eof in list")
		}
		if lx.s[lx.i] == ']' {
			lx.i++
			return v, nil
		}
		for {
			e, err := lx.val()
			if err != nil {
				return v, err
			}
			v.List = append(v.List, e)
			lx.ws()
			if lx.i >= len(lx.s) {
				return v, fmt.Errorf("eof in list")
			}
			if lx.s[lx.i] == ',' {
				lx.i++
				continue
			}
			if lx.s[lx.i] == ']' {
				lx.i++
				return v, nil
			}
			return v, fmt.Errorf("bad list at %d: %q", lx.i, lx.s[lx.i:min(len(lx.s), lx.i+20)])
		}
	case c == '(':
		lx.i++
		v := Val{Kind: 't'}
		for {
			e, err := lx.val()
			if err != nil {
				return v, err
			}
			v.Tuple = append(v.Tuple, e)
			lx.ws()
			if lx.i >= len(lx.s) {
				return v, fmt.Errorf("eof in tuple")
			}
			if lx.s[lx.i] == ',' {
				lx.i++
				continue
			}
			if lx.s[lx.i] == ')' {
				lx.i++
				if len(v.Tuple) == 1 {
					return v.Tuple[0], nil
				}
				return v, nil
			}
			return v, fmt.Errorf("bad tuple at %d", lx.i)
		}
	case c >= '0' && c <= '9':
		j := lx.i
		for j < len(lx.s) && (isAlnum(lx.s[j])) {
			j++
		}
		tok := lx.s[lx.i:j]
		lx.i = j
		n, ok := parseLeanNat(tok)
		if !ok {
			return Val{}, fmt.Errorf("bad number %q", tok)
		}
		return Val{Kind: 'n', Num: n}, nil
	case strings.HasPrefix(lx.s[lx.i:], "true"):
		lx.i += 4
		return Val{Kind: 'n', Num: big.NewInt(1)}, nil
	case strings.HasPrefix(lx.s[lx.i:], "false"):
		lx.i += 5
		return Val{Kind: 'n', Num: big.NewInt(0)}, nil
	default:
		return Val{}, fmt.Errorf("unexpected %q at %d", c, lx.i)
	}
}

func parseLeanNat(tok string) (N, bool) {
	if len(tok) == 0 {
		return nil, false
	}
	base := 10
	digits := tok
	if len(tok) >= 2 && tok[0] == '0' {
		switch tok[1] {
		case 'x', 'X':
			base, digits = 16, tok[2:]
		case 'b', 'B':
			base, digits = 2, tok[2:]
		case 'o', 'O':
			base, digits = 8, tok[2:]
		}
	}
	if len(digits) == 0 || digits[0] == '+' || digits[0] == '-' {
		return nil, false
	}
	n, ok := new(big.Int).SetString(digits, base)
	if !ok || n.Sign() < 0 {
		return nil, false
	}
	return n, true
}

func isAlnum(c byte) bool {
	return c >= '0' && c <= '9' || c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z' || c == '_'
}

// ParseVal parses one literal.
func ParseVal(s string) (Val, error) {
	lx := &lexer{s: s}
	v, err := lx.val()
	if err != nil {
		return v, err
	}
	lx.ws()
	if lx.i != len(lx.s) {
		return v, fmt.Errorf("trailing %q", lx.s[lx.i:min(len(lx.s), lx.i+30)])
	}
	return v, nil
}

func (v Val) asNum() (N, error) {
	if v.Kind != 'n' || v.Num == nil {
		return nil, fmt.Errorf("expected number, got kind %q", v.Kind)
	}
	return v.Num, nil
}

func (v Val) asI64() (int64, error) {
	n, err := v.asNum()
	if err != nil {
		return 0, err
	}
	if !n.IsInt64() {
		return 0, fmt.Errorf("number %s overflows int64", n.String())
	}
	return n.Int64(), nil
}

func (v Val) asNonNegInt() (int, error) {
	n, err := v.asNum()
	if err != nil {
		return 0, err
	}
	if n.Sign() < 0 || !n.IsInt64() || n.Int64() > int64(math.MaxInt) {
		return 0, fmt.Errorf("number %s out of non-negative int range", n.String())
	}
	return int(n.Int64()), nil
}

func (v Val) asPair() (Pair, error) {
	if v.Kind != 't' || len(v.Tuple) != 2 {
		return Pair{}, fmt.Errorf("expected 2-tuple, got kind %q len %d", v.Kind, len(v.Tuple))
	}
	a, err := v.Tuple[0].asI64()
	if err != nil {
		return Pair{}, fmt.Errorf("tuple[0]: %w", err)
	}
	b, err := v.Tuple[1].asNonNegInt()
	if err != nil {
		return Pair{}, fmt.Errorf("tuple[1]: %w", err)
	}
	return Pair{a, b}, nil
}

func toPairs(v Val) ([]Pair, error) {
	if v.Kind != 'l' {
		return nil, fmt.Errorf("expected list of pairs, got kind %q", v.Kind)
	}
	r := make([]Pair, len(v.List))
	for i, e := range v.List {
		p, err := e.asPair()
		if err != nil {
			return nil, fmt.Errorf("pair[%d]: %w", i, err)
		}
		r[i] = p
	}
	return r, nil
}

func toRows(v Val) ([]Row, error) {
	if v.Kind != 'l' {
		return nil, fmt.Errorf("expected list of rows, got kind %q", v.Kind)
	}
	r := make([]Row, len(v.List))
	for i, e := range v.List {
		if e.Kind != 't' || len(e.Tuple) != 2 {
			return nil, fmt.Errorf("row[%d]: expected 2-tuple, got kind %q len %d", i, e.Kind, len(e.Tuple))
		}
		p, err := e.Tuple[0].asPair()
		if err != nil {
			return nil, fmt.Errorf("row[%d].pair: %w", i, err)
		}
		if e.Tuple[1].Kind != 'l' {
			return nil, fmt.Errorf("row[%d].hints: expected list, got kind %q", i, e.Tuple[1].Kind)
		}
		var hs []int64
		for j, h := range e.Tuple[1].List {
			hv, err := h.asI64()
			if err != nil {
				return nil, fmt.Errorf("row[%d].hints[%d]: %w", i, j, err)
			}
			hs = append(hs, hv)
		}
		r[i] = Row{p, hs}
	}
	return r, nil
}

func toSegs(v Val, maxN uint) ([]Seg, error) {
	if v.Kind != 'l' {
		return nil, fmt.Errorf("expected list of segments, got kind %q", v.Kind)
	}
	r := make([]Seg, len(v.List))
	for i, e := range v.List {
		if e.Kind != 't' || len(e.Tuple) != 2 {
			return nil, fmt.Errorf("seg[%d]: expected 2-tuple, got kind %q len %d", i, e.Kind, len(e.Tuple))
		}
		a, err := e.Tuple[0].asI64()
		if err != nil || a < 0 {
			return nil, fmt.Errorf("seg[%d].lo: invalid non-negative int", i)
		}
		b, err := e.Tuple[1].asI64()
		if err != nil || b < 0 {
			return nil, fmt.Errorf("seg[%d].hi: invalid non-negative int", i)
		}
		if a >= b || uint64(b) >= uint64(maxN) {
			return nil, fmt.Errorf("seg[%d]: bounds (%d, %d) out of range 0 <= lo < hi < %d", i, a, b, maxN)
		}
		r[i] = Seg{uint(a), uint(b)}
	}
	return r, nil
}

// Theorem is one `theorem zkN : <expr> = <bool> := by decide +kernel`.
type Theorem struct {
	Name string
	Expr string
	Want bool
}

// Cert is a parsed search certificate file.
type Cert struct {
	Path   string
	K      *K
	SegsX  []Seg
	SegsY  []Seg
	Rows   map[string][]Row
	Pairs  map[string][]Pair
	Abbrev map[string]string
	Zks    []Theorem
	Defs   map[string]string // raw RHS of every simple def/abbrev
}

var (
	reDef = regexp.MustCompile(`^(?:def|abbrev) (\w+) : ([^:=]+?) :=(?:[ \t]+(.*))?$`)
	reZk  = regexp.MustCompile(`^theorem (zk\d+) : (.*) = (true|false) := by decide \+kernel$`)
)

// LoadCert reads a certificate .lean file (read-only).
func LoadCert(path string) (*Cert, error) {
	f, err := os.Open(path)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	c := &Cert{Path: path, Rows: map[string][]Row{}, Pairs: map[string][]Pair{}, Abbrev: map[string]string{}, Defs: map[string]string{}}
	type pendingDef struct {
		isAbbrev bool
		name     string
		ty       string
		rhs      string
		line     int
	}
	var active *pendingDef
	commitActive := func() error {
		if active == nil {
			return nil
		}
		d := active
		active = nil
		if d.rhs == "" {
			return fmt.Errorf("line %d: empty RHS for %s", d.line, d.name)
		}
		switch {
		case d.ty == "List ((ℕ × ℕ) × List ℕ)":
			v, err := ParseVal(d.rhs)
			if err != nil {
				return fmt.Errorf("%s: %v", d.name, err)
			}
			rows, err := toRows(v)
			if err != nil {
				return fmt.Errorf("%s: %v", d.name, err)
			}
			c.Rows[d.name] = rows
		case d.ty == "List (ℕ × ℕ)" && d.isAbbrev:
			c.Abbrev[d.name] = d.rhs
		case d.ty == "List (ℕ × ℕ)":
			c.Defs[d.name] = d.rhs
		case d.ty == "Nat" || d.ty == "ℕ" || d.ty == "List ℕ" || d.ty == "ℕ × ℕ":
			c.Defs[d.name] = d.rhs
		}
		return nil
	}

	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 1<<20), 1<<26)
	lineNo := 0
	blockDepth := 0
	for sc.Scan() {
		lineNo++
		rawLine := sc.Text()
		clean, ok := leanlex.StripLine(rawLine, &blockDepth)
		if !ok {
			clean = rawLine
		}
		trimmed := strings.TrimSpace(clean)
		if trimmed == "" {
			continue
		}
		if clean[0] == ' ' || clean[0] == '\t' {
			if active != nil {
				return nil, fmt.Errorf("line %d: multi-line continuation for %s (started at line %d) is unsupported", lineNo, active.name, active.line)
			}
			continue
		}
		if err := commitActive(); err != nil {
			return nil, err
		}
		line := strings.TrimRight(clean, " \t\r")
		if m := reZk.FindStringSubmatch(line); m != nil {
			c.Zks = append(c.Zks, Theorem{m[1], m[2], m[3] == "true"})
			continue
		}
		m := reDef.FindStringSubmatch(line)
		if m == nil {
			continue
		}
		name, ty, rhs := m[1], strings.TrimSpace(m[2]), strings.TrimSpace(m[3])
		switch ty {
		case "List ((ℕ × ℕ) × List ℕ)", "List (ℕ × ℕ)", "Nat", "ℕ", "List ℕ", "ℕ × ℕ":
			active = &pendingDef{
				isAbbrev: strings.HasPrefix(line, "abbrev"),
				name:     name,
				ty:       ty,
				rhs:      rhs,
				line:     lineNo,
			}
		}
	}
	if err := sc.Err(); err != nil {
		return nil, err
	}
	if blockDepth != 0 {
		return nil, fmt.Errorf("unclosed block comment in %s", path)
	}
	if err := commitActive(); err != nil {
		return nil, err
	}
	num := func(n string) (N, error) {
		v, err := ParseVal(c.Defs[n])
		if err != nil {
			return nil, fmt.Errorf("%s: %v", n, err)
		}
		nv, err := v.asNum()
		if err != nil {
			return nil, fmt.Errorf("%s: %v", n, err)
		}
		return nv, nil
	}
	nn, err := num("NN")
	if err != nil {
		return nil, err
	}
	var vals [4]N
	for i, n := range []string{"AA", "HX", "HY", "TG"} {
		if vals[i], err = num(n); err != nil {
			return nil, err
		}
	}
	rv, err := ParseVal(c.Defs["rawP"])
	if err != nil {
		return nil, fmt.Errorf("rawP: %v", err)
	}
	if rv.Kind != 'l' {
		return nil, fmt.Errorf("rawP: expected list, got kind %q", rv.Kind)
	}
	var raw []N
	for i, e := range rv.List {
		nv, err := e.asNum()
		if err != nil {
			return nil, fmt.Errorf("rawP[%d]: %v", i, err)
		}
		raw = append(raw, nv)
	}
	if nn.Sign() <= 0 || !nn.IsUint64() || nn.Uint64() > 1<<16 {
		return nil, fmt.Errorf("NN: out of range %s (must be in 1..65536)", nn.String())
	}
	c.K = NewK(uint(nn.Uint64()), vals[0], vals[1], vals[2], vals[3], raw)
	for _, n := range []string{"segsX", "segsY"} {
		v, err := ParseVal(c.Defs[n])
		if err != nil {
			return nil, fmt.Errorf("%s: %v", n, err)
		}
		segs, err := toSegs(v, c.K.NN)
		if err != nil {
			return nil, fmt.Errorf("%s: %v", n, err)
		}
		if n == "segsX" {
			c.SegsX = segs
		} else {
			c.SegsY = segs
		}
	}
	for n, rhs := range c.Defs {
		if strings.HasPrefix(rhs, "[") && (strings.HasPrefix(rhs, "[(") || rhs == "[]") && n != "segsX" && n != "segsY" && n != "rawP" {
			v, err := ParseVal(rhs)
			if err == nil && (len(v.List) == 0 || v.List[0].Kind == 't') {
				pairs, err := toPairs(v)
				if err != nil {
					return nil, fmt.Errorf("%s: %v", n, err)
				}
				c.Pairs[n] = pairs
			}
		}
	}
	return c, nil
}

// Table resolves a table name / abbrev / literal to a pair list.
func (c *Cert) Table(expr string) ([]Pair, error) {
	rem := maxTableEntries
	return c.tableDepth(expr, 0, &rem)
}

func (c *Cert) tableDepth(expr string, depth int, rem *int) ([]Pair, error) {
	if depth > maxTableDepth {
		return nil, fmt.Errorf("table expression nesting/abbrev depth exceeds %d", maxTableDepth)
	}
	p := &tparser{c: c, s: strings.TrimSpace(expr), depth: depth, rem: rem}
	r, err := p.expr()
	if err != nil {
		return nil, err
	}
	p.ws()
	if p.i != len(p.s) {
		return nil, fmt.Errorf("trailing in table expr %q", p.s[p.i:])
	}
	return r, nil
}

type tparser struct {
	c     *Cert
	s     string
	i     int
	depth int
	rem   *int
}

func (p *tparser) ws() {
	for p.i < len(p.s) && p.s[p.i] == ' ' {
		p.i++
	}
}

func (p *tparser) expr() ([]Pair, error) {
	if p.depth > maxTableDepth {
		return nil, fmt.Errorf("table expression nesting depth exceeds %d", maxTableDepth)
	}
	p.depth++
	defer func() { p.depth-- }()
	a, err := p.term()
	if err != nil {
		return nil, err
	}
	p.ws()
	if strings.HasPrefix(p.s[p.i:], "++") {
		p.i += 2
		b, err := p.expr()
		if err != nil {
			return nil, err
		}
		if len(a)+len(b) > maxTableEntries {
			return nil, fmt.Errorf("table expansion exceeds %d entries", maxTableEntries)
		}
		return append(append([]Pair{}, a...), b...), nil
	}
	return a, nil
}

func (p *tparser) charge(n int) error {
	if n > *p.rem {
		return fmt.Errorf("table expansion exceeds %d entries", maxTableEntries)
	}
	*p.rem -= n
	return nil
}

func (p *tparser) term() ([]Pair, error) {
	p.ws()
	if p.i >= len(p.s) {
		return nil, fmt.Errorf("eof in table expr")
	}
	switch p.s[p.i] {
	case '(':
		p.i++
		r, err := p.expr()
		if err != nil {
			return nil, err
		}
		p.ws()
		if p.i >= len(p.s) || p.s[p.i] != ')' {
			return nil, fmt.Errorf("missing )")
		}
		p.i++
		return r, nil
	case '[':
		lx := &lexer{s: p.s, i: p.i}
		v, err := lx.val()
		if err != nil {
			return nil, err
		}
		p.i = lx.i
		r, err := toPairs(v)
		if err != nil {
			return nil, err
		}
		if err := p.charge(len(r)); err != nil {
			return nil, err
		}
		return r, nil
	}
	j := p.i
	for j < len(p.s) && isAlnum(p.s[j]) {
		j++
	}
	name := p.s[p.i:j]
	p.i = j
	if strings.HasPrefix(p.s[p.i:], ".map Prod.fst") {
		p.i += len(".map Prod.fst")
		rows, ok := p.c.Rows[name]
		if !ok {
			return nil, fmt.Errorf("unknown rows %s", name)
		}
		if err := p.charge(len(rows)); err != nil {
			return nil, err
		}
		r := make([]Pair, len(rows))
		for i, x := range rows {
			r[i] = x.E
		}
		return r, nil
	}
	if a, ok := p.c.Abbrev[name]; ok {
		return p.c.tableDepth(a, p.depth+1, p.rem)
	}
	if t, ok := p.c.Pairs[name]; ok {
		if err := p.charge(len(t)); err != nil {
			return nil, err
		}
		return t, nil
	}
	return nil, fmt.Errorf("unknown table %q", name)
}
