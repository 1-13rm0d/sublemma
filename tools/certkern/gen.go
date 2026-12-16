package certkern

// Mixed-literal (3^10) hint generator for 13-edge C4-free search certificates.
//
// A restriction Z is a 20-bit word: bit i (i < 10) fixes x_i = 1 and bit
// 10+i fixes x_i = 0 (the `kz` encoding).  Z' refines Z when it keeps every
// literal of Z and adds more; it is then a sub-cube, so bound(Z') <= bound(Z)
// and Mz Z' ⊆ Mz Z, which is exactly what `pOk` checks for hints.
//
// Everything here is fail-closed: malformed tables, plans, edge lists, free
// rows, or out-of-range parameters return errors (never panics), and every
// search can be capped with a deterministic node budget (`K.Bounded`).

import (
	"bufio"
	"errors"
	"fmt"
	"io"
	"math"
	"math/big"
	"math/bits"
	"os"
	"sort"
	"strconv"
	"strings"
	"sync"
	"time"
)

const (
	// MixedSpace is the size of the 20-bit restriction word space.
	MixedSpace = int64(1) << 20
	// MaxBound is the largest per-row bound the kernel accepts (`Nat.ble L 16`).
	MaxBound = 16
	// RootBound is the fixed root claim of the kernel template (`Imp [] 0 17`).
	RootBound = 17
	// MaxWorkers caps goroutine fan-out for generator searches.
	MaxWorkers = 256
	// maxHintsPerRow bounds hint lists read from untrusted tables/plans.
	maxHintsPerRow = 1024
	// maxTableLines bounds the number of cached table rows read from disk.
	maxTableLines = 1 << 22
)

// Lits is the number of literals of a restriction.
func Lits(z int64) int { return bits.OnesCount64(uint64(z)) }

// Consistent reports that no variable is fixed to both 0 and 1.
func Consistent(z int64) bool { return (z&1023)&(z>>10) == 0 }

// ValidZ reports that z is a consistent 20-bit mixed-literal restriction.
func ValidZ(z int64) bool { return z >= 0 && z < MixedSpace && Consistent(z) }

// Refines reports that z2 is a strict consistent sub-cube of z.
func Refines(z2, z int64) bool {
	return ValidZ(z2) && ValidZ(z) && z2 != z && z2&z == z
}

// AllMixed lists every consistent restriction with exactly p literals,
// ascending (nil for p outside 0..10).
func AllMixed(p int) []int64 {
	if p < 0 || p > 10 {
		return nil
	}
	var r []int64
	for z := int64(0); z < MixedSpace; z++ {
		if Consistent(z) && Lits(z) == p {
			r = append(r, z)
		}
	}
	return r
}

// OneStep lists the one-literal refinements of z (both polarities); nil for
// an invalid z.
func OneStep(z int64) []int64 {
	if !ValidZ(z) {
		return nil
	}
	var r []int64
	for v := 0; v < 10; v++ {
		if (z>>v)&1 == 1 || (z>>(v+10))&1 == 1 {
			continue
		}
		r = append(r, z|1<<v, z|1<<(v+10))
	}
	return r
}

// ParseEdgeList parses a whitespace-separated `u-v` 10-vertex edge list
// (distinct, non-loop edges, vertices 0..9).
func ParseEdgeList(spec string) ([][2]int, error) {
	fields := strings.Fields(spec)
	if len(fields) == 0 {
		return nil, errors.New("empty edge list")
	}
	if len(fields) > 45 {
		return nil, fmt.Errorf("edge list has %d edges (> 45 possible on 10 vertices)", len(fields))
	}
	var es [][2]int
	for _, tok := range fields {
		parts := strings.Split(tok, "-")
		if len(parts) != 2 {
			return nil, fmt.Errorf("invalid edge %q (expected u-v)", tok)
		}
		u, err1 := strconv.Atoi(parts[0])
		v, err2 := strconv.Atoi(parts[1])
		if err1 != nil || err2 != nil {
			return nil, fmt.Errorf("invalid edge %q", tok)
		}
		es = append(es, [2]int{u, v})
	}
	if err := ValidateEdges(es); err != nil {
		return nil, err
	}
	return es, nil
}

// ValidateEdges checks a 10-vertex edge list: 1..45 distinct non-loop edges.
func ValidateEdges(es [][2]int) error {
	if len(es) == 0 || len(es) > 45 {
		return fmt.Errorf("need 1..45 edges, got %d", len(es))
	}
	seen := map[int]bool{}
	for i, e := range es {
		u, v := e[0], e[1]
		if u < 0 || u >= 10 || v < 0 || v >= 10 || u == v {
			return fmt.Errorf("edge %d (%d-%d) is not a 10-vertex non-loop edge", i, u, v)
		}
		m := 1<<u | 1<<v
		if seen[m] {
			return fmt.Errorf("duplicate edge %d-%d", u, v)
		}
		seen[m] = true
	}
	return nil
}

// ValidateFree checks the 64 free rows: distinct 10-bit true points of f.
func ValidateFree(g Graph, free []int) error {
	if len(free) != 64 {
		return fmt.Errorf("need exactly 64 free rows, got %d", len(free))
	}
	seen := map[int]bool{}
	for i, x := range free {
		if x < 0 || x >= 1024 {
			return fmt.Errorf("free row %d (%d) out of range 0..1023", i, x)
		}
		if seen[x] {
			return fmt.Errorf("duplicate free row %d", x)
		}
		seen[x] = true
		if !g.F(x) {
			return fmt.Errorf("free row %d (%d) is not a true input of f", i, x)
		}
	}
	return nil
}

// nonNegSecs returns elapsed seconds since t0, clamped to >= 0 so transient
// monotonic clock jitter on virtualized hosts never produces negative timings.
func nonNegSecs(t0 time.Time) float64 {
	s := time.Since(t0).Seconds()
	if s < 0 || math.IsNaN(s) || math.IsInf(s, 0) {
		return 0
	}
	return s
}

// SelectFree64 deterministically selects 64 distinct true single-input masks
// (f(x)=1) of a 10-vertex graph g using the named strategy:
//   - "low-weight" (or ""): lowest Hamming-weight true inputs first (tie-broken by mask)
//   - "edge-diverse": greedy vertex-balanced, edge-covering selection
//   - "uniform": deterministic SplitMix64 Fisher-Yates sample using seed
//   - "ascending": first 64 true inputs in ascending bitmask order
func SelectFree64(g Graph, strategy string, seed uint64) ([]int, error) {
	var xs []int
	for x := 0; x < 1024; x++ {
		if g.F(x) {
			xs = append(xs, x)
		}
	}
	if len(xs) < 64 {
		return nil, fmt.Errorf("graph has only %d true inputs (need at least 64)", len(xs))
	}
	switch strategy {
	case "", "low-weight":
		sort.Slice(xs, func(i, j int) bool {
			wi, wj := bits.OnesCount(uint(xs[i])), bits.OnesCount(uint(xs[j]))
			if wi != wj {
				return wi < wj
			}
			return xs[i] < xs[j]
		})
		return append([]int(nil), xs[:64]...), nil
	case "ascending":
		return append([]int(nil), xs[:64]...), nil
	case "uniform":
		st := seed
		next := func() uint64 {
			st += 0x9e3779b97f4a7c15
			z := st
			z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9
			z = (z ^ (z >> 27)) * 0x94d049bb133111eb
			return z ^ (z >> 31)
		}
		unbiased := func(n uint64) int {
			// Standard rejection threshold (-n) % n eliminates modulo bias over 2^64.
			thresh := (-n) % n
			for {
				r := next()
				if r >= thresh {
					return int(r % n)
				}
			}
		}
		for i := 0; i < 64; i++ {
			j := i + unbiased(uint64(len(xs)-i))
			xs[i], xs[j] = xs[j], xs[i]
		}
		return append([]int(nil), xs[:64]...), nil
	case "edge-diverse":
		edges := g.Edges()
		used := make([]bool, len(xs))
		var vCount [10]int
		eCount := make([]int, len(edges))
		out := make([]int, 0, 64)
		for len(out) < 64 {
			bestIdx := -1
			bestScore := 1 << 30
			for i, x := range xs {
				if used[i] {
					continue
				}
				score := 0
				for v := 0; v < 10; v++ {
					if (x>>v)&1 != 0 {
						score += vCount[v] * 4
					}
				}
				for ei, em := range edges {
					if x&em == em {
						score += eCount[ei] * 2
					}
				}
				dw := bits.OnesCount(uint(x)) - 5
				if dw < 0 {
					dw = -dw
				}
				score += dw * 3
				if score < bestScore {
					bestScore = score
					bestIdx = i
				}
			}
			used[bestIdx] = true
			x := xs[bestIdx]
			out = append(out, x)
			for v := 0; v < 10; v++ {
				if (x>>v)&1 != 0 {
					vCount[v]++
				}
			}
			for ei, em := range edges {
				if x&em == em {
					eCount[ei]++
				}
			}
		}
		return out, nil
	default:
		return nil, fmt.Errorf("unknown free64 strategy %q (want low-weight, edge-diverse, uniform, or ascending)", strategy)
	}
}

// KernelFor validates (edges, free) and builds the per-graph kernel and rows.
func KernelFor(edges [][2]int, free []int) (*K, RowData, error) {
	if err := ValidateEdges(edges); err != nil {
		return nil, RowData{}, err
	}
	g := ParseGraph(edges)
	if err := ValidateFree(g, free); err != nil {
		return nil, RowData{}, err
	}
	d := BuildRows(g, free)
	if d.NN == 0 || d.NN > 1<<16 {
		return nil, RowData{}, fmt.Errorf("row table size NN=%d out of range", d.NN)
	}
	return NewCertFromRows(d).K, d, nil
}

// ---------------------------------------------------------------- table

// Entry is one proven table row: bound L for Z using hints H (all in the table).
type Entry struct {
	Z    int64
	L    int
	H    []int64
	Secs float64
}

// Table is a mixed-literal bound table with an optional append-only TSV cache
// (`Z L secs h1,h2,...` per line, `-` for no hints).
type Table struct {
	mu  sync.Mutex
	E   map[int64]*Entry
	out io.Writer
	err error
}

// NewTable returns an empty in-memory table.
func NewTable() *Table { return &Table{E: map[int64]*Entry{}} }

func validEntry(e *Entry) error {
	if !ValidZ(e.Z) {
		return fmt.Errorf("Z=%d is not a consistent 20-bit restriction", e.Z)
	}
	if e.L < 0 || e.L > MaxBound {
		return fmt.Errorf("Z=%d: bound %d out of range 0..%d", e.Z, e.L, MaxBound)
	}
	if math.IsNaN(e.Secs) || math.IsInf(e.Secs, 0) || e.Secs < 0 {
		return fmt.Errorf("Z=%d: invalid secs %v", e.Z, e.Secs)
	}
	if len(e.H) > maxHintsPerRow {
		return fmt.Errorf("Z=%d: %d hints > %d", e.Z, len(e.H), maxHintsPerRow)
	}
	for _, h := range e.H {
		if !Refines(h, e.Z) {
			return fmt.Errorf("Z=%d: hint %d is not a strict refinement", e.Z, h)
		}
	}
	return nil
}

// ReadTable parses a TSV table stream fail-closed (malformed, out-of-range, or
// conflicting duplicate rows are errors; blank and `#` lines are skipped).
func ReadTable(r io.Reader) (*Table, error) {
	t := NewTable()
	sc := bufio.NewScanner(r)
	sc.Buffer(make([]byte, 1<<16), 1<<20)
	n := 0
	for sc.Scan() {
		n++
		if n > maxTableLines {
			return nil, fmt.Errorf("table exceeds %d lines", maxTableLines)
		}
		fs := strings.Fields(sc.Text())
		if len(fs) == 0 || strings.HasPrefix(fs[0], "#") {
			continue
		}
		if len(fs) != 3 && len(fs) != 4 {
			return nil, fmt.Errorf("line %d: want `Z L secs [hints]`, got %d fields", n, len(fs))
		}
		z, err := strconv.ParseInt(fs[0], 10, 64)
		if err != nil {
			return nil, fmt.Errorf("line %d: Z: %v", n, err)
		}
		L, err := strconv.Atoi(fs[1])
		if err != nil {
			return nil, fmt.Errorf("line %d: L: %v", n, err)
		}
		s, err := strconv.ParseFloat(fs[2], 64)
		if err != nil {
			return nil, fmt.Errorf("line %d: secs: %v", n, err)
		}
		e := &Entry{Z: z, L: L, Secs: s}
		if len(fs) == 4 && fs[3] != "-" {
			hs := strings.Split(fs[3], ",")
			if len(hs) > maxHintsPerRow {
				return nil, fmt.Errorf("line %d: %d hints > %d", n, len(hs), maxHintsPerRow)
			}
			for _, h := range hs {
				x, err := strconv.ParseInt(h, 10, 64)
				if err != nil {
					return nil, fmt.Errorf("line %d: hint %q: %v", n, h, err)
				}
				e.H = append(e.H, x)
			}
		}
		if err := validEntry(e); err != nil {
			return nil, fmt.Errorf("line %d: %v", n, err)
		}
		if old, ok := t.E[z]; ok && old.L != L {
			return nil, fmt.Errorf("line %d: Z=%d has conflicting bounds %d and %d", n, z, old.L, L)
		}
		t.E[z] = e
	}
	if err := sc.Err(); err != nil {
		return nil, err
	}
	for z, e := range t.E {
		for _, h := range e.H {
			if _, ok := t.E[h]; !ok {
				return nil, fmt.Errorf("Z=%d: hint %d is not in the table", z, h)
			}
		}
	}
	return t, nil
}

// LoadTable reads a TSV table file (a missing file is an empty table).
func LoadTable(path string) (*Table, error) {
	f, err := os.Open(path)
	if errors.Is(err, os.ErrNotExist) {
		return NewTable(), nil
	}
	if err != nil {
		return nil, err
	}
	defer f.Close()
	return ReadTable(f)
}

// AppendTo makes every new entry also go to w (the TSV cache).
func (t *Table) AppendTo(w io.Writer) {
	t.mu.Lock()
	defer t.mu.Unlock()
	t.out = w
}

// Err returns the first cache write error, if any.
func (t *Table) Err() error {
	t.mu.Lock()
	defer t.mu.Unlock()
	return t.err
}

// Get returns the entry for z.
func (t *Table) Get(z int64) (*Entry, bool) {
	t.mu.Lock()
	defer t.mu.Unlock()
	e, ok := t.E[z]
	return e, ok
}

// Put stores e (and appends it to the cache, if any).
func (t *Table) Put(e *Entry) error {
	if err := validEntry(e); err != nil {
		return err
	}
	t.mu.Lock()
	defer t.mu.Unlock()
	t.E[e.Z] = e
	if t.out != nil && t.err == nil {
		hs := "-"
		if len(e.H) > 0 {
			ss := make([]string, len(e.H))
			for i, h := range e.H {
				ss[i] = strconv.FormatInt(h, 10)
			}
			hs = strings.Join(ss, ",")
		}
		_, t.err = fmt.Fprintf(t.out, "%d %d %.3f %s\n", e.Z, e.L, e.Secs, hs)
	}
	return t.err
}

// Pairs returns the table entries for zs (skipping unknown ones).
func (t *Table) Pairs(zs []int64) []Pair {
	var r []Pair
	for _, z := range zs {
		if e, ok := t.Get(z); ok {
			r = append(r, Pair{Z: z, L: e.L})
		}
	}
	return r
}

// RankHints orders candidate hints by impact: highest bound first (a hint with
// bound L' leaves slack K-L' in its lane, so larger L' prunes more), then fewer
// literals (bigger sub-cube), then positive-before-negative literals, then Z.
// The first 16 of the result are the ones that feed the `npOf` lanes.
func RankHints(Q []Pair) []Pair {
	r := append([]Pair{}, Q...)
	sort.SliceStable(r, func(i, j int) bool {
		a, b := r[i], r[j]
		if a.L != b.L {
			return a.L > b.L
		}
		if Lits(a.Z) != Lits(b.Z) {
			return Lits(a.Z) < Lits(b.Z)
		}
		if a.Z>>10 != b.Z>>10 {
			return a.Z>>10 < b.Z>>10
		}
		return a.Z < b.Z
	})
	return r
}

// Prove returns the largest L <= maxL (clamped to 0..16) with OkR(Q, (z, L)),
// starting from the largest hint bound (OkR accepts those outright).  Each
// OkR attempt is capped at nodeLimit search nodes (<= 0: unlimited); an
// exhausted attempt stops the climb at the last proven L (sound, not maximal).
func (k *K) Prove(z int64, Q []Pair, maxL int, nodeLimit int64) int {
	if maxL > MaxBound {
		maxL = MaxBound
	}
	L := 0
	for _, q := range Q {
		if q.L > L {
			L = q.L
		}
	}
	if L > maxL {
		L = maxL
	}
	for L+1 <= maxL {
		ok, _, aborted := k.Bounded(nodeLimit, func(c *K) bool { return c.OkR(nil, Q, Pair{Z: z, L: L + 1}) })
		if !ok || aborted {
			break
		}
		L++
	}
	return L
}

// LevelOpts configures BuildLevels.
type LevelOpts struct {
	Hi, Lo    int   // literal levels, Hi >= Lo, both in 0..10
	Cap       int   // max hints per row (>= 0)
	MaxL      int   // largest bound to try (0..16)
	Workers   int   // 1..MaxWorkers
	NodeLimit int64 // per-OkR node budget (<= 0: unlimited)
	Keep      func(int64) bool
	Log       func(string)
}

func checkWorkers(j int) error {
	if j < 1 || j > MaxWorkers {
		return fmt.Errorf("workers must be in 1..%d, got %d", MaxWorkers, j)
	}
	return nil
}

// BuildLevels fills the table bottom-up: for p = Hi down to Lo, every pOk
// restriction with p literals gets hints = its one-step mixed refinements
// already in the table, ranked by RankHints and capped at Cap.
func (k *K) BuildLevels(t *Table, o LevelOpts) error {
	if o.Lo < 0 || o.Hi > 10 || o.Lo > o.Hi {
		return fmt.Errorf("levels must satisfy 0 <= lo <= hi <= 10, got lo=%d hi=%d", o.Lo, o.Hi)
	}
	if o.Cap < 0 {
		return fmt.Errorf("cap must be >= 0, got %d", o.Cap)
	}
	if o.MaxL < 0 || o.MaxL > MaxBound {
		return fmt.Errorf("max bound must be in 0..%d, got %d", MaxBound, o.MaxL)
	}
	if err := checkWorkers(o.Workers); err != nil {
		return err
	}
	t00 := time.Now()
	for p := o.Hi; p >= o.Lo; p-- {
		var Zs []int64
		for _, z := range AllMixed(p) {
			if _, done := t.Get(z); done {
				continue
			}
			if (o.Keep == nil || o.Keep(z)) && k.POk(z, nil) {
				Zs = append(Zs, z)
			}
		}
		var firstErr error
		var emu sync.Mutex
		parFor(len(Zs), o.Workers, func(i int) {
			z := Zs[i]
			Q := RankHints(t.Pairs(OneStep(z)))
			if len(Q) > o.Cap {
				Q = Q[:o.Cap]
			}
			c, _ := k.Counted(0)
			t0 := time.Now()
			L := c.Prove(z, Q, o.MaxL, o.NodeLimit)
			H := make([]int64, len(Q))
			for i, q := range Q {
				H[i] = q.Z
			}
			if err := t.Put(&Entry{Z: z, L: L, H: H, Secs: nonNegSecs(t0)}); err != nil {
				emu.Lock()
				if firstErr == nil {
					firstErr = err
				}
				emu.Unlock()
			}
		})
		if firstErr != nil {
			return firstErr
		}
		if o.Log != nil {
			o.Log(fmt.Sprintf("level %d: %d new restrictions, %.1fs cumulative", p, len(Zs), nonNegSecs(t00)))
		}
	}
	return nil
}

// parFor runs f(0..n-1) on j workers.
func parFor(n, j int, f func(i int)) {
	if j < 1 {
		j = 1
	}
	ch := make(chan int)
	var wg sync.WaitGroup
	for w := 0; w < j; w++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for i := range ch {
				f(i)
			}
		}()
	}
	for i := 0; i < n; i++ {
		ch <- i
	}
	close(ch)
	wg.Wait()
}

// ---------------------------------------------------------------- target plans

// Piece is one verified cvT piece of a plan (`chkT ... ts FF 1` or
// `chkG ... t H ph`); Res must be false.
type Piece struct {
	Kind  string   `json:"kind"` // chkT | chkG
	Ts    []int    `json:"ts,omitempty"`
	T     int      `json:"t"`
	H     *big.Int `json:"H,omitempty"`
	Ph    int      `json:"ph"`
	Res   bool     `json:"res"`
	Nodes int64    `json:"nodes"`
	Secs  float64  `json:"secs"`
}

// Plan is one proven row (Z, L) with K = L-1, its hint list, and its cvT
// decomposition into cheap-t groups (TT) and H-mask splits (Ms).
type Plan struct {
	Z      int64     `json:"Z"`
	L      int       `json:"L"`
	K      int       `json:"K"`
	Q      []Pair    `json:"Q"`
	TT     [][]int   `json:"tt"`
	Ms     []MsSpec  `json:"Ms"`
	Pieces []Piece   `json:"pieces,omitempty"`
	Stats  PlanStats `json:"stats"`
}

// PlanStats records the deterministic node counts and wall times of a plan.
type PlanStats struct {
	Candidates  int     `json:"candidates"`
	UnsplitN    int64   `json:"unsplit_nodes"` // sum of per-t probe nodes
	PieceNodes  int64   `json:"piece_nodes"`   // sum over verified pieces
	MaxPieceN   int64   `json:"max_piece_nodes"`
	Pieces      int     `json:"pieces"`
	AllFalse    bool    `json:"all_false"`
	CvT         bool    `json:"cvT"`
	SelectSecs  float64 `json:"select_s"`
	ProbeSecs   float64 `json:"probe_s"`
	SplitSecs   float64 `json:"split_s"`
	VerifySecs  float64 `json:"verify_s"`
	TotalSecs   float64 `json:"total_s"`
	Workers     int     `json:"workers"`
	PieceBudget int64   `json:"piece_node_target"`
}

// TargetOpts configures ProveTarget.
type TargetOpts struct {
	Z          int64
	L          int    // 1..16 for a special row; 17 for the root (Z = 0)
	Cap        int    // max hints taken from the rank order (>= 1)
	Extra      int    // max extra literals of a hint over Z (1..10)
	Q          []Pair // explicit hint list (overrides rank selection)
	PieceNodes int64  // target search nodes per piece (>= 1)
	Workers    int
	NodeLimit  int64 // per-search node budget (<= 0: unlimited); exhaustion is an error
	Log        func(string)
}

// Sentinel errors of ProveTarget (wrapped; test with errors.Is).
var (
	// ErrBudgetExhausted: a search hit its node budget (result unknown).
	ErrBudgetExhausted = errors.New("node budget exhausted")
	// ErrNotProvable: chkT found a circuit, so the bound is not provable with these hints.
	ErrNotProvable = errors.New("bound not provable with these hints")
)

func validMs(ms []MsSpec, K int, MM uint) error {
	if len(ms) > 4096 {
		return fmt.Errorf("%d Ms entries > 4096", len(ms))
	}
	limit := new(big.Int).Lsh(big.NewInt(1), MM)
	for _, m := range ms {
		if m.T < 0 || m.T > K {
			return fmt.Errorf("Ms t=%d out of range 0..%d", m.T, K)
		}
		if len(m.M) == 0 || len(m.M) > int(MM)+1 {
			return fmt.Errorf("Ms t=%d: %d masks out of range 1..%d", m.T, len(m.M), MM+1)
		}
		for _, x := range m.M {
			if x.H == nil || x.H.Sign() < 0 || x.H.Cmp(limit) >= 0 {
				return fmt.Errorf("Ms t=%d: H mask missing or outside 0..2^%d-1", m.T, MM)
			}
			if x.Ph != 0 && x.Ph != 1 {
				return fmt.Errorf("Ms t=%d: ph=%d not in {0,1}", m.T, x.Ph)
			}
		}
	}
	return nil
}

func validTT(tt [][]int, K int) error {
	if len(tt) > 4096 {
		return fmt.Errorf("%d tt groups > 4096", len(tt))
	}
	for _, g := range tt {
		if len(g) == 0 || len(g) > K+1 {
			return fmt.Errorf("tt group of size %d out of range 1..%d", len(g), K+1)
		}
		for _, t := range g {
			if t < 0 || t > K {
				return fmt.Errorf("tt entry %d out of range 0..%d", t, K)
			}
		}
	}
	return nil
}

func validPairs(Q []Pair, label string) error {
	if len(Q) > maxHintsPerRow {
		return fmt.Errorf("%s: %d entries > %d", label, len(Q), maxHintsPerRow)
	}
	for _, q := range Q {
		if !ValidZ(q.Z) || q.L < 0 || q.L > MaxBound {
			return fmt.Errorf("%s: invalid entry (%d, %d)", label, q.Z, q.L)
		}
	}
	return nil
}

// msE converts MsSpec to the kernel's MsE.
func msE(ms []MsSpec) []MsE {
	r := make([]MsE, 0, len(ms))
	for _, m := range ms {
		e := MsE{T: m.T}
		for _, x := range m.M {
			e.M = append(e.M, [2]N{x.H, big.NewInt(int64(x.Ph))})
		}
		r = append(r, e)
	}
	return r
}

// ValidatePlan checks a (possibly untrusted) plan's shape, pOk, and cvT
// coverage against kernel k.  It does not re-run the pieces.
func ValidatePlan(k *K, p *Plan) error {
	if p == nil {
		return errors.New("nil plan")
	}
	if !ValidZ(p.Z) {
		return fmt.Errorf("plan Z=%d is not a consistent 20-bit restriction", p.Z)
	}
	if p.Z == 0 {
		if p.L != RootBound {
			return fmt.Errorf("root plan (Z=0) must have L=%d, got %d", RootBound, p.L)
		}
	} else if p.L < 1 || p.L > MaxBound {
		return fmt.Errorf("plan Z=%d: L=%d out of range 1..%d", p.Z, p.L, MaxBound)
	}
	if p.K != p.L-1 {
		return fmt.Errorf("plan Z=%d: K=%d != L-1=%d", p.Z, p.K, p.L-1)
	}
	if err := validPairs(p.Q, "plan Q"); err != nil {
		return err
	}
	if err := validTT(p.TT, p.K); err != nil {
		return fmt.Errorf("plan Z=%d: %v", p.Z, err)
	}
	if err := validMs(p.Ms, p.K, k.MM); err != nil {
		return fmt.Errorf("plan Z=%d: %v", p.Z, err)
	}
	if !k.POk(p.Z, p.Q) {
		return fmt.Errorf("plan Z=%d: pOk fails for its hint list", p.Z)
	}
	if !k.CvT(p.L, msE(p.Ms), p.TT) {
		return fmt.Errorf("plan Z=%d: cvT coverage fails", p.Z)
	}
	return nil
}

// Candidates lists the table entries usable as hints for (z, K): strict
// refinements with <= extra extra literals, bound <= K, pOk-compatible; ranked.
func (k *K) Candidates(t *Table, z int64, maxL, extra int) []Pair {
	t.mu.Lock()
	var cand []Pair
	for h, e := range t.E {
		if Refines(h, z) && Lits(h)-Lits(z) <= extra && e.L <= maxL {
			cand = append(cand, Pair{Z: h, L: e.L})
		}
	}
	t.mu.Unlock()
	var r []Pair
	for _, c := range cand {
		if k.POk(z, []Pair{c}) {
			r = append(r, c)
		}
	}
	return RankHints(r)
}

// ProveTarget proves (Z, L) with K = L-1 and splits its check into cvT
// pieces: t's below PieceNodes are first-fit grouped into tt, each heavier t
// is split into an `mFull` H-mask partition of the MM residues (LPT-packed by
// single-residue node counts, ph = 1 on the first mask).  Every piece is
// re-run and must return false, and cvT must hold.  Splitting is driven by
// deterministic node counts, so the same inputs give the same plan.
func (k *K) ProveTarget(t *Table, o TargetOpts) (*Plan, error) {
	if !ValidZ(o.Z) {
		return nil, fmt.Errorf("Z=%d is not a consistent 20-bit restriction", o.Z)
	}
	if o.Z == 0 && o.L != RootBound {
		return nil, fmt.Errorf("Z=0 is the root and needs L=%d", RootBound)
	}
	if o.Z != 0 && (o.L < 1 || o.L > MaxBound) {
		return nil, fmt.Errorf("L=%d out of range 1..%d", o.L, MaxBound)
	}
	if o.Extra < 1 || o.Extra > 10 {
		return nil, fmt.Errorf("extra must be in 1..10, got %d", o.Extra)
	}
	if o.Q == nil && o.Cap < 1 {
		return nil, fmt.Errorf("cap must be >= 1, got %d", o.Cap)
	}
	if o.PieceNodes < 1 {
		return nil, fmt.Errorf("piece node target must be >= 1, got %d", o.PieceNodes)
	}
	if err := checkWorkers(o.Workers); err != nil {
		return nil, err
	}
	logf := func(f string, a ...any) {
		if o.Log != nil {
			o.Log(fmt.Sprintf(f, a...))
		}
	}
	kk := o.L - 1
	tStart := time.Now()
	plan := &Plan{Z: o.Z, L: o.L, K: kk, Stats: PlanStats{Workers: o.Workers, PieceBudget: o.PieceNodes}}

	cand := k.Candidates(t, o.Z, kk, o.Extra)
	plan.Stats.Candidates = len(cand)
	if o.Q != nil {
		if err := validPairs(o.Q, "explicit Q"); err != nil {
			return nil, err
		}
		plan.Q = append([]Pair{}, o.Q...)
	} else {
		plan.Q = cand
		if len(plan.Q) > o.Cap {
			plan.Q = plan.Q[:o.Cap]
		}
	}
	if !k.POk(o.Z, plan.Q) {
		return nil, fmt.Errorf("pOk fails for Z=%d with the selected hints", o.Z)
	}
	plan.Stats.SelectSecs = nonNegSecs(tStart)
	logf("Z=%d L=%d K=%d: %d candidates, %d hints", o.Z, o.L, kk, len(cand), len(plan.Q))
	Q := plan.Q

	run := func(ts []int, tt int, H N, ph int, kind string) (bool, int64, error) {
		r, n, ab := k.Bounded(o.NodeLimit, func(c *K) bool {
			if kind == "chkT" {
				return c.ChkT(c.TopC, nil, Q, fb10, o.Z, kk, ts, c.FF, 1)
			}
			return c.ChkG(c.TopC, nil, Q, fb10, o.Z, kk, tt, H, ph)
		})
		if ab {
			return true, n, ErrBudgetExhausted
		}
		return r, n, nil
	}

	// 1. per-t probes.
	type probe struct {
		res   bool
		nodes int64
		err   error
	}
	per := make([]probe, kk+1)
	t0 := time.Now()
	parFor(kk+1, o.Workers, func(tt int) {
		r, n, err := run([]int{tt}, 0, nil, 0, "chkT")
		per[tt] = probe{r, n, err}
	})
	plan.Stats.ProbeSecs = nonNegSecs(t0)
	for tt, p := range per {
		if p.err != nil {
			return nil, fmt.Errorf("probe t=%d: %w", tt, p.err)
		}
		if p.res {
			return nil, fmt.Errorf("chkT finds a circuit at t=%d for L=%d: %w", tt, o.L, ErrNotProvable)
		}
		plan.Stats.UnsplitN += p.nodes
		logf("  t=%2d nodes=%d", tt, p.nodes)
	}

	// 2. group cheap t's first-fit by nodes; split heavy t's by H masks.
	load := []int64{}
	for tt, p := range per {
		if p.nodes >= o.PieceNodes {
			continue
		}
		placed := false
		for i := range plan.TT {
			if load[i]+p.nodes <= o.PieceNodes {
				plan.TT[i] = append(plan.TT[i], tt)
				load[i] += p.nodes
				placed = true
				break
			}
		}
		if !placed {
			plan.TT = append(plan.TT, []int{tt})
			load = append(load, p.nodes)
		}
	}
	t0 = time.Now()
	for tt, p := range per {
		if p.nodes < o.PieceNodes {
			continue
		}
		ms, err := k.splitT(o, tt, run)
		if err != nil {
			return nil, err
		}
		plan.Ms = append(plan.Ms, ms)
		logf("  split t=%d into %d masks", tt, len(ms.M))
	}
	plan.Stats.SplitSecs = nonNegSecs(t0)

	// 3. re-run every piece; each must be false.
	var jobs []Piece
	for _, ts := range plan.TT {
		jobs = append(jobs, Piece{Kind: "chkT", Ts: ts, Ph: 1})
	}
	for _, m := range plan.Ms {
		for _, x := range m.M {
			jobs = append(jobs, Piece{Kind: "chkG", T: m.T, H: x.H, Ph: x.Ph})
		}
	}
	errs := make([]error, len(jobs))
	t0 = time.Now()
	parFor(len(jobs), o.Workers, func(i int) {
		p := &jobs[i]
		s := time.Now()
		p.Res, p.Nodes, errs[i] = run(p.Ts, p.T, p.H, p.Ph, p.Kind)
		p.Secs = nonNegSecs(s)
	})
	plan.Stats.VerifySecs = nonNegSecs(t0)
	plan.Pieces = jobs
	plan.Stats.Pieces = len(jobs)
	plan.Stats.AllFalse = true
	for i, p := range jobs {
		if errs[i] != nil {
			return nil, fmt.Errorf("piece %d (%s t=%d): %w", i, p.Kind, p.T, errs[i])
		}
		plan.Stats.PieceNodes += p.Nodes
		if p.Nodes > plan.Stats.MaxPieceN {
			plan.Stats.MaxPieceN = p.Nodes
		}
		plan.Stats.AllFalse = plan.Stats.AllFalse && !p.Res
	}
	plan.Stats.CvT = k.CvT(o.L, msE(plan.Ms), plan.TT)
	plan.Stats.TotalSecs = nonNegSecs(tStart)
	return plan, nil
}

// splitT partitions the MM first-pair residues of one t into H masks.  Cost
// of a residue = nodes of chkG with H = {r}, ph = 0; the mv fallback (H = 0,
// ph = 1) goes into the first mask.  Bins are LPT-packed to ~PieceNodes each.
func (k *K) splitT(o TargetOpts, tt int, run func([]int, int, N, int, string) (bool, int64, error)) (MsSpec, error) {
	MM := int(k.MM)
	cost := make([]int64, MM)
	errs := make([]error, MM)
	parFor(MM, o.Workers, func(r int) {
		H := new(big.Int).Lsh(big.NewInt(1), uint(r))
		_, cost[r], errs[r] = run(nil, tt, H, 0, "chkG")
	})
	for r, err := range errs {
		if err != nil {
			return MsSpec{}, fmt.Errorf("split t=%d residue %d: %w", tt, r, err)
		}
	}
	_, mvN, err := run(nil, tt, big.NewInt(0), 1, "chkG")
	if err != nil {
		return MsSpec{}, fmt.Errorf("split t=%d mv fallback: %w", tt, err)
	}
	sum := mvN
	for _, c := range cost {
		sum += c
	}
	nb := int(sum/o.PieceNodes) + 1
	if nb > MM {
		nb = MM
	}
	idx := make([]int, MM)
	for i := range idx {
		idx[i] = i
	}
	sort.SliceStable(idx, func(a, b int) bool { return cost[idx[a]] > cost[idx[b]] })
	load := make([]int64, nb)
	load[0] = mvN
	masks := make([]*big.Int, nb)
	for i := range masks {
		masks[i] = new(big.Int)
	}
	for _, r := range idx {
		b := 0
		for i := 1; i < nb; i++ {
			if load[i] < load[b] {
				b = i
			}
		}
		load[b] += cost[r]
		masks[b].SetBit(masks[b], r, 1)
	}
	m := MsSpec{T: tt}
	for i := 0; i < nb; i++ {
		if i > 0 && masks[i].Sign() == 0 {
			continue
		}
		ph := 0
		if i == 0 {
			ph = 1
		}
		m.M = append(m.M, MaskSpec{H: masks[i], Ph: ph})
	}
	return m, nil
}

// ---------------------------------------------------------------- spec assembly

// SpecOpts configures AssembleSpec.
type SpecOpts struct {
	Unit      string
	Edges     [][2]int
	Free      []int
	Plans     []*Plan // special rows (e.g. the 15-bounds), proved by their own q lists
	Root      *Plan   // Z = 0, L = 17 root plan (required)
	ChunkSecs float64 // max cached Go-seconds of rows per chunk theorem (> 0)
	MaxRows   int     // max rows per chunk theorem (>= 1)
	Minimize  bool    // re-prove kept rows with the shortest working hint prefix
	Workers   int
	MinBase   int64 // minimisation node budget = MinBase + MinPerSec * cached secs
	MinPerSec int64
}

// SpecStats summarises AssembleSpec.
type SpecStats struct {
	ClosureRows  int     `json:"closure_rows"`  // rows in the kept hint closure
	FullClosure  int     `json:"full_closure"`  // rows in the closure without minimisation
	DroppedHints int     `json:"dropped_hints"` // hint references removed by minimisation
	Chunks       int     `json:"chunks"`
	GoSecs       float64 `json:"go_secs"`
}

// closure returns the table rows reachable from need through hint lists.
func closure(t *Table, need []int64, special map[int64]bool) (map[int64]*Entry, error) {
	keep := map[int64]*Entry{}
	for len(need) > 0 {
		var next []int64
		for _, z := range need {
			if _, ok := keep[z]; ok || special[z] {
				continue
			}
			e, ok := t.Get(z)
			if !ok {
				return nil, fmt.Errorf("hint %d is not in the table", z)
			}
			c := *e
			c.H = append([]int64{}, e.H...)
			keep[z] = &c
			next = append(next, c.H...)
		}
		need = next
	}
	return keep, nil
}

// AssembleSpec builds an emitter Spec from a table, special-row plans, and the
// root plan.  Only the hint closure of the specials and of slQ (= root Q) is
// kept; with Minimize every kept row is re-proved (top-down, frontier by
// frontier) with the shortest working prefix (0, 1, 2, 4, ...) of its ranked
// hints under a node budget, which shrinks the closure.  Rows are chunked per
// literal level by cached Go-seconds; level 1 always has a chunk because the
// kernel template's table chain ends with T1.
func (k *K) AssembleSpec(t *Table, o SpecOpts) (*Spec, SpecStats, error) {
	var st SpecStats
	if !reIdent.MatchString(o.Unit) {
		return nil, st, fmt.Errorf("unit %q is not a Lean identifier", o.Unit)
	}
	if err := ValidateEdges(o.Edges); err != nil {
		return nil, st, err
	}
	if err := ValidateFree(ParseGraph(o.Edges), o.Free); err != nil {
		return nil, st, err
	}
	if !(o.ChunkSecs > 0) || math.IsInf(o.ChunkSecs, 0) {
		return nil, st, fmt.Errorf("chunk seconds must be a positive finite number, got %v", o.ChunkSecs)
	}
	if o.MaxRows < 1 {
		return nil, st, fmt.Errorf("max rows per chunk must be >= 1, got %d", o.MaxRows)
	}
	if err := checkWorkers(o.Workers); err != nil {
		return nil, st, err
	}
	if o.MinBase < 0 || o.MinPerSec < 0 {
		return nil, st, errors.New("minimisation budgets must be >= 0")
	}
	if o.Root == nil {
		return nil, st, errors.New("a root plan (Z=0, L=17) is required")
	}
	if o.Root.Z != 0 {
		return nil, st, fmt.Errorf("root plan has Z=%d, want 0", o.Root.Z)
	}
	if len(o.Plans) > 64 {
		return nil, st, fmt.Errorf("%d special plans > 64", len(o.Plans))
	}
	sp := &Spec{Unit: o.Unit, Edges: o.Edges, Free: append([]int{}, o.Free...), RootK: RootBound - 1}
	special := map[int64]bool{}
	var need []int64
	for _, p := range o.Plans {
		if err := ValidatePlan(k, p); err != nil {
			return nil, st, err
		}
		if p.Z == 0 {
			return nil, st, errors.New("special plan with Z=0 (pass it as the root plan)")
		}
		if special[p.Z] {
			return nil, st, fmt.Errorf("duplicate special plan Z=%d", p.Z)
		}
		special[p.Z] = true
		sp.Specials = append(sp.Specials, Special{Z: p.Z, L: p.L, Q: p.Q, TT: p.TT, Ms: p.Ms})
		for _, q := range p.Q {
			need = append(need, q.Z)
		}
	}
	if err := ValidatePlan(k, o.Root); err != nil {
		return nil, st, err
	}
	sp.SlQ, sp.RootTT, sp.RootMs = o.Root.Q, o.Root.TT, o.Root.Ms
	need = append(need, func() []int64 {
		var r []int64
		for _, q := range o.Root.Q {
			r = append(r, q.Z)
		}
		return r
	}()...)
	// Every hint bound must equal the bound that is actually proved for it.
	check := func(q Pair, owner int64) error {
		if special[q.Z] {
			for _, s := range sp.Specials {
				if s.Z == q.Z && s.L != q.L {
					return fmt.Errorf("Z=%d: hint (%d, %d) disagrees with special bound %d", owner, q.Z, q.L, s.L)
				}
			}
			return nil
		}
		e, ok := t.Get(q.Z)
		if !ok {
			return fmt.Errorf("Z=%d: hint %d is not in the table", owner, q.Z)
		}
		if e.L != q.L {
			return fmt.Errorf("Z=%d: hint (%d, %d) disagrees with table bound %d", owner, q.Z, q.L, e.L)
		}
		return nil
	}
	for _, s := range sp.Specials {
		for _, q := range s.Q {
			if err := check(q, s.Z); err != nil {
				return nil, st, err
			}
		}
	}
	for _, q := range sp.SlQ {
		if err := check(q, 0); err != nil {
			return nil, st, err
		}
	}

	full, err := closure(t, need, special)
	if err != nil {
		return nil, st, err
	}
	st.FullClosure = len(full)

	keep := map[int64]*Entry{}
	for len(need) > 0 {
		var front []*Entry
		seen := map[int64]bool{}
		for _, z := range need {
			if _, ok := keep[z]; ok || special[z] || seen[z] {
				continue
			}
			seen[z] = true
			e, ok := t.Get(z)
			if !ok {
				return nil, st, fmt.Errorf("hint %d is not in the table", z)
			}
			c := *e
			c.H = append([]int64{}, e.H...)
			front = append(front, &c)
		}
		need = nil
		if o.Minimize {
			parFor(len(front), o.Workers, func(i int) {
				e := front[i]
				for _, n := range prefixes(len(e.H)) {
					if n >= len(e.H) {
						return
					}
					Q := t.Pairs(e.H[:n])
					lim := o.MinBase + int64(float64(o.MinPerSec)*e.Secs)
					if lim < 1 {
						lim = 1
					}
					t0 := time.Now()
					ok, _, ab := k.Bounded(lim, func(c *K) bool { return c.OkR(nil, Q, Pair{Z: e.Z, L: e.L}) })
					if ok && !ab {
						e.H, e.Secs = e.H[:n], nonNegSecs(t0)
						return
					}
				}
			})
		}
		for _, e := range front {
			if f, ok := t.Get(e.Z); ok && len(f.H) > len(e.H) {
				st.DroppedHints += len(f.H) - len(e.H)
			}
			keep[e.Z] = e
			need = append(need, e.H...)
		}
	}
	st.ClosureRows = len(keep)

	byLev := map[int][]*Entry{}
	for _, e := range keep {
		byLev[Lits(e.Z)] = append(byLev[Lits(e.Z)], e)
	}
	if _, ok := byLev[1]; !ok {
		byLev[1] = nil
	}
	var levs []int
	for l := range byLev {
		levs = append(levs, l)
	}
	sort.Sort(sort.Reverse(sort.IntSlice(levs)))
	for _, l := range levs {
		if l < 1 {
			return nil, st, errors.New("the root restriction cannot be a table row")
		}
		es := byLev[l]
		sort.Slice(es, func(i, j int) bool { return es[i].Z < es[j].Z })
		idx, acc := 0, 0.0
		var cur []Row
		flush := func() {
			if len(cur) > 0 || (l == 1 && idx == 0) {
				sp.Chunks = append(sp.Chunks, Chunk{Level: l, Idx: idx, Rows: cur})
				idx++
			}
			cur, acc = nil, 0
		}
		for _, e := range es {
			if len(cur) > 0 && (acc+e.Secs > o.ChunkSecs || len(cur) >= o.MaxRows) {
				flush()
			}
			cur = append(cur, Row{E: Pair{Z: e.Z, L: e.L}, Hints: e.H})
			acc += e.Secs
			st.GoSecs += e.Secs
		}
		flush()
	}
	st.Chunks = len(sp.Chunks)
	return sp, st, nil
}

// prefixes lists the hint-prefix lengths tried by minimisation: 0,1,2,4,...,n.
func prefixes(n int) []int {
	r := []int{0}
	for p := 1; p < n; p *= 2 {
		r = append(r, p)
	}
	return append(r, n)
}

// ---------------------------------------------------------------- auto root planner

// AutoOpts configures AutoPlan: end-to-end deterministic free64 selection,
// mixed-literal table build, 1-literal special-row selection/proving,
// Z=0 L=17 root planning (with automatic tt / mFull H-mask splitting), and
// minimal-hint Spec assembly.
type AutoOpts struct {
	Unit           string
	Edges          [][2]int
	Free           []int   // optional; when nil/empty, selected deterministically via SelectFree64
	FreeStrategy   string  // "low-weight" (or ""), "edge-diverse", "uniform", or "ascending"
	FreeSeed       uint64  // seed for "uniform" strategy
	Hi, Lo         int     // table build level range (1..10 when Hi >= Lo; if Hi < Lo, skips table build)
	TableCap       int     // hint cap during table build (0 defaults to 16; < 0 rejected)
	TableMaxL      int     // max L during table build (0 defaults to MaxBound; < 0 or > MaxBound rejected)
	TableNodeLimit int64   // per-OkR node cap during table build (0 = unlimited)
	SpecialZs      []int64 // optional explicit special restrictions (<= 64); if empty, auto-selected
	SpecialL       int     // bound for special restrictions (1..MaxBound when specials enabled)
	MaxSpecial     int     // max auto-selected 1-literal special rows when SpecialZs is empty (>= 0)
	SpecialCap     int     // hint cap for special rows (>= 1 when specials enabled)
	RootCap        int     // hint cap for Z=0 L=17 root (>= 1)
	Extra          int     // hint-depth slack passed to ProveTarget (1..10)
	PieceNodes     int64   // target nodes per piece (>= 1)
	TargetLimit    int64   // per-piece node cap during target/root proving (0 = unlimited)
	ChunkSecs      float64 // max cached Go-seconds per chunk theorem (> 0, finite)
	MaxRows        int     // max rows per chunk theorem (>= 1)
	Minimize       bool    // run minimal-hint closure trimming
	MinBase        int64   // base node cap for minimal-hint re-proving (>= 0)
	MinPerSec      int64   // extra node cap per cached Go-second (>= 0)
	Workers        int     // worker goroutines (>= 1)
	Log            func(string)
}

// AutoStats summarizes an AutoPlan run.
type AutoStats struct {
	Free          []int     `json:"free64"`
	SpecialZs     []int64   `json:"special_zs"`
	SpecialProved int       `json:"special_proved"`
	RootPieces    int       `json:"root_pieces"`
	RootNodes     int64     `json:"root_nodes"`
	Spec          SpecStats `json:"spec"`
	TotalSecs     float64   `json:"total_s"`
}

// SelectSpecialZs deterministically ranks up to maxSpecial 1-literal restrictions
// (positive 1<<v before negative 1<<(10+v)) that have valid hints in t for
// proving specialL and are not already proven at >= specialL in t.
func SelectSpecialZs(k *K, t *Table, specialL, extra, maxSpecial int) []int64 {
	if k == nil || t == nil || maxSpecial <= 0 || specialL < 1 || specialL > MaxBound || extra < 1 || extra > 10 {
		return nil
	}
	type cand struct {
		z      int64
		maxL   int
		topCnt int
		isPos  bool
	}
	var cands []cand
	for _, z := range AllMixed(1) {
		if e, ok := t.Get(z); ok && e.L >= specialL {
			continue
		}
		Q := k.Candidates(t, z, specialL-1, extra)
		if len(Q) == 0 || !k.POk(z, Q) {
			continue
		}
		maxL := Q[0].L
		topCnt := 0
		for _, q := range Q {
			if q.L == maxL {
				topCnt++
			}
		}
		cands = append(cands, cand{
			z:      z,
			maxL:   maxL,
			topCnt: topCnt,
			isPos:  z < 1024,
		})
	}
	sort.Slice(cands, func(i, j int) bool {
		if cands[i].maxL != cands[j].maxL {
			return cands[i].maxL > cands[j].maxL
		}
		if cands[i].topCnt != cands[j].topCnt {
			return cands[i].topCnt > cands[j].topCnt
		}
		if cands[i].isPos != cands[j].isPos {
			return cands[i].isPos
		}
		return cands[i].z < cands[j].z
	})
	if len(cands) > maxSpecial {
		cands = cands[:maxSpecial]
	}
	out := make([]int64, len(cands))
	for i, c := range cands {
		out[i] = c.z
	}
	return out
}

// AutoPlan runs the end-to-end 13-edge generator pipeline from an edge list:
// deterministic free64 selection (if o.Free is empty), mixed-literal table
// build (if o.Hi >= o.Lo), 1-literal special-row proving, Z=0 L=17 root
// planning with automatic tt / mFull H-mask splitting, and minimal-hint Spec
// assembly ready for Emit.
func AutoPlan(t *Table, o AutoOpts) (*Spec, AutoStats, error) {
	tStart := time.Now()
	var st AutoStats
	if !reIdent.MatchString(o.Unit) {
		return nil, st, fmt.Errorf("unit name %q is not a valid Lean identifier", o.Unit)
	}
	if err := ValidateEdges(o.Edges); err != nil {
		return nil, st, err
	}
	if err := checkWorkers(o.Workers); err != nil {
		return nil, st, err
	}
	if o.Extra < 1 || o.Extra > 10 {
		return nil, st, fmt.Errorf("extra must be in 1..10, got %d", o.Extra)
	}
	if o.RootCap < 1 {
		return nil, st, fmt.Errorf("root cap must be >= 1, got %d", o.RootCap)
	}
	if o.PieceNodes < 1 {
		return nil, st, fmt.Errorf("piece node target must be >= 1, got %d", o.PieceNodes)
	}
	if !(o.ChunkSecs > 0) || math.IsInf(o.ChunkSecs, 0) {
		return nil, st, fmt.Errorf("chunk seconds must be a positive finite number, got %v", o.ChunkSecs)
	}
	if o.MaxRows < 1 {
		return nil, st, fmt.Errorf("max rows per chunk must be >= 1, got %d", o.MaxRows)
	}
	if o.MinBase < 0 || o.MinPerSec < 0 {
		return nil, st, fmt.Errorf("minimization node budgets must be >= 0 (base=%d per_sec=%d)", o.MinBase, o.MinPerSec)
	}
	if o.TableNodeLimit < 0 {
		return nil, st, fmt.Errorf("table node limit must be >= 0, got %d", o.TableNodeLimit)
	}
	if o.TargetLimit < 0 {
		return nil, st, fmt.Errorf("target node limit must be >= 0, got %d", o.TargetLimit)
	}
	if o.Hi >= o.Lo {
		if o.Lo < 1 || o.Hi > 10 {
			return nil, st, fmt.Errorf("table levels must be in 1..10 when hi >= lo (got hi=%d lo=%d)", o.Hi, o.Lo)
		}
		if o.TableCap < 0 {
			return nil, st, fmt.Errorf("table cap must be >= 0, got %d", o.TableCap)
		}
		if o.TableMaxL < 0 || o.TableMaxL > MaxBound {
			return nil, st, fmt.Errorf("table max L must be in 0..%d, got %d", MaxBound, o.TableMaxL)
		}
	}
	if o.MaxSpecial < 0 {
		return nil, st, fmt.Errorf("max-special must be >= 0, got %d", o.MaxSpecial)
	}
	if len(o.SpecialZs) > 64 {
		return nil, st, fmt.Errorf("too many special restrictions (%d > 64)", len(o.SpecialZs))
	}
	if len(o.SpecialZs) > 0 || o.MaxSpecial > 0 {
		if o.SpecialL < 1 || o.SpecialL > MaxBound {
			return nil, st, fmt.Errorf("special L=%d out of range 1..%d", o.SpecialL, MaxBound)
		}
		if o.SpecialCap < 1 {
			return nil, st, fmt.Errorf("special cap must be >= 1, got %d", o.SpecialCap)
		}
	}
	if len(o.SpecialZs) > 0 {
		seen := map[int64]bool{}
		for _, z := range o.SpecialZs {
			if !ValidZ(z) || z == 0 {
				return nil, st, fmt.Errorf("invalid special restriction Z=%d", z)
			}
			if seen[z] {
				return nil, st, fmt.Errorf("duplicate special restriction Z=%d", z)
			}
			seen[z] = true
		}
	}

	g := ParseGraph(o.Edges)
	free := o.Free
	if len(free) == 0 {
		var err error
		free, err = SelectFree64(g, o.FreeStrategy, o.FreeSeed)
		if err != nil {
			return nil, st, err
		}
	} else if err := ValidateFree(g, free); err != nil {
		return nil, st, err
	}
	st.Free = append([]int(nil), free...)

	k, _, err := KernelFor(o.Edges, free)
	if err != nil {
		return nil, st, err
	}
	if t == nil {
		t = NewTable()
	}

	if o.Hi >= o.Lo {
		tCap := o.TableCap
		if tCap == 0 {
			tCap = 16
		}
		tMaxL := o.TableMaxL
		if tMaxL == 0 {
			tMaxL = MaxBound
		}
		if err := k.BuildLevels(t, LevelOpts{
			Hi:        o.Hi,
			Lo:        o.Lo,
			Cap:       tCap,
			MaxL:      tMaxL,
			NodeLimit: o.TableNodeLimit,
			Workers:   o.Workers,
			Log:       o.Log,
		}); err != nil {
			return nil, st, err
		}
	}

	// Build a shallow working copy of t under t.mu so adding verified special plans
	// for root hint selection never mutates caller's table entries or races.
	rootT := NewTable()
	t.mu.Lock()
	for z, e := range t.E {
		rootT.E[z] = &Entry{Z: e.Z, L: e.L, H: append([]int64(nil), e.H...), Secs: e.Secs}
	}
	t.mu.Unlock()

	var specialPlans []*Plan
	if len(o.SpecialZs) > 0 {
		for _, z := range o.SpecialZs {
			p, err := k.ProveTarget(t, TargetOpts{
				Z:          z,
				L:          o.SpecialL,
				Cap:        o.SpecialCap,
				Extra:      o.Extra,
				PieceNodes: o.PieceNodes,
				Workers:    o.Workers,
				NodeLimit:  o.TargetLimit,
				Log:        o.Log,
			})
			if err != nil {
				return nil, st, fmt.Errorf("special Z=%d L=%d: %w", z, o.SpecialL, err)
			}
			if !p.Stats.AllFalse || !p.Stats.CvT {
				return nil, st, fmt.Errorf("special Z=%d L=%d failed verification (all_false=%v cvT=%v): %w",
					z, o.SpecialL, p.Stats.AllFalse, p.Stats.CvT, ErrNotProvable)
			}
			specialPlans = append(specialPlans, p)
			st.SpecialZs = append(st.SpecialZs, z)
			if err := rootT.Put(&Entry{Z: p.Z, L: p.L}); err != nil {
				return nil, st, err
			}
		}
	} else if o.MaxSpecial > 0 {
		wantCands := 20
		if o.MaxSpecial < 10 {
			wantCands = o.MaxSpecial * 2
		}
		candZs := SelectSpecialZs(k, t, o.SpecialL, o.Extra, wantCands)
		for _, z := range candZs {
			if len(specialPlans) >= o.MaxSpecial {
				break
			}
			p, err := k.ProveTarget(t, TargetOpts{
				Z:          z,
				L:          o.SpecialL,
				Cap:        o.SpecialCap,
				Extra:      o.Extra,
				PieceNodes: o.PieceNodes,
				Workers:    o.Workers,
				NodeLimit:  o.TargetLimit,
				Log:        o.Log,
			})
			if err != nil {
				if errors.Is(err, ErrNotProvable) || errors.Is(err, ErrBudgetExhausted) {
					continue
				}
				return nil, st, fmt.Errorf("special Z=%d L=%d: %w", z, o.SpecialL, err)
			}
			if !p.Stats.AllFalse || !p.Stats.CvT {
				continue
			}
			specialPlans = append(specialPlans, p)
			st.SpecialZs = append(st.SpecialZs, z)
			if err := rootT.Put(&Entry{Z: p.Z, L: p.L}); err != nil {
				return nil, st, err
			}
		}
	}
	st.SpecialProved = len(specialPlans)

	rootPlan, err := k.ProveTarget(rootT, TargetOpts{
		Z:          0,
		L:          RootBound,
		Cap:        o.RootCap,
		Extra:      o.Extra,
		PieceNodes: o.PieceNodes,
		Workers:    o.Workers,
		NodeLimit:  o.TargetLimit,
		Log:        o.Log,
	})
	if err != nil {
		return nil, st, fmt.Errorf("root Z=0 L=%d: %w", RootBound, err)
	}
	if !rootPlan.Stats.AllFalse || !rootPlan.Stats.CvT {
		return nil, st, fmt.Errorf("root Z=0 L=%d failed verification (all_false=%v cvT=%v): %w",
			RootBound, rootPlan.Stats.AllFalse, rootPlan.Stats.CvT, ErrNotProvable)
	}
	st.RootPieces = rootPlan.Stats.Pieces
	st.RootNodes = rootPlan.Stats.PieceNodes

	spec, specSt, err := k.AssembleSpec(t, SpecOpts{
		Unit:      o.Unit,
		Edges:     o.Edges,
		Free:      free,
		Plans:     specialPlans,
		Root:      rootPlan,
		ChunkSecs: o.ChunkSecs,
		MaxRows:   o.MaxRows,
		Minimize:  o.Minimize,
		Workers:   o.Workers,
		MinBase:   o.MinBase,
		MinPerSec: o.MinPerSec,
	})
	if err != nil {
		return nil, st, err
	}
	if err := verifySpecChunks(k, spec, o.TargetLimit, o.Workers); err != nil {
		return nil, st, err
	}
	st.Spec = specSt
	st.TotalSecs = nonNegSecs(tStart)
	return spec, st, nil
}

// verifySpecChunks re-verifies every emitted table-chunk row against the current
// kernel k so stale or mismatched table-cache entries cannot pass into a Spec
// even when Minimize is false.
func verifySpecChunks(k *K, sp *Spec, nodeLimit int64, workers int) error {
	bounds := make(map[int64]int)
	var rows []Row
	for _, ch := range sp.Chunks {
		for _, r := range ch.Rows {
			bounds[r.E.Z] = r.E.L
			rows = append(rows, r)
		}
	}
	if len(rows) == 0 {
		return nil
	}
	errs := make([]error, len(rows))
	parFor(len(rows), workers, func(i int) {
		r := rows[i]
		Q := make([]Pair, len(r.Hints))
		for j, h := range r.Hints {
			L, ok := bounds[h]
			if !ok {
				errs[i] = fmt.Errorf("cached row Z=%d references missing hint Z=%d", r.E.Z, h)
				return
			}
			Q[j] = Pair{Z: h, L: L}
		}
		ok, _, ab := k.Bounded(nodeLimit, func(c *K) bool { return c.OkR(nil, Q, r.E) })
		if ab {
			errs[i] = fmt.Errorf("cached row Z=%d L=%d: %w", r.E.Z, r.E.L, ErrBudgetExhausted)
			return
		}
		if !ok {
			errs[i] = fmt.Errorf("cached row Z=%d L=%d failed verification against current graph/free64: %w", r.E.Z, r.E.L, ErrNotProvable)
		}
	})
	for _, err := range errs {
		if err != nil {
			return err
		}
	}
	return nil
}
