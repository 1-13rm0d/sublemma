// Command rect-cover-screen screens finite Boolean matrices for unrestricted
// monochrome rectangle covers, computing area and fooling-set lower bounds,
// exhaustive or budgeted maximal-rectangle counts, and a checked greedy upper
// witness with portable masks for downstream Lean verification.
package main

import (
	"context"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"math/big"
	"math/bits"
	"os"
	"sort"
	"strings"
	"time"

	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
	"github.com/1-13rm0d/sublemma/tools/internal/strictjson"
)

// MatrixSpec is the JSON input schema for rect-cover-screen.
type MatrixSpec struct {
	Matrix           []string `json:"matrix"`
	Target           int      `json:"target"`                      // 0 or 1
	Cap              int      `json:"cap"`                         // target rectangle cap (>= 0)
	OrbitRestriction string   `json:"orbit_restriction,omitempty"` // defaults to "unrestricted"
}

// Rectangle is a checked monochrome rectangle with portable row/col masks.
type Rectangle struct {
	Rows    []int  `json:"rows"`
	Cols    []int  `json:"cols"`
	RowMask string `json:"row_mask"`
	ColMask string `json:"col_mask"`
	Area    int    `json:"area"`
}

// ScreenOptions bounds enumeration and clique search.
type ScreenOptions struct {
	Timeout         time.Duration
	MaxRects        int // <= 0 means unlimited (bounded only by Timeout)
	MaxCliqueNodes  int // <= 0 means unlimited (bounded only by Timeout)
	SkipMaximalEnum bool
}

// ScreenResult is the fail-closed JSON output of rect-cover-screen.
type ScreenResult struct {
	Rows                  int         `json:"rows"`
	Cols                  int         `json:"cols"`
	Target                int         `json:"target"`
	TargetCells           int         `json:"target_cells"`
	Cap                   int         `json:"cap"`
	OrbitRestriction      string      `json:"orbit_restriction"`
	TriageEvidenceOnly    bool        `json:"triage_evidence_only"`
	KernelChecked         bool        `json:"kernel_checked"`
	Verdict               string      `json:"verdict"` // "WITHIN_CAP" | "EXCEEDED_CAP" | "UNDECIDED"
	MaximalRectCount      int         `json:"maximal_rect_count"`
	MaximalRectCountExact bool        `json:"maximal_rect_count_exact"`
	MaxRectArea           int         `json:"max_rect_area"`
	MaxRectAreaExact      bool        `json:"max_rect_area_exact"`
	MaxAreaWitness        *Rectangle  `json:"max_area_witness,omitempty"`
	AreaLowerBound        int         `json:"area_lower_bound"`
	AreaLowerBoundExact   bool        `json:"area_lower_bound_exact"`
	FoolingLowerBound     int         `json:"fooling_lower_bound"`
	FoolingBoundExact     bool        `json:"fooling_bound_exact"`
	FoolingWitness        [][2]int    `json:"fooling_witness,omitempty"`
	BestExactLowerBound   int         `json:"best_exact_lower_bound"`
	UpperWitnessSize      int         `json:"upper_witness_size"`
	UpperWitnessVerified  bool        `json:"upper_witness_verified"`
	UpperWitness          []Rectangle `json:"upper_witness,omitempty"`
	CliqueNodesVisited    int         `json:"clique_nodes_visited"`
	ElapsedMS             int64       `json:"elapsed_ms"`
}

type boolMatrix struct {
	rows   int
	cols   int
	target byte // '0' or '1'
	grid   [][]bool
}

func parseMatrixSpec(spec MatrixSpec) (boolMatrix, error) {
	if len(spec.Matrix) == 0 {
		return boolMatrix{}, errors.New("matrix must have at least one row")
	}
	if spec.Target != 0 && spec.Target != 1 {
		return boolMatrix{}, fmt.Errorf("target must be 0 or 1 (got %d)", spec.Target)
	}
	if spec.Cap < 0 {
		return boolMatrix{}, fmt.Errorf("cap must be >= 0 (got %d)", spec.Cap)
	}
	cols := len(spec.Matrix[0])
	if cols == 0 {
		return boolMatrix{}, errors.New("matrix rows must be non-empty")
	}
	targetCh := byte('0')
	if spec.Target == 1 {
		targetCh = '1'
	}
	grid := make([][]bool, len(spec.Matrix))
	for r, line := range spec.Matrix {
		if len(line) != cols {
			return boolMatrix{}, fmt.Errorf("row %d length %d != %d", r, len(line), cols)
		}
		row := make([]bool, cols)
		for c := 0; c < cols; c++ {
			ch := line[c]
			if ch != '0' && ch != '1' {
				return boolMatrix{}, fmt.Errorf("invalid char %q at (%d,%d)", ch, r, c)
			}
			row[c] = (ch == targetCh)
		}
		grid[r] = row
	}
	return boolMatrix{rows: len(spec.Matrix), cols: cols, target: targetCh, grid: grid}, nil
}

func formatHexMask(indices []int) string {
	var v big.Int
	for _, idx := range indices {
		v.SetBit(&v, idx, 1)
	}
	return "0x" + v.Text(16)
}

func makeRectangle(rows, cols []int) Rectangle {
	rc := append([]int(nil), rows...)
	cc := append([]int(nil), cols...)
	sort.Ints(rc)
	sort.Ints(cc)
	return Rectangle{
		Rows:    rc,
		Cols:    cc,
		RowMask: formatHexMask(rc),
		ColMask: formatHexMask(cc),
		Area:    len(rc) * len(cc),
	}
}

// VerifyRectangle checks that rect is non-empty, in bounds, strictly sorted/unique,
// and contains only target cells.
func VerifyRectangle(m boolMatrix, rect Rectangle) error {
	if len(rect.Rows) == 0 || len(rect.Cols) == 0 {
		return errors.New("rectangle must have at least one row and one column")
	}
	for i, r := range rect.Rows {
		if r < 0 || r >= m.rows {
			return fmt.Errorf("row %d out of range [0, %d)", r, m.rows)
		}
		if i > 0 && rect.Rows[i-1] >= r {
			return fmt.Errorf("rows not strictly increasing at index %d", i)
		}
	}
	for i, c := range rect.Cols {
		if c < 0 || c >= m.cols {
			return fmt.Errorf("col %d out of range [0, %d)", c, m.cols)
		}
		if i > 0 && rect.Cols[i-1] >= c {
			return fmt.Errorf("cols not strictly increasing at index %d", i)
		}
	}
	for _, r := range rect.Rows {
		for _, c := range rect.Cols {
			if !m.grid[r][c] {
				return fmt.Errorf("rectangle covers forbidden cell (%d,%d)", r, c)
			}
		}
	}
	if rect.Area != len(rect.Rows)*len(rect.Cols) {
		return fmt.Errorf("rectangle area %d != %d", rect.Area, len(rect.Rows)*len(rect.Cols))
	}
	return nil
}

// VerifyCover checks that every rectangle is valid and their union covers every target cell.
func VerifyCover(m boolMatrix, cover []Rectangle) error {
	covered := make([][]bool, m.rows)
	for r := 0; r < m.rows; r++ {
		covered[r] = make([]bool, m.cols)
	}
	for i, rect := range cover {
		if err := VerifyRectangle(m, rect); err != nil {
			return fmt.Errorf("rectangle %d: %w", i, err)
		}
		for _, r := range rect.Rows {
			for _, c := range rect.Cols {
				covered[r][c] = true
			}
		}
	}
	for r := 0; r < m.rows; r++ {
		for c := 0; c < m.cols; c++ {
			if m.grid[r][c] && !covered[r][c] {
				return fmt.Errorf("target cell (%d,%d) not covered", r, c)
			}
		}
	}
	return nil
}

// VerifyFoolingSet checks that all cells are target cells and pairwise incompatible.
func VerifyFoolingSet(m boolMatrix, cells [][2]int) error {
	for i, a := range cells {
		if a[0] < 0 || a[0] >= m.rows || a[1] < 0 || a[1] >= m.cols {
			return fmt.Errorf("fooling cell %d (%d,%d) out of range", i, a[0], a[1])
		}
		if !m.grid[a[0]][a[1]] {
			return fmt.Errorf("fooling cell %d (%d,%d) is not target color", i, a[0], a[1])
		}
	}
	for i, a := range cells {
		for j := i + 1; j < len(cells); j++ {
			b := cells[j]
			if m.grid[a[0]][b[1]] && m.grid[b[0]][a[1]] {
				return fmt.Errorf("fooling cells (%d,%d) and (%d,%d) are compatible", a[0], a[1], b[0], b[1])
			}
		}
	}
	return nil
}

// bitset operations over []uint64 words.
type bitset []uint64

func newBitset(n int) bitset {
	return make(bitset, (n+63)/64)
}

func (b bitset) set(i int)       { b[i>>6] |= 1 << uint(i&63) }
func (b bitset) test(i int) bool { return (b[i>>6] & (1 << uint(i&63))) != 0 }

func (b bitset) isZero() bool {
	for _, w := range b {
		if w != 0 {
			return false
		}
	}
	return true
}

func (b bitset) clear() {
	clear(b)
}

func (b bitset) intersects(o bitset) bool {
	for i, w := range b {
		if w&o[i] != 0 {
			return true
		}
	}
	return false
}

func (b bitset) count() int {
	n := 0
	for _, w := range b {
		n += bits.OnesCount64(w)
	}
	return n
}

func (b bitset) subsetOf(other bitset) bool {
	for i, w := range b {
		if (w &^ other[i]) != 0 {
			return false
		}
	}
	return true
}

func (b bitset) toIndices() []int {
	var out []int
	for wi, w := range b {
		for w != 0 {
			tz := bits.TrailingZeros64(w)
			out = append(out, wi*64+tz)
			w &= w - 1
		}
	}
	return out
}

// enumerateMaximalRectangles uses Kuznetsov's Close-by-One (CbO) canonical DFS
// to visit every distinct maximal target-color rectangle exactly once.
func enumerateMaximalRectangles(ctx context.Context, m boolMatrix, maxRects int) (count int, exact bool, bestArea int, bestRect *Rectangle) {
	rowMasks := make([]bitset, m.rows)
	for r := 0; r < m.rows; r++ {
		bm := newBitset(m.cols)
		for c := 0; c < m.cols; c++ {
			if m.grid[r][c] {
				bm.set(c)
			}
		}
		rowMasks[r] = bm
	}
	allCols := newBitset(m.cols)
	for c := 0; c < m.cols; c++ {
		allCols.set(c)
	}

	words := len(allCols)
	exact = true
	steps := 0

	var bestR, bestC bitset
	record := func(rMask, cMask bitset) {
		count++
		area := rMask.count() * cMask.count()
		if area > bestArea {
			bestArea = area
			bestR = append(bitset(nil), rMask...)
			bestC = append(bitset(nil), cMask...)
		}
	}

	var dfs func(rMask, cMask bitset, startRow int) bool
	dfs = func(rMask, cMask bitset, startRow int) bool {
		for r := startRow; r < m.rows; r++ {
			if rMask.test(r) {
				continue
			}
			steps++
			if steps&1023 == 0 && ctx.Err() != nil {
				exact = false
				return false
			}
			// Intersect cMask with rowMasks[r].
			cNew := make(bitset, words)
			nonZero := false
			for i := 0; i < words; i++ {
				v := cMask[i] & rowMasks[r][i]
				cNew[i] = v
				if v != 0 {
					nonZero = true
				}
			}
			if !nonZero {
				continue
			}
			// Canonicality check: no row i < r outside rMask may contain cNew.
			canonical := true
			for i := 0; i < r; i++ {
				if !rMask.test(i) && cNew.subsetOf(rowMasks[i]) {
					canonical = false
					break
				}
			}
			if !canonical {
				continue
			}
			if maxRects > 0 && count >= maxRects {
				exact = false
				return false
			}
			// Closure: include all rows i >= r containing cNew.
			rNew := append(bitset(nil), rMask...)
			rNew.set(r)
			for i := r + 1; i < m.rows; i++ {
				if !rNew.test(i) && cNew.subsetOf(rowMasks[i]) {
					rNew.set(i)
				}
			}
			record(rNew, cNew)
			if !dfs(rNew, cNew, r+1) {
				return false
			}
		}
		return true
	}

	// Top concept: rows that are all target-color across every column.
	r0 := newBitset(m.rows)
	for r := 0; r < m.rows; r++ {
		if allCols.subsetOf(rowMasks[r]) {
			r0.set(r)
		}
	}
	if !r0.isZero() {
		if maxRects > 0 && count >= maxRects {
			exact = false
		} else {
			record(r0, allCols)
		}
	}
	if exact {
		dfs(r0, allCols, 0)
	}
	if bestArea > 0 {
		rect := makeRectangle(bestR.toIndices(), bestC.toIndices())
		bestRect = &rect
	}
	return count, exact, bestArea, bestRect
}

// findMaxFoolingSet finds a maximum clique in the target-cell incompatibility
// graph using greedy-coloring branch-and-bound.
func findMaxFoolingSet(ctx context.Context, m boolMatrix, maxNodes int) (witness [][2]int, exact bool, nodesVisited int) {
	if ctx.Err() != nil {
		return nil, false, 0
	}
	var cells [][2]int
	for r := 0; r < m.rows; r++ {
		for c := 0; c < m.cols; c++ {
			if m.grid[r][c] {
				cells = append(cells, [2]int{r, c})
			}
		}
	}
	n := len(cells)
	if n == 0 {
		return nil, true, 0
	}
	const maxFoolingGraphCells = 4096
	if n > maxFoolingGraphCells {
		// Avoid quadratic memory blow-up on huge matrices; return a valid 1-cell witness with exact=false.
		return [][2]int{cells[0]}, false, 0
	}

	// Build bitset adjacency matrix for incompatibility graph.
	adj := make([]bitset, n)
	for i := 0; i < n; i++ {
		if i&63 == 0 && ctx.Err() != nil {
			return nil, false, 0
		}
		adj[i] = newBitset(n)
	}
	for i := 0; i < n; i++ {
		if ctx.Err() != nil {
			return nil, false, 0
		}
		ai := cells[i]
		for j := i + 1; j < n; j++ {
			if j&255 == 0 && ctx.Err() != nil {
				return nil, false, 0
			}
			aj := cells[j]
			if !m.grid[ai[0]][aj[1]] || !m.grid[aj[0]][ai[1]] {
				adj[i].set(j)
				adj[j].set(i)
			}
		}
	}

	// Initial ordering by descending degree improves coloring bounds.
	order := make([]int, n)
	deg := make([]int, n)
	for i := 0; i < n; i++ {
		order[i] = i
		deg[i] = adj[i].count()
	}
	sort.Slice(order, func(i, j int) bool {
		if deg[order[i]] != deg[order[j]] {
			return deg[order[i]] > deg[order[j]]
		}
		return order[i] < order[j]
	})

	exact = true
	var best []int
	var cur []int

	// Reusable color-class buffers for greedy sequential coloring.
	var colorClasses [][]int
	var classBits []bitset
	// Per-depth scratch buffers for expand recursion.
	var vertBufs, boundBufs, nextBufs [][]int

	// Greedy sequential coloring of candidate slice `cand`, returning vertices
	// ordered by color class and their corresponding color upper bounds (1-based).
	colorSort := func(depth int, cand []int) ([]int, []int, bool) {
		k := len(cand)
		for len(vertBufs) <= depth {
			vertBufs = append(vertBufs, nil)
			boundBufs = append(boundBufs, nil)
			nextBufs = append(nextBufs, nil)
		}
		verts := vertBufs[depth][:0]
		bounds := boundBufs[depth][:0]
		if cap(verts) < k {
			verts = make([]int, 0, k)
			bounds = make([]int, 0, k)
		}
		numColors := 0
		for idx, v := range cand {
			if idx&31 == 0 && ctx.Err() != nil {
				return nil, nil, false
			}
			placed := false
			for ci := 0; ci < numColors; ci++ {
				if !adj[v].intersects(classBits[ci]) {
					colorClasses[ci] = append(colorClasses[ci], v)
					classBits[ci].set(v)
					placed = true
					break
				}
			}
			if !placed {
				if numColors == len(colorClasses) {
					colorClasses = append(colorClasses, make([]int, 0, 8))
					classBits = append(classBits, newBitset(n))
				} else {
					colorClasses[numColors] = colorClasses[numColors][:0]
					classBits[numColors].clear()
				}
				colorClasses[numColors] = append(colorClasses[numColors], v)
				classBits[numColors].set(v)
				numColors++
			}
		}
		for ci := 0; ci < numColors; ci++ {
			cBound := ci + 1
			for _, v := range colorClasses[ci] {
				verts = append(verts, v)
				bounds = append(bounds, cBound)
			}
		}
		vertBufs[depth] = verts
		boundBufs[depth] = bounds
		return verts, bounds, true
	}

	var expand func(depth int, cand []int) bool
	expand = func(depth int, cand []int) bool {
		if len(cand) == 0 {
			if len(cur) > len(best) {
				best = append(best[:0], cur...)
			}
			return true
		}
		if ctx.Err() != nil {
			exact = false
			return false
		}
		verts, bounds, ok := colorSort(depth, cand)
		if !ok {
			exact = false
			return false
		}
		for i := len(verts) - 1; i >= 0; i-- {
			if len(cur)+bounds[i] <= len(best) {
				return true
			}
			if (maxNodes > 0 && nodesVisited >= maxNodes) || (nodesVisited&255 == 0 && ctx.Err() != nil) {
				exact = false
				return false
			}
			nodesVisited++
			v := verts[i]
			cur = append(cur, v)
			next := nextBufs[depth][:0]
			if cap(next) < i {
				next = make([]int, 0, i)
			}
			for j := 0; j < i; j++ {
				u := verts[j]
				if adj[v].test(u) {
					next = append(next, u)
				}
			}
			nextBufs[depth] = next
			if len(next) == 0 {
				if len(cur) > len(best) {
					best = append(best[:0], cur...)
				}
			} else if !expand(depth+1, next) {
				cur = cur[:len(cur)-1]
				return false
			}
			cur = cur[:len(cur)-1]
		}
		return true
	}

	if ctx.Err() != nil {
		return nil, false, 0
	}
	expand(0, order)
	out := make([][2]int, len(best))
	for i, idx := range best {
		out[i] = cells[idx]
	}
	sort.Slice(out, func(i, j int) bool {
		if out[i][0] != out[j][0] {
			return out[i][0] < out[j][0]
		}
		return out[i][1] < out[j][1]
	})
	return out, exact, nodesVisited
}

// greedyCover constructs a valid monochrome rectangle cover by repeatedly
// growing a maximal target-color rectangle maximizing uncovered target cells.
// Returns (cover, completed); if ctx expires, returns (nil, false).
func greedyCover(ctx context.Context, m boolMatrix) ([]Rectangle, bool) {
	uncovered := make([][]bool, m.rows)
	remaining := 0
	for r := 0; r < m.rows; r++ {
		uncovered[r] = make([]bool, m.cols)
		for c := 0; c < m.cols; c++ {
			if m.grid[r][c] {
				uncovered[r][c] = true
				remaining++
			}
		}
	}
	if remaining == 0 {
		return nil, true
	}

	rowMasks := make([]bitset, m.rows)
	for r := 0; r < m.rows; r++ {
		bm := newBitset(m.cols)
		for c := 0; c < m.cols; c++ {
			if m.grid[r][c] {
				bm.set(c)
			}
		}
		rowMasks[r] = bm
	}
	colMasks := make([]bitset, m.cols)
	for c := 0; c < m.cols; c++ {
		bm := newBitset(m.rows)
		for r := 0; r < m.rows; r++ {
			if m.grid[r][c] {
				bm.set(r)
			}
		}
		colMasks[c] = bm
	}

	wordsC := len(rowMasks[0])
	wordsR := len(colMasks[0])

	var cover []Rectangle
	for remaining > 0 {
		if ctx.Err() != nil {
			return nil, false
		}
		bestGain := -1
		var bestRows, bestCols []int

		// Try row-seeded greedy extension for each row with an uncovered cell.
		for r0 := 0; r0 < m.rows; r0++ {
			if ctx.Err() != nil {
				return nil, false
			}
			hasUnc := false
			for c := 0; c < m.cols; c++ {
				if uncovered[r0][c] {
					hasUnc = true
					break
				}
			}
			if !hasUnc {
				continue
			}
			curCols := append(bitset(nil), rowMasks[r0]...)
			curRows := []int{r0}
			inRow := make([]bool, m.rows)
			inRow[r0] = true

			evalGain := func(rows []int, cMask bitset) (int, bool) {
				g := 0
				cols := cMask.toIndices()
				for i, r := range rows {
					if i&15 == 0 && ctx.Err() != nil {
						return 0, false
					}
					for _, c := range cols {
						if uncovered[r][c] {
							g++
						}
					}
				}
				return g, true
			}
			curGain, ok := evalGain(curRows, curCols)
			if !ok {
				return nil, false
			}
			for {
				if ctx.Err() != nil {
					return nil, false
				}
				nextRow := -1
				nextGain := curGain
				var nextCols bitset
				for r := 0; r < m.rows; r++ {
					if r&15 == 0 && ctx.Err() != nil {
						return nil, false
					}
					if inRow[r] {
						continue
					}
					inter := make(bitset, wordsC)
					nz := false
					for i := 0; i < wordsC; i++ {
						v := curCols[i] & rowMasks[r][i]
						inter[i] = v
						if v != 0 {
							nz = true
						}
					}
					if !nz {
						continue
					}
					candRows := append(curRows, r)
					g, ok := evalGain(candRows, inter)
					if !ok {
						return nil, false
					}
					if g > nextGain {
						nextGain = g
						nextRow = r
						nextCols = inter
					}
				}
				if nextRow < 0 {
					break
				}
				curRows = append(curRows, nextRow)
				inRow[nextRow] = true
				curCols = nextCols
				curGain = nextGain
			}
			// Close rows: add any other row containing curCols.
			for r := 0; r < m.rows; r++ {
				if !inRow[r] && curCols.subsetOf(rowMasks[r]) {
					curRows = append(curRows, r)
					inRow[r] = true
				}
			}
			curGain, ok = evalGain(curRows, curCols)
			if !ok {
				return nil, false
			}
			if curGain > bestGain {
				bestGain = curGain
				bestRows = curRows
				bestCols = curCols.toIndices()
			}
		}

		// Also try col-seeded greedy extension for symmetry.
		for c0 := 0; c0 < m.cols; c0++ {
			if ctx.Err() != nil {
				return nil, false
			}
			hasUnc := false
			for r := 0; r < m.rows; r++ {
				if uncovered[r][c0] {
					hasUnc = true
					break
				}
			}
			if !hasUnc {
				continue
			}
			curRows := append(bitset(nil), colMasks[c0]...)
			curCols := []int{c0}
			inCol := make([]bool, m.cols)
			inCol[c0] = true

			evalGain := func(rMask bitset, cols []int) (int, bool) {
				g := 0
				rows := rMask.toIndices()
				for i, r := range rows {
					if i&15 == 0 && ctx.Err() != nil {
						return 0, false
					}
					for _, c := range cols {
						if uncovered[r][c] {
							g++
						}
					}
				}
				return g, true
			}
			curGain, ok := evalGain(curRows, curCols)
			if !ok {
				return nil, false
			}
			for {
				if ctx.Err() != nil {
					return nil, false
				}
				nextCol := -1
				nextGain := curGain
				var nextRows bitset
				for c := 0; c < m.cols; c++ {
					if c&15 == 0 && ctx.Err() != nil {
						return nil, false
					}
					if inCol[c] {
						continue
					}
					inter := make(bitset, wordsR)
					nz := false
					for i := 0; i < wordsR; i++ {
						v := curRows[i] & colMasks[c][i]
						inter[i] = v
						if v != 0 {
							nz = true
						}
					}
					if !nz {
						continue
					}
					candCols := append(curCols, c)
					g, ok := evalGain(inter, candCols)
					if !ok {
						return nil, false
					}
					if g > nextGain {
						nextGain = g
						nextCol = c
						nextRows = inter
					}
				}
				if nextCol < 0 {
					break
				}
				curCols = append(curCols, nextCol)
				inCol[nextCol] = true
				curRows = nextRows
				curGain = nextGain
			}
			for c := 0; c < m.cols; c++ {
				if !inCol[c] && curRows.subsetOf(colMasks[c]) {
					curCols = append(curCols, c)
					inCol[c] = true
				}
			}
			curGain, ok = evalGain(curRows, curCols)
			if !ok {
				return nil, false
			}
			if curGain > bestGain {
				bestGain = curGain
				bestRows = curRows.toIndices()
				bestCols = curCols
			}
		}

		rect := makeRectangle(bestRows, bestCols)
		cover = append(cover, rect)
		for _, r := range rect.Rows {
			for _, c := range rect.Cols {
				if uncovered[r][c] {
					uncovered[r][c] = false
					remaining--
				}
			}
		}
	}
	return cover, true
}

// ScreenMatrix runs the full rectangle-cover pre-lease screen on spec.
func ScreenMatrix(ctx context.Context, spec MatrixSpec, opts ScreenOptions) (ScreenResult, error) {
	start := time.Now()
	m, err := parseMatrixSpec(spec)
	if err != nil {
		return ScreenResult{}, err
	}
	orbit := spec.OrbitRestriction
	if orbit == "" {
		orbit = "unrestricted"
	} else if orbit != "unrestricted" {
		return ScreenResult{}, fmt.Errorf("unsupported orbit_restriction %q: only \"unrestricted\" is supported", orbit)
	}

	targetCells := 0
	for r := 0; r < m.rows; r++ {
		for c := 0; c < m.cols; c++ {
			if m.grid[r][c] {
				targetCells++
			}
		}
	}

	res := ScreenResult{
		Rows:               m.rows,
		Cols:               m.cols,
		Target:             spec.Target,
		TargetCells:        targetCells,
		Cap:                spec.Cap,
		OrbitRestriction:   orbit,
		TriageEvidenceOnly: true,
		KernelChecked:      false,
		Verdict:            "UNDECIDED",
	}

	if targetCells == 0 {
		res.MaximalRectCountExact = true
		res.MaxRectAreaExact = true
		res.AreaLowerBoundExact = true
		res.FoolingBoundExact = true
		res.UpperWitnessVerified = true
		res.Verdict = "WITHIN_CAP"
		res.ElapsedMS = time.Since(start).Milliseconds()
		return res, nil
	}

	if opts.Timeout > 0 {
		var cancel context.CancelFunc
		ctx, cancel = context.WithTimeout(ctx, opts.Timeout)
		defer cancel()
	}

	// 1. Maximal rectangle enumeration (area bound + count).
	if !opts.SkipMaximalEnum {
		cnt, exact, maxArea, maxWitness := enumerateMaximalRectangles(ctx, m, opts.MaxRects)
		res.MaximalRectCount = cnt
		res.MaximalRectCountExact = exact
		res.MaxRectArea = maxArea
		res.MaxRectAreaExact = exact
		if maxWitness != nil {
			if err := VerifyRectangle(m, *maxWitness); err != nil {
				return ScreenResult{}, fmt.Errorf("internal error: max-area witness failed verification: %w", err)
			}
			res.MaxAreaWitness = maxWitness
		}
		if exact && maxArea > 0 {
			res.AreaLowerBound = (targetCells + maxArea - 1) / maxArea
			res.AreaLowerBoundExact = true
		}
	}

	// 2. Fooling-set maximum clique bound.
	fooling, foolingExact, nodes := findMaxFoolingSet(ctx, m, opts.MaxCliqueNodes)
	if err := VerifyFoolingSet(m, fooling); err != nil {
		return ScreenResult{}, fmt.Errorf("internal error: fooling set failed verification: %w", err)
	}
	res.FoolingLowerBound = len(fooling)
	res.FoolingBoundExact = foolingExact
	res.FoolingWitness = fooling
	res.CliqueNodesVisited = nodes

	// Every verified fooling set is a valid lower bound (even if max-clique hit its budget).
	bestLB := res.FoolingLowerBound
	if res.AreaLowerBoundExact && res.AreaLowerBound > bestLB {
		bestLB = res.AreaLowerBound
	}
	res.BestExactLowerBound = bestLB

	// 3. Greedy unrestricted upper witness (always independently verified).
	if cover, completed := greedyCover(ctx, m); completed {
		if err := VerifyCover(m, cover); err != nil {
			return ScreenResult{}, fmt.Errorf("internal error: upper witness failed verification: %w", err)
		}
		res.UpperWitness = cover
		res.UpperWitnessSize = len(cover)
		res.UpperWitnessVerified = true
	}

	// 4. Fail-closed verdict:
	// - EXCEEDED_CAP only when a valid lower bound strictly exceeds cap.
	// - WITHIN_CAP only when a verified upper witness has size <= cap.
	// - UNDECIDED otherwise.
	switch {
	case res.BestExactLowerBound > spec.Cap:
		res.Verdict = "EXCEEDED_CAP"
	case res.UpperWitnessVerified && res.UpperWitnessSize <= spec.Cap:
		res.Verdict = "WITHIN_CAP"
	default:
		res.Verdict = "UNDECIDED"
	}

	res.ElapsedMS = time.Since(start).Milliseconds()
	return res, nil
}

func run(args []string, stdin io.Reader, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("rect-cover-screen", flag.ContinueOnError)
	fs.SetOutput(stderr)
	specPath := fs.String("spec", "", "JSON matrix specification file (- for stdin)")
	timeout := fs.Duration("timeout", 30*time.Second, "total search timeout budget")
	maxRects := fs.Int("max-rects", 0, "maximum maximal rectangles to enumerate (0 = unlimited)")
	maxCliqueNodes := fs.Int("max-clique-nodes", 0, "maximum branch-and-bound nodes in fooling-set clique search (0 = unlimited)")
	skipMaximal := fs.Bool("skip-maximal-enum", false, "skip maximal rectangle enumeration")
	if err := fs.Parse(args); err != nil {
		if err == flag.ErrHelp {
			return 0
		}
		return 2
	}
	if *specPath == "" || fs.NArg() != 0 || *timeout <= 0 || *maxRects < 0 || *maxCliqueNodes < 0 {
		fmt.Fprintln(stderr, "usage: rect-cover-screen -spec FILE|- [-timeout 30s] [-max-rects N] [-max-clique-nodes N] [-skip-maximal-enum]")
		return 2
	}

	var raw []byte
	var err error
	if *specPath == "-" {
		raw, _, _, err = safefile.ReadSpec("-", stdin, strictjson.DefaultMaxBytes)
	} else {
		raw, err = os.ReadFile(*specPath)
	}
	if err != nil {
		fmt.Fprintf(stderr, "rect-cover-screen: read spec: %v\n", err)
		return 2
	}
	if err := checkNoDuplicateJSONKeys(raw); err != nil {
		fmt.Fprintf(stderr, "rect-cover-screen: parse spec: %v\n", err)
		return 2
	}
	var wire struct {
		Matrix           []string `json:"matrix"`
		Target           *int     `json:"target"`
		Cap              *int     `json:"cap"`
		OrbitRestriction string   `json:"orbit_restriction,omitempty"`
	}
	dec := json.NewDecoder(strings.NewReader(string(raw)))
	dec.DisallowUnknownFields()
	if err := dec.Decode(&wire); err != nil {
		fmt.Fprintf(stderr, "rect-cover-screen: parse spec: %v\n", err)
		return 2
	}
	if err := dec.Decode(&struct{}{}); err != io.EOF {
		fmt.Fprintln(stderr, "rect-cover-screen: parse spec: unexpected trailing JSON data")
		return 2
	}
	if wire.Target == nil {
		fmt.Fprintln(stderr, "rect-cover-screen: parse spec: missing required field \"target\"")
		return 2
	}
	if wire.Cap == nil {
		fmt.Fprintln(stderr, "rect-cover-screen: parse spec: missing required field \"cap\"")
		return 2
	}
	spec := MatrixSpec{
		Matrix:           wire.Matrix,
		Target:           *wire.Target,
		Cap:              *wire.Cap,
		OrbitRestriction: wire.OrbitRestriction,
	}

	res, err := ScreenMatrix(context.Background(), spec, ScreenOptions{
		Timeout:         *timeout,
		MaxRects:        *maxRects,
		MaxCliqueNodes:  *maxCliqueNodes,
		SkipMaximalEnum: *skipMaximal,
	})
	if err != nil {
		fmt.Fprintf(stderr, "rect-cover-screen: %v\n", err)
		return 2
	}

	out, err := json.MarshalIndent(res, "", "  ")
	if err != nil {
		fmt.Fprintf(stderr, "rect-cover-screen: marshal: %v\n", err)
		return 2
	}
	out = append(out, '\n')
	if _, err := stdout.Write(out); err != nil {
		fmt.Fprintf(stderr, "rect-cover-screen: write stdout: %v\n", err)
		return 2
	}
	return 0
}

func checkNoDuplicateJSONKeys(raw []byte) error {
	dec := json.NewDecoder(strings.NewReader(string(raw)))
	var walk func() error
	walk = func() error {
		tok, err := dec.Token()
		if err != nil {
			return err
		}
		delim, ok := tok.(json.Delim)
		if !ok {
			return nil
		}
		switch delim {
		case '{':
			seen := map[string]bool{}
			for dec.More() {
				kTok, err := dec.Token()
				if err != nil {
					return err
				}
				key, ok := kTok.(string)
				if !ok {
					return fmt.Errorf("expected string key, got %T", kTok)
				}
				if seen[key] {
					return fmt.Errorf("duplicate JSON key %q", key)
				}
				seen[key] = true
				if err := walk(); err != nil {
					return err
				}
			}
			_, err := dec.Token() // closing '}'
			return err
		case '[':
			for dec.More() {
				if err := walk(); err != nil {
					return err
				}
			}
			_, err := dec.Token() // closing ']'
			return err
		}
		return nil
	}
	return walk()
}

func main() {
	os.Exit(run(os.Args[1:], os.Stdin, os.Stdout, os.Stderr))
}
