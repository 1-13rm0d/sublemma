// Command rectangle-repair finds or excludes a repair with two empty rectangles.
package main

import (
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"

	"github.com/1-13rm0d/sublemma/tools/internal/strictjson"
)

// JSON null must not become a valid index zero, empty row, or optional mask.
type list[T any] []T

func decodeStrict(data []byte, value any) error {
	return strictjson.DecodeBytes(data, value, strictjson.Options{
		DisallowUnknownFields: true,
	})
}

func (items *list[T]) UnmarshalJSON(data []byte) error {
	var values []*T
	if err := decodeStrict(data, &values); err != nil {
		return err
	}
	if values == nil {
		return errors.New("expected an array, got null")
	}
	out := make(list[T], len(values))
	for i, value := range values {
		if value == nil {
			return fmt.Errorf("null array element at index %d", i)
		}
		out[i] = *value
	}
	*items = out
	return nil
}

func (c *cell) UnmarshalJSON(data []byte) error {
	var point struct {
		Row    *int `json:"row"`
		Column *int `json:"column"`
	}
	if err := decodeStrict(data, &point); err != nil {
		return err
	}
	if point.Row == nil || point.Column == nil {
		return errors.New("cycle cell needs integer row and column indices")
	}
	c.Row, c.Column = *point.Row, *point.Column
	return nil
}

type rectangle struct {
	Rows    list[int] `json:"rows"`
	Columns list[int] `json:"columns"`
}

type cell struct {
	Row    int `json:"row"`
	Column int `json:"column"`
}

type problem struct {
	Matrix   list[string]    `json:"matrix"`
	Required list[string]    `json:"required,omitempty"`
	Fixed    list[rectangle] `json:"fixed,omitempty"`
}

type certificate struct {
	Status     string          `json:"status"`
	Rectangles list[rectangle] `json:"rectangles,omitempty"`
	Cycle      list[cell]      `json:"cycle,omitempty"`
}

func dimensions(grid []string, rows, columns int) error {
	if len(grid) != rows {
		return fmt.Errorf("got %d rows, want %d", len(grid), rows)
	}
	for i, row := range grid {
		if len(row) != columns {
			return fmt.Errorf("row %d has width %d, want %d", i, len(row), columns)
		}
		for j := 0; j < columns; j++ {
			if row[j] != '0' && row[j] != '1' {
				return fmt.Errorf("row %d column %d must be 0 or 1", i, j)
			}
		}
	}
	return nil
}

func (p problem) width() int {
	if len(p.Matrix) == 0 {
		return 0
	}
	return len(p.Matrix[0])
}

// mark validates the entire rectangle, including its optional cells.
func (p problem) mark(r rectangle, covered map[cell]bool) error {
	if r.Rows == nil || r.Columns == nil {
		return errors.New("rectangle needs row and column lists")
	}
	for _, col := range r.Columns {
		if col < 0 || col >= p.width() {
			return fmt.Errorf("column %d outside matrix", col)
		}
	}
	for _, row := range r.Rows {
		if row < 0 || row >= len(p.Matrix) {
			return fmt.Errorf("row %d outside matrix", row)
		}
		for _, col := range r.Columns {
			if p.Matrix[row][col] == '1' {
				return fmt.Errorf("rectangle contains forbidden cell (%d, %d)", row, col)
			}
			covered[cell{row, col}] = true
		}
	}
	return nil
}

func (p problem) remaining() ([]cell, error) {
	if p.Matrix == nil {
		return nil, errors.New("matrix is required")
	}
	if err := dimensions(p.Matrix, len(p.Matrix), p.width()); err != nil {
		return nil, fmt.Errorf("matrix: %w", err)
	}
	if p.Required != nil {
		if err := dimensions(p.Required, len(p.Matrix), p.width()); err != nil {
			return nil, fmt.Errorf("required: %w", err)
		}
	}
	covered := make(map[cell]bool)
	for i, r := range p.Fixed {
		if err := p.mark(r, covered); err != nil {
			return nil, fmt.Errorf("fixed rectangle %d: %w", i, err)
		}
	}
	var cells []cell
	for i, row := range p.Matrix {
		for j := 0; j < len(row); j++ {
			if p.Required != nil && p.Required[i][j] == '0' {
				continue
			}
			if row[j] == '1' {
				if p.Required != nil {
					return nil, fmt.Errorf("required cell (%d, %d) is forbidden", i, j)
				}
				continue
			}
			c := cell{i, j}
			if !covered[c] {
				cells = append(cells, c)
			}
		}
	}
	return cells, nil
}

func (p problem) conflict(a, b cell) bool {
	return p.Matrix[a.Row][b.Column] == '1' || p.Matrix[b.Row][a.Column] == '1'
}

// The same-color edge closes the two tree paths at their first common ancestor.
func oddCycle(a, b int, parent []int, vertices []cell) []cell {
	position := make(map[int]int)
	var result []cell
	for i := a; i >= 0; i = parent[i] {
		position[i] = len(result)
		result = append(result, vertices[i])
	}
	var right []cell
	for {
		if n, shared := position[b]; shared {
			result = result[:n+1]
			break
		}
		right = append(right, vertices[b])
		b = parent[b]
	}
	for i := len(right) - 1; i >= 0; i-- {
		result = append(result, right[i])
	}
	return result
}

func hull(points []cell, rows, cols int) rectangle {
	rowUsed, colUsed := make([]bool, rows), make([]bool, cols)
	for _, p := range points {
		rowUsed[p.Row], colUsed[p.Column] = true, true
	}
	var rect rectangle
	for i, used := range rowUsed {
		if used {
			rect.Rows = append(rect.Rows, i)
		}
	}
	for j, used := range colUsed {
		if used {
			rect.Columns = append(rect.Columns, j)
		}
	}
	return rect
}

func (p problem) solve(vertices []cell) certificate {
	color, parent := make([]int, len(vertices)), make([]int, len(vertices))
	for root := range vertices {
		if color[root] != 0 {
			continue
		}
		color[root], parent[root] = 1, -1
		queue := []int{root}
		for len(queue) > 0 {
			u := queue[0]
			queue = queue[1:]
			for v := range vertices {
				if !p.conflict(vertices[u], vertices[v]) {
					continue
				}
				if color[v] == color[u] {
					return certificate{Status: "impossible", Cycle: oddCycle(u, v, parent, vertices)}
				}
				if color[v] == 0 {
					color[v], parent[v] = 3-color[u], u
					queue = append(queue, v)
				}
			}
		}
	}
	result := certificate{Status: "cover"}
	var groups [2][]cell
	for i, c := range vertices {
		groups[color[i]-1] = append(groups[color[i]-1], c)
	}
	for _, group := range groups {
		if len(group) > 0 {
			result.Rectangles = append(result.Rectangles, hull(group, len(p.Matrix), p.width()))
		}
	}
	return result
}

func (p problem) verify(vertices []cell, cert certificate) error {
	switch cert.Status {
	case "cover":
		if len(cert.Rectangles) > 2 || len(cert.Cycle) > 0 {
			return errors.New("a cover certificate may contain at most two new rectangles")
		}
		covered := make(map[cell]bool)
		for i, r := range cert.Rectangles {
			if err := p.mark(r, covered); err != nil {
				return fmt.Errorf("new rectangle %d: %w", i, err)
			}
		}
		for _, v := range vertices {
			if !covered[v] {
				return fmt.Errorf("cell (%d, %d) is uncovered", v.Row, v.Column)
			}
		}
	case "impossible":
		if len(cert.Rectangles) > 0 || len(cert.Cycle) < 3 || len(cert.Cycle)%2 == 0 {
			return errors.New("an obstruction must give a simple odd cycle")
		}
		required := make(map[cell]bool, len(vertices))
		for _, v := range vertices {
			required[v] = true
		}
		for _, v := range cert.Cycle {
			if !required[v] {
				return fmt.Errorf("cycle cell (%d, %d) is repeated or outside the residual", v.Row, v.Column)
			}
			delete(required, v)
		}
		for i, v := range cert.Cycle {
			if !p.conflict(v, cert.Cycle[(i+1)%len(cert.Cycle)]) {
				return fmt.Errorf("cycle edge %d has no forbidden cross cell", i)
			}
		}
	default:
		return fmt.Errorf("unknown certificate status %q", cert.Status)
	}
	return nil
}

func readJSON(path string, dst any) error {
	var input io.Reader = os.Stdin
	if path != "-" {
		file, err := os.Open(path)
		if err != nil {
			return err
		}
		defer file.Close()
		input = file
	}
	return strictjson.DecodeReader(input, dst, strictjson.Options{
		DisallowUnknownFields: true,
		RejectNulls:           true,
	})
}

func run(args []string, output io.Writer) error {
	flags := flag.NewFlagSet("rectangle-repair", flag.ContinueOnError)
	verify := flags.String("verify", "", "check a saved JSON certificate")
	if err := flags.Parse(args); err != nil {
		return err
	}
	verifySet := false
	flags.Visit(func(f *flag.Flag) {
		if f.Name == "verify" {
			verifySet = true
		}
	})
	if verifySet && *verify == "" {
		return errors.New("-verify requires a non-empty certificate path")
	}
	if flags.NArg() != 1 {
		return errors.New("usage: rectangle-repair [-verify certificate.json] problem.json")
	}
	path := flags.Arg(0)
	if path == "-" && *verify == "-" {
		return errors.New("only one input can use standard input")
	}
	var p problem
	if err := readJSON(path, &p); err != nil {
		return fmt.Errorf("problem: %w", err)
	}
	remaining, err := p.remaining()
	if err != nil {
		return err
	}
	var cert certificate
	if *verify != "" {
		if err := readJSON(*verify, &cert); err != nil {
			return fmt.Errorf("certificate: %w", err)
		}
		return p.verify(remaining, cert)
	}
	cert = p.solve(remaining)
	if err := p.verify(remaining, cert); err != nil {
		return fmt.Errorf("generated certificate: %w", err)
	}
	return json.NewEncoder(output).Encode(cert)
}

func main() {
	if err := run(os.Args[1:], os.Stdout); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
