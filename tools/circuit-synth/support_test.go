package main

import (
	"context"
	"errors"
	"math/bits"
	"strings"
	"testing"
)

// A subset supports some completion exactly when projecting to it never puts
// opposite labels in the same bucket. Enumerate all subsets independently.
func TestSparseSupportAgainstAllThreeInputSpecifications(t *testing.T) {
	ctx := context.Background()
	for ternary := 1; ternary < 6561; ternary++ {
		s := specification{n: 3}
		var words []uint64
		for row, digits := 0, ternary; row < 8; row, digits = row+1, digits/3 {
			if digits%3 == 0 {
				continue
			}
			words = append(words, uint64(row))
			s.labels = append(s.labels, digits%3 == 2)
		}
		best := 3
		for mask := uint64(0); mask < 8; mask++ {
			labels := [8]int{}
			valid := true
			for i, w := range words {
				x := w & mask
				sign := -1
				if s.labels[i] {
					sign = 1
				}
				if labels[x] == -sign {
					valid = false
					break
				}
				labels[x] = sign
			}
			if valid {
				best = min(best, bits.OnesCount64(mask))
			}
		}
		got, err := s.sparseSupport(ctx, words)
		if err != nil || got > best {
			t.Fatalf("ternary=%d lower=%d exact=%d err=%v", ternary, got, best, err)
		}
	}
}

func TestSparseSupportDisjointCliquesAndForcedWire(t *testing.T) {
	// Two disjoint triangles each force two active input wires. Adding
	// the opposite label on a neighboring row additionally forces wire 6.
	var words []uint64
	var labels []bool
	for row := range 3 {
		for col := range 3 {
			words = append(words, uint64(1)<<row|uint64(1)<<(col+3))
			labels = append(labels, row == col)
		}
	}
	words = append(words, words[0]|1<<6)
	labels = append(labels, !labels[0])
	s := specification{n: 7, labels: labels}
	got, err := s.sparseSupport(context.Background(), words)
	if err != nil || got != 5 {
		t.Fatalf("lower=%d err=%v", got, err)
	}
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	if _, err := s.sparseSupport(ctx, words); !errors.Is(err, context.Canceled) {
		t.Fatalf("canceled: %v", err)
	}
}

func TestSparseSupportAvoidsSAT(t *testing.T) {
	// A one-hot identity matrix needs two of the three row wires and
	// two of the three column wires, even with no requirements off the promise.
	var rows strings.Builder
	for i := range 3 {
		for j := range 3 {
			w := []byte("000000")
			w[i], w[3+j] = '1', '1'
			rows.Write(w)
			if i == j {
				rows.WriteString(" 1\n")
			} else {
				rows.WriteString(" 0\n")
			}
		}
	}
	var out, log strings.Builder
	code := run([]string{"-examples", "-k", "2", "-solver", "/missing-cadical-fixture", "-"}, strings.NewReader(rows.String()), &out, &log)
	if code != 1 || out.Len() != 0 || !strings.Contains(log.String(), "method=support solver_calls=0") {
		t.Fatalf("%d %s %s", code, out.String(), log.String())
	}
}
