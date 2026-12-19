package main

import (
	"context"
	"errors"
	"slices"
	"strings"
	"testing"
)

func TestInterchangeableInputs(t *testing.T) {
	for _, tc := range []struct {
		name string
		spec specification
		want [][2]int
	}{
		{"nonadjacent", specification{n: 3, labels: asTable(0x5a, 3)}, [][2]int{{0, 2}}}, // x0 XOR x2
		{"one class", specification{n: 3, labels: asTable(0x96, 3)}, [][2]int{{0, 1}, {1, 2}}},
		{"unequal labels", specification{2, []bool{true, false}, []string{"10", "01"}}, nil},
		{"missing swapped row", specification{2, []bool{true}, []string{"01"}}, nil},
		{"identical care columns", specification{3, []bool{true, false}, []string{"101", "010"}}, [][2]int{{0, 2}}},
		{"sparse symmetric", specification{3, []bool{true, true, true}, []string{"001", "010", "100"}}, [][2]int{{0, 1}, {1, 2}}},
		{"wire 63", specification{64, []bool{true, true}, []string{"1" + strings.Repeat("0", 63), strings.Repeat("0", 63) + "1"}}, nil},
	} {
		t.Run(tc.name, func(t *testing.T) {
			got, err := tc.spec.inputOrder(context.Background())
			if err != nil {
				t.Fatal(err)
			}
			if tc.name == "wire 63" {
				for i := 2; i < 63; i++ {
					tc.want = append(tc.want, [2]int{i - 1, i})
				}
				tc.want = append(tc.want, [2]int{0, 63})
			}
			if !slices.Equal(got, tc.want) {
				t.Fatalf("got %v, want %v", got, tc.want)
			}
		})
	}
	cancelled, cancel := context.WithCancel(context.Background())
	cancel()
	if _, err := (specification{2, []bool{true}, []string{"11"}}).inputOrder(cancelled); !errors.Is(err, context.Canceled) {
		t.Fatalf("got %v", err)
	}
}

func TestSymmetricFirstUse(t *testing.T) {
	for _, tc := range []struct {
		a, b int
		want bool
	}{
		{0, 1, true},  // simultaneous first use
		{0, 0, true},  // the second input can be unused
		{1, 1, false}, // a NOT of q would introduce q alone
	} {
		e, err := topology(context.Background(), 2, 1, 1, false)
		if err != nil {
			t.Fatal(err)
		}
		e.orderInputs([][2]int{{0, 1}})
		e.add(e.gates[0].a[tc.a])
		e.add(e.gates[0].b[tc.b])
		_, sat, err := smallSAT(context.Background(), &e.formula)
		if err != nil || sat != tc.want {
			t.Fatalf("first gate (%d,%d): sat=%v, err=%v", tc.a, tc.b, sat, err)
		}
	}
}
