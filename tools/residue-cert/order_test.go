package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"math/big"
	"strings"
	"testing"
)

func TestOrderMode(t *testing.T) {
	for _, tc := range []struct {
		base    string
		modulus uint64
		order   uint64
	}{
		{"2", 1093, 364}, {"2", 1194649, 364}, {"-1", 17, 2}, {"3", 7, 6},
		{"2", 15, 4}, {"1", 17, 1}, {"2", 4294967297, 64}, {"5", 10007, 10006},
	} {
		t.Run(fmt.Sprintf("%s_%d", tc.base, tc.modulus), func(t *testing.T) {
			spec := fmt.Sprintf(`{"mode":"order","base":%s,"modulus":%d,"expected_order":%d}`, tc.base, tc.modulus, tc.order)
			var out, errout bytes.Buffer
			code := run([]string{"-spec", "-"}, strings.NewReader(spec), &out, &errout)
			if code != 0 {
				t.Fatalf("code=%d stderr=%s", code, errout.String())
			}
			var result report
			if err := json.Unmarshal(out.Bytes(), &result); err != nil {
				t.Fatal(err)
			}
			if result.Order == nil || result.Order.Order != tc.order {
				t.Fatalf("bad result %s", out.String())
			}
			out.Reset()
			errout.Reset()
			if code = run([]string{"-spec", "-", "-format", "lean"}, strings.NewReader(spec), &out, &errout); code != 0 || !strings.Contains(out.String(), "orderOf") || !strings.Contains(out.String(), "modPower_eq") {
				t.Fatalf("lean %d %s", code, errout.String())
			}
		})
	}
}
func TestOrderRejectsInvalidAndBudget(t *testing.T) {
	for _, tc := range []struct {
		spec    string
		code    int
		message string
	}{
		{`{"mode":"order","base":2,"modulus":1}`, 2, "modulus"},
		{`{"mode":"order","base":6,"modulus":15}`, 2, "coprime"},
		{`{"mode":"order","base":2,"modulus":7,"expected_order":0}`, 2, "positive"},
		{`{"mode":"order","base":2,"modulus":7,"expected_order":2}`, 2, "does not match"},
		{`{"mode":"order","modulus":7}`, 2, "base"},
		{`{"mode":"order","base":2}`, 2, "modulus"},
		{`{"mode":"order","base":2,"modulus":1000000000001}`, 1, "budget_exceeded"},
		{`{"mode":"order","base":5,"modulus":1000000007}`, 1, "budget_exceeded"},
	} {
		var out, errout bytes.Buffer
		code := run([]string{"-spec", "-"}, strings.NewReader(tc.spec), &out, &errout)
		if code != tc.code || out.Len() != 0 || !strings.Contains(errout.String(), tc.message) {
			t.Errorf("%s: code=%d out=%q err=%q", tc.spec, code, out.String(), errout.String())
		}
	}
}

func TestOrderNegativeHugeModulusIsInvalid(t *testing.T) {
	huge := new(big.Int).Neg(new(big.Int).Lsh(big.NewInt(1), 5000))
	_, err := checkOrder(&orderSpec{Base: big.NewInt(1), Modulus: huge})
	var input inputError
	if !errors.As(err, &input) {
		t.Fatalf("expected invalid spec, got %v", err)
	}
}

func TestOrderAgainstSmallBruteForce(t *testing.T) {
	for m := int64(2); m <= 80; m++ {
		for a := int64(-m); a <= m; a++ {
			if new(big.Int).GCD(nil, nil, big.NewInt(a), big.NewInt(m)).Int64() != 1 {
				continue
			}
			x := ((a % m) + m) % m
			residue, want := int64(1), uint64(0)
			for {
				residue = residue * x % m
				want++
				if residue == 1 {
					break
				}
				if want > uint64(m) {
					t.Fatal("brute-force order exceeded modulus")
				}
			}
			result, err := checkOrder(&orderSpec{Base: big.NewInt(a), Modulus: big.NewInt(m)})
			if err != nil || result.Order.Order != want {
				t.Fatalf("a=%d m=%d want=%d got=%+v err=%v", a, m, want, result.Order, err)
			}
			product := uint64(1)
			for _, f := range result.Order.Factors {
				for j := 0; j < f.Exponent; j++ {
					product *= f.Prime
				}
				if f.Residue == 1 || f.Residue != orderPow(uint64(x), want/f.Prime, uint64(m)) {
					t.Fatalf("invalid witness a=%d m=%d factor=%+v", a, m, f)
				}
			}
			if product != want {
				t.Fatalf("factorization product %d != order %d", product, want)
			}
		}
	}
}
