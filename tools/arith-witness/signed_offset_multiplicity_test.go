package main

import (
	"testing"
)

func signedOffsetTestSlice(t *testing.T, n, r, d uint64) *SignedOffsetSliceReceipt {
	t.Helper()
	rec, err := CertifySignedOffsetSlice(n, r, d)
	if err != nil {
		t.Fatalf("CertifySignedOffsetSlice(%d, %d, %d): %v", n, r, d, err)
	}
	if err := VerifySignedOffsetSliceReceipt(rec); err != nil {
		t.Fatalf("VerifySignedOffsetSliceReceipt(%d, %d, %d): %v", n, r, d, err)
	}
	return rec
}

func signedOffsetTestTotal(t *testing.T, n uint64) *SignedOffsetTotalReceipt {
	t.Helper()
	rec, err := CertifySignedOffsetTotal(n)
	if err != nil {
		t.Fatalf("CertifySignedOffsetTotal(%d): %v", n, err)
	}
	if err := VerifySignedOffsetTotalReceipt(rec); err != nil {
		t.Fatalf("VerifySignedOffsetTotalReceipt(%d): %v", n, err)
	}
	return rec
}

func signedOffsetTestRejectSlice(t *testing.T, rec *SignedOffsetSliceReceipt, mutate func(*SignedOffsetSliceReceipt)) {
	t.Helper()
	bad := *rec
	bad.Factors = append([]PrimePower(nil), rec.Factors...)
	bad.BoundaryDebits = append([]SignedOffsetBoundaryDebit(nil), rec.BoundaryDebits...)
	mutate(&bad)
	if err := VerifySignedOffsetSliceReceipt(&bad); err == nil {
		t.Fatalf("accepted tampered signed-offset slice: %+v", bad)
	}
}

func signedOffsetTestRejectTotal(t *testing.T, rec *SignedOffsetTotalReceipt, mutate func(*SignedOffsetTotalReceipt)) {
	t.Helper()
	bad := *rec
	bad.Slices = append([]SignedOffsetSliceReceipt(nil), rec.Slices...)
	mutate(&bad)
	if err := VerifySignedOffsetTotalReceipt(&bad); err == nil {
		t.Fatalf("accepted tampered signed-offset total: %+v", bad)
	}
}

func TestSignedOffsetSliceFixtures(t *testing.T) {
	fixtures := []struct {
		n          uint64
		c          uint64
		base       uint64
		total      uint64
		debitCount uint64
	}{
		{1820, 5350, 1, 2, 0},
		{796, 230, 1, 1, 1},
		{764, 70, 1, 0, 2},
		{924, 870, 2, 1, 3},
	}
	for _, tc := range fixtures {
		rec := signedOffsetTestSlice(t, tc.n, 5, 25)
		if rec.Scope != "slice" || rec.N != tc.n || rec.R != 5 || rec.D != 25 ||
			rec.Normalization != "odd_r" || rec.NormN != tc.n || rec.NormX != 25 ||
			rec.Q != 325 || rec.Scale != 2 {
			t.Fatalf("n=%d: incorrect slice geometry: %+v", tc.n, rec)
		}
		if rec.C != tc.c || rec.BaseCount != tc.base || rec.Total != tc.total ||
			rec.DebitCount != tc.debitCount {
			t.Fatalf("n=%d: got (C,F,Total,DebitCount)=(%d,%d,%d,%d), want (%d,%d,%d,%d)",
				tc.n, rec.C, rec.BaseCount, rec.Total, rec.DebitCount,
				tc.c, tc.base, tc.total, tc.debitCount)
		}
		var signs uint64
		for _, debit := range rec.BoundaryDebits {
			if debit.DebitMinus {
				signs++
			}
			if debit.DebitPlus {
				signs++
			}
			if !debit.DebitMinus && !debit.DebitPlus {
				t.Fatalf("n=%d: recorded a boundary point without a debit", tc.n)
			}
			if debit.U*debit.U+5*debit.W*debit.W != rec.C {
				t.Fatalf("n=%d: invalid boundary point %+v", tc.n, debit)
			}
		}
		if signs != tc.debitCount {
			t.Fatalf("n=%d: got %d recorded signs, want %d", tc.n, signs, tc.debitCount)
		}
		if tc.debitCount == 0 && len(rec.BoundaryDebits) != 0 {
			t.Fatalf("n=%d: unexpected boundary records", tc.n)
		}
	}

	rec := signedOffsetTestSlice(t, 764, 5, 25)
	wantDebit := SignedOffsetBoundaryDebit{
		W: 3, U: 5, DebitMinus: true, DebitPlus: true,
	}
	if len(rec.BoundaryDebits) != 1 || rec.BoundaryDebits[0] != wantDebit {
		t.Fatalf("expected both failed signs at (U,w)=(5,3), got %+v", rec.BoundaryDebits)
	}

	t.Run("collapsed_signs", func(t *testing.T) {
		signedOffsetTestRejectSlice(t, rec, func(bad *SignedOffsetSliceReceipt) {
			bad.BoundaryDebits[0].DebitPlus = false
			bad.DebitCount = 1
			bad.Total = 1
		})
	})
	t.Run("base_as_answer", func(t *testing.T) {
		signedOffsetTestRejectSlice(t, rec, func(bad *SignedOffsetSliceReceipt) {
			bad.Total = bad.BaseCount
		})
	})
	t.Run("raw_as_answer", func(t *testing.T) {
		signedOffsetTestRejectSlice(t, rec, func(bad *SignedOffsetSliceReceipt) {
			bad.BoundaryDebits = nil
			bad.DebitCount = 0
			bad.Total = bad.Scale * bad.BaseCount
		})
	})

	sliceMutations := []struct {
		name   string
		mutate func(*SignedOffsetSliceReceipt)
	}{
		{"wrong_scope", func(b *SignedOffsetSliceReceipt) { b.Scope = "full_input" }},
		{"wrong_input_class", func(b *SignedOffsetSliceReceipt) { b.N++ }},
		{"zero_root", func(b *SignedOffsetSliceReceipt) { b.R = 0 }},
		{"root_divisible_by_four", func(b *SignedOffsetSliceReceipt) { b.R = 4 }},
		{"root_out_of_range", func(b *SignedOffsetSliceReceipt) { b.R = 7 }},
		{"zero_offset", func(b *SignedOffsetSliceReceipt) { b.D = 0 }},
		{"even_offset", func(b *SignedOffsetSliceReceipt) { b.D = 24 }},
		{"nonsquare_offset", func(b *SignedOffsetSliceReceipt) { b.D = 1 }},
		{"nonpositive_norm", func(b *SignedOffsetSliceReceipt) { b.N = 732 }},
		{"wrong_normalization", func(b *SignedOffsetSliceReceipt) { b.Normalization = "even_2_mod_4" }},
		{"wrong_norm_n", func(b *SignedOffsetSliceReceipt) { b.NormN++ }},
		{"wrong_norm_x", func(b *SignedOffsetSliceReceipt) { b.NormX++ }},
		{"wrong_square_root", func(b *SignedOffsetSliceReceipt) { b.Q++ }},
		{"wrong_norm", func(b *SignedOffsetSliceReceipt) { b.C += 8 }},
		{"wrong_norm_residue", func(b *SignedOffsetSliceReceipt) { b.C++ }},
		{"wrong_base", func(b *SignedOffsetSliceReceipt) { b.BaseCount++ }},
		{"wrong_scale", func(b *SignedOffsetSliceReceipt) { b.Scale = 1 }},
		{"wrong_boundary_w", func(b *SignedOffsetSliceReceipt) { b.BoundaryDebits[0].W++ }},
		{"wrong_boundary_u", func(b *SignedOffsetSliceReceipt) { b.BoundaryDebits[0].U++ }},
		{"wrong_boundary_sign", func(b *SignedOffsetSliceReceipt) { b.BoundaryDebits[0].DebitMinus = false }},
		{"missing_boundary", func(b *SignedOffsetSliceReceipt) { b.BoundaryDebits = nil }},
		{"extra_boundary", func(b *SignedOffsetSliceReceipt) {
			b.BoundaryDebits = append(b.BoundaryDebits, b.BoundaryDebits[0])
		}},
		{"wrong_debit_count", func(b *SignedOffsetSliceReceipt) { b.DebitCount-- }},
		{"wrong_total", func(b *SignedOffsetSliceReceipt) { b.Total++ }},
		{"partial_factorization", func(b *SignedOffsetSliceReceipt) {
			b.Factors = b.Factors[:len(b.Factors)-1]
		}},
		{"empty_factorization", func(b *SignedOffsetSliceReceipt) { b.Factors = nil }},
		{"composite_factor_exact_product", func(b *SignedOffsetSliceReceipt) {
			b.Factors = []PrimePower{{Prime: 2, Exp: 1}, {Prime: 35, Exp: 1}}
		}},
		{"unsorted_factors", func(b *SignedOffsetSliceReceipt) {
			b.Factors[0], b.Factors[1] = b.Factors[1], b.Factors[0]
		}},
		{"duplicate_factor", func(b *SignedOffsetSliceReceipt) {
			b.Factors = append(b.Factors, b.Factors[len(b.Factors)-1])
		}},
		{"factor_one", func(b *SignedOffsetSliceReceipt) { b.Factors[0].Prime = 1 }},
		{"zero_exponent", func(b *SignedOffsetSliceReceipt) { b.Factors[0].Exp = 0 }},
		{"negative_exponent", func(b *SignedOffsetSliceReceipt) { b.Factors[0].Exp = -1 }},
		{"excessive_exponent", func(b *SignedOffsetSliceReceipt) { b.Factors[0].Exp = 1000000000 }},
	}
	for _, tc := range sliceMutations {
		t.Run(tc.name, func(t *testing.T) {
			signedOffsetTestRejectSlice(t, rec, tc.mutate)
		})
	}

	// Splitting 5^2 into two entries preserves the product but violates
	// the canonical strictly ascending prime-power representation.
	repeated := signedOffsetTestSlice(t, 1820, 5, 25)
	signedOffsetTestRejectSlice(t, repeated, func(b *SignedOffsetSliceReceipt) {
		b.Factors = []PrimePower{
			{Prime: 2, Exp: 1},
			{Prime: 5, Exp: 1},
			{Prime: 5, Exp: 1},
			{Prime: 107, Exp: 1},
		}
	})

	if err := VerifySignedOffsetSliceReceipt(nil); err == nil {
		t.Fatal("accepted nil slice receipt")
	}
	if err := VerifySignedOffsetTotalReceipt(nil); err == nil {
		t.Fatal("accepted nil total receipt")
	}

	invalid := []struct {
		n, r, d uint64
	}{
		{0, 1, 1},
		{765, 5, 25},
		{764, 0, 25},
		{764, 4, 25},
		{764, 7, 25},
		{764, 5, 0},
		{764, 5, 24},
		{764, 5, 1},
		{732, 5, 25},
		{764, 5, ^uint64(0)},
		{764, ^uint64(0), 25},
	}
	for _, tc := range invalid {
		if got, err := CertifySignedOffsetSlice(tc.n, tc.r, tc.d); err == nil || got != nil {
			t.Fatalf("accepted invalid slice (%d,%d,%d): %+v", tc.n, tc.r, tc.d, got)
		}
	}
	if got, err := CertifySignedOffsetTotal(765); err == nil || got != nil {
		t.Fatalf("accepted invalid total input: %+v", got)
	}

	full := signedOffsetTestTotal(t, 412)
	if len(full.Slices) < 2 {
		t.Fatalf("n=412: insufficient slices for completeness tests: %+v", full)
	}
	totalMutations := []struct {
		name   string
		mutate func(*SignedOffsetTotalReceipt)
	}{
		{"total_wrong_scope", func(b *SignedOffsetTotalReceipt) { b.Scope = "slice" }},
		{"total_wrong_input_class", func(b *SignedOffsetTotalReceipt) { b.N++ }},
		{"total_wrong_max_root", func(b *SignedOffsetTotalReceipt) { b.MaxRoot-- }},
		{"total_wrong_count", func(b *SignedOffsetTotalReceipt) { b.Total++ }},
		{"total_missing_slice", func(b *SignedOffsetTotalReceipt) {
			b.Total -= b.Slices[0].Total
			b.Slices = b.Slices[1:]
		}},
		{"total_extra_slice", func(b *SignedOffsetTotalReceipt) {
			b.Slices = append(b.Slices, *rec)
			b.Total += rec.Total
		}},
		{"total_duplicate_slice", func(b *SignedOffsetTotalReceipt) {
			last := b.Slices[len(b.Slices)-1]
			b.Slices = append(b.Slices, last)
			b.Total += last.Total
		}},
		{"total_unsorted_slices", func(b *SignedOffsetTotalReceipt) {
			b.Slices[0], b.Slices[1] = b.Slices[1], b.Slices[0]
		}},
		{"total_wrong_slice_input", func(b *SignedOffsetTotalReceipt) {
			b.Slices[0].N += 32
		}},
		{"total_wrong_slice_scope", func(b *SignedOffsetTotalReceipt) {
			b.Slices[0].Scope = "full_input"
		}},
		{"total_invalid_slice_count", func(b *SignedOffsetTotalReceipt) {
			b.Slices[0].Total++
			b.Total++
		}},
		{"total_empty_slices", func(b *SignedOffsetTotalReceipt) {
			b.Slices = nil
			b.Total = 0
		}},
	}
	for _, tc := range totalMutations {
		t.Run(tc.name, func(t *testing.T) {
			signedOffsetTestRejectTotal(t, full, tc.mutate)
		})
	}
}

// Count the positive norm representations directly, independently of the
// prime-factor formula used by the receipt generator and verifier.
func signedOffsetTestBruteBase(c uint64) uint64 {
	var count uint64
	for w := uint64(1); w <= isqrtUint64((c-1)/5); w++ {
		if _, ok := exactSqrtUint64(c - 5*w*w); ok {
			count++
		}
	}
	return count
}

func TestSignedOffsetX1FormulaAndN412(t *testing.T) {
	for n := uint64(28); n <= 4092; n += 32 {
		one := signedOffsetTestSlice(t, n, 1, 1)
		seven := signedOffsetTestSlice(t, n, 1, 7)
		if one.C != 5*n-6 || seven.C != 5*n-54 || one.Q != 13 || seven.Q != 37 {
			t.Fatalf("n=%d: incorrect x=1 geometry: %+v %+v", n, one, seven)
		}
		f1 := signedOffsetTestBruteBase(5*n - 6)
		f7 := signedOffsetTestBruteBase(5*n - 54)
		if one.BaseCount != f1 || seven.BaseCount != f7 {
			t.Fatalf("n=%d: got x=1 base counts (%d,%d), want (%d,%d)",
				n, one.BaseCount, seven.BaseCount, f1, f7)
		}
		want := int64(f1 + f7)
		if _, ok := exactSqrtUint64(n - 11); ok {
			want--
		}
		if _, ok := exactSqrtUint64(n - 27); ok {
			want--
		}
		if want < 0 || one.Total+seven.Total != uint64(want) {
			t.Fatalf("n=%d: x=1 total %d+%d, want %d", n, one.Total, seven.Total, want)
		}
	}

	one := signedOffsetTestSlice(t, 412, 1, 1)
	seven := signedOffsetTestSlice(t, 412, 1, 7)
	if one.Total != 0 || seven.Total != 0 {
		t.Fatalf("n=412: expected empty x=1 slices, got %d and %d", one.Total, seven.Total)
	}
	full := signedOffsetTestTotal(t, 412)
	search, err := SearchSquarePlusSquareFactorPair(412, FactorPairSearchOptions{})
	if err != nil {
		t.Fatalf("SearchSquarePlusSquareFactorPair(412): %v", err)
	}
	if len(search.Witnesses) != 2 || full.Total != 2 ||
		full.Total != uint64(len(search.Witnesses)) {
		t.Fatalf("n=412: expected two full-input witnesses, got total=%d search=%+v", full.Total, search)
	}

	// The two witnesses are (4,10,14,10) and (9,9,9,13).
	// They occur at distinct positive roots outside the empty x=1 slices.
	byRoot := make(map[uint64]uint64)
	for _, slice := range full.Slices {
		byRoot[slice.R] += slice.Total
	}
	if byRoot[1] != 0 || byRoot[2] != 1 || byRoot[3] != 1 {
		t.Fatalf("n=412: unexpected multiplicities by root: %v", byRoot)
	}
}

func TestSignedOffsetTotalMatchesFullSearchPrefix(t *testing.T) {
	checked := 0
	for n := uint64(28); n <= 4092; n += 32 {
		full := signedOffsetTestTotal(t, n)
		if full.Scope != "full_input" || full.N != n ||
			full.MaxRoot != isqrtUint64(isqrtUint64(n-1)) {
			t.Fatalf("n=%d: incorrect full-input metadata: %+v", n, full)
		}
		var sum uint64
		for i, slice := range full.Slices {
			if slice.N != n || slice.Scope != "slice" || slice.R == 0 ||
				slice.R > full.MaxRoot || slice.R%4 == 0 {
				t.Fatalf("n=%d: invalid slice metadata at index %d: %+v", n, i, slice)
			}
			if i > 0 {
				prev := full.Slices[i-1]
				if prev.R > slice.R || (prev.R == slice.R && prev.D >= slice.D) {
					t.Fatalf("n=%d: slices out of order at index %d", n, i)
				}
			}
			sum += slice.Total
		}
		if sum != full.Total {
			t.Fatalf("n=%d: slice sum %d differs from total %d", n, sum, full.Total)
		}

		search, err := SearchSquarePlusSquareFactorPair(n, FactorPairSearchOptions{})
		if err != nil {
			t.Fatalf("SearchSquarePlusSquareFactorPair(%d): %v", n, err)
		}
		if full.Total != uint64(len(search.Witnesses)) {
			t.Fatalf("n=%d: signed-offset total %d, full search found %d witnesses; slices=%+v",
				n, full.Total, len(search.Witnesses), full.Slices)
		}
		switch n {
		case 28, 860, 1052:
			if full.Total != 1 {
				t.Fatalf("n=%d: expected exact multiplicity 1, got %d", n, full.Total)
			}
		}
		checked++
	}
	if checked != 128 {
		t.Fatalf("checked %d inputs, want 128", checked)
	}
}

func TestSignedOffsetPartialRootRangeNegativeControl(t *testing.T) {
	const n uint64 = 15629532
	if n%32 != 28 {
		t.Fatal("negative-control fixture has the wrong residue")
	}

	one := signedOffsetTestSlice(t, n, 1, 1)
	seven := signedOffsetTestSlice(t, n, 1, 7)
	if one.Total != 0 || seven.Total != 0 {
		t.Fatalf("n=%d: expected empty x=1 slices, got %d and %d", n, one.Total, seven.Total)
	}

	four := signedOffsetTestSlice(t, n, 2, 9)
	if four.Normalization != "even_2_mod_4" || four.NormN != n/4 ||
		four.NormX != 2 || four.Q != 51 || four.C != 5*(n/4)-101 {
		t.Fatalf("n=%d: incorrect x=4 normalization: %+v", n, four)
	}
	if four.C%11 != 0 || four.C%121 == 0 {
		t.Fatalf("n=%d: expected valuation v_11(C)=1, got C=%d", n, four.C)
	}
	foundEleven := false
	for _, f := range four.Factors {
		if f.Prime == 11 {
			foundEleven = true
			if f.Exp != 1 {
				t.Fatalf("n=%d: expected exponent 1 for 11, got %d", n, f.Exp)
			}
		}
	}
	if !foundEleven || four.BaseCount != 0 || four.Total != 0 {
		t.Fatalf("n=%d: inert-prime obstruction not certified: %+v", n, four)
	}

	nine := signedOffsetTestSlice(t, n, 3, 9)
	if nine.Normalization != "odd_r" || nine.NormN != n || nine.NormX != 9 ||
		nine.Q != 117 || nine.Total < 2 {
		t.Fatalf("n=%d: expected nonempty x=9 slice with Q=117: %+v", n, nine)
	}

	// The two known witnesses have |y-2z|=9 and U=2y+z, so both
	// contribute to the same normalized norm and absolute-offset slice.
	witnesses := [][4]uint64{
		{9, 49, 29, 3953},
		{9, 2671, 1331, 2593},
	}
	for _, witness := range witnesses {
		x, y, z, w := witness[0], witness[1], witness[2], witness[3]
		if x*x+y*y+z*z+w*w != n {
			t.Fatalf("n=%d: invalid reference witness %v", n, witness)
		}
		var d uint64
		if y >= 2*z {
			d = y - 2*z
		} else {
			d = 2*z - y
		}
		u := 2*y + z
		if x != nine.NormX || d != nine.D || u*u+5*w*w != nine.C {
			t.Fatalf("n=%d: reference witness %v does not belong to the x=9,D=9 slice", n, witness)
		}
	}

	// Supply every admissible slice through r=2, retaining the correct
	// full-input root bound. Completeness must fail even though all supplied
	// slices verify and their sum really is zero.
	partial := &SignedOffsetTotalReceipt{
		Scope:   "full_input",
		N:       n,
		MaxRoot: isqrtUint64(isqrtUint64(n - 1)),
		Slices:  []SignedOffsetSliceReceipt{*one, *seven, *four},
		Total:   0,
	}
	for i := range partial.Slices {
		if err := VerifySignedOffsetSliceReceipt(&partial.Slices[i]); err != nil {
			t.Fatalf("negative-control slice %d: %v", i, err)
		}
	}
	if err := VerifySignedOffsetTotalReceipt(partial); err == nil {
		t.Fatal("accepted a zero-total partial-range receipt omitting r>=3")
	}
	partial.MaxRoot = 2
	if err := VerifySignedOffsetTotalReceipt(partial); err == nil {
		t.Fatal("accepted a partial-range receipt with a truncated maximum root")
	}
}

func TestSignedOffsetDeterministicPrimalityAndFactorVerification(t *testing.T) {
	for _, p := range []uint64{2, 3, 5, 7, 11, 107, 4294967291, 18446744073709551557} {
		if !signedOffsetIsPrime(p) {
			t.Fatalf("rejected prime %d", p)
		}
	}
	for _, c := range []uint64{
		0, 1, 4, 9, 35, 49, 121, 341, 561, 2047, 1373653,
		3215031751, 341550071728321, 3825123056546413051, ^uint64(0),
	} {
		if signedOffsetIsPrime(c) {
			t.Fatalf("accepted composite or non-prime %d", c)
		}
	}

	const p uint64 = 4294967291
	const q uint64 = 4294967279
	const product uint64 = p * q
	factors := []PrimePower{{Prime: q, Exp: 1}, {Prime: p, Exp: 1}}
	if err := signedOffsetVerifyFactors(product, factors); err != nil {
		t.Fatalf("rejected exact large factorization: %v", err)
	}
	if err := signedOffsetVerifyFactors(product, []PrimePower{{Prime: product, Exp: 1}}); err == nil {
		t.Fatal("accepted a large composite as a prime factor")
	}
	if err := signedOffsetVerifyFactors(1, []PrimePower{{Prime: 2, Exp: 64}}); err == nil {
		t.Fatal("accepted an overflowing prime power")
	}
}

func TestSignedOffsetEnumerationAgainstDirectOffsets(t *testing.T) {
	// Independently scan all odd offsets on a small band, including slices
	// with zero multiplicity, to test completeness beyond the witness count.
	for n := uint64(28); n <= 4092; n += 32 {
		full := signedOffsetTestTotal(t, n)
		index := 0
		for r := uint64(1); r <= full.MaxRoot; r++ {
			if r%4 == 0 {
				continue
			}
			normN, x := n, r*r
			if r%2 == 0 {
				normN, x = n/4, x/2
			}
			for d := uint64(1); d*d < 5*(normN-x*x); d += 2 {
				q, square := exactSqrtUint64(144*x*x + 25*d*d)
				if !square {
					continue
				}
				if index >= len(full.Slices) {
					t.Fatalf("n=%d: omitted admissible slice (%d,%d)", n, r, d)
				}
				slice := full.Slices[index]
				if slice.R != r || slice.D != d || slice.Q != q {
					t.Fatalf("n=%d index=%d: got (r,D,Q)=(%d,%d,%d), want (%d,%d,%d)",
						n, index, slice.R, slice.D, slice.Q, r, d, q)
				}
				index++
			}
		}
		if index != len(full.Slices) {
			t.Fatalf("n=%d: enumerated %d slices, direct scan found %d", n, len(full.Slices), index)
		}
	}
}
