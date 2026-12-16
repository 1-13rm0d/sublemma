package main

import (
	"fmt"
	"math/big"
	"testing"
)

func weightedTestRat(num, den uint64) ExactRat {
	r := new(big.Rat).SetFrac(
		new(big.Int).SetUint64(num),
		new(big.Int).SetUint64(den),
	)
	return ExactRat{
		Num: new(big.Int).Set(r.Num()),
		Den: new(big.Int).Set(r.Denom()),
	}
}

func weightedTestTarget(a uint64) ExactRat {
	power := new(big.Int).Exp(big.NewInt(2), new(big.Int).SetUint64(a), nil)
	return ExactRat{
		Num: new(big.Int).Lsh(new(big.Int).Set(power), 1),
		Den: new(big.Int).Add(power, big.NewInt(1)),
	}
}

func weightedTestPrimeFactor(p, e uint64) ExactRat {
	power := new(big.Int).Exp(
		new(big.Int).SetUint64(p),
		new(big.Int).SetUint64(e),
		nil,
	)
	return ExactRat{
		Num: new(big.Int).Add(power, big.NewInt(1)),
		Den: power,
	}
}

func weightedTestCertify(
	t *testing.T,
	spec WeightedProductSpec,
	wantStatus string,
) *WeightedProductReceipt {
	t.Helper()
	rec, err := CertifyWeightedProductBound(spec)
	if err != nil {
		t.Fatalf("CertifyWeightedProductBound: %v", err)
	}
	if rec == nil {
		t.Fatal("CertifyWeightedProductBound returned a nil receipt")
	}
	if rec.Status != wantStatus {
		t.Fatalf("status = %q, want %q; upper bound = %s/%s, target = %s/%s",
			rec.Status, wantStatus,
			rec.UpperBound.Num, rec.UpperBound.Den,
			rec.Target.Num, rec.Target.Den)
	}
	if err := VerifyWeightedProductBoundReceipt(rec); err != nil {
		t.Fatalf("VerifyWeightedProductBoundReceipt: %v", err)
	}
	return rec
}

func weightedTestFindFactor(
	t *testing.T,
	rec *WeightedProductReceipt,
	prime uint64,
) *WeightedPrimeFactor {
	t.Helper()
	for i := range rec.Factors {
		if rec.Factors[i].Prime == prime {
			return &rec.Factors[i]
		}
	}
	t.Fatalf("missing factor for prime %d", prime)
	return nil
}

func TestWeightedProductBoundThreeFreeFixtures(t *testing.T) {
	t.Run("L3037_B241", func(t *testing.T) {
		rec := weightedTestCertify(t, WeightedProductSpec{
			Cutoff: 3037,
			Budget: 241,
			Target: weightedTestRat(8192, 4097),
		}, "excluded")

		if rec.NontrivialCount != 157 {
			t.Fatalf("nontrivial count = %d, want 157", rec.NontrivialCount)
		}
		if !weightedRatEqual(rec.Price, weightedTestRat(3038, 3037)) {
			t.Fatalf("unexpected default price %s/%s", rec.Price.Num, rec.Price.Den)
		}
		if !weightedRatEqual(rec.Prefactor, weightedTestRat(1, 1)) {
			t.Fatal("default prefactor is not one")
		}

		var count uint64
		for i, factor := range rec.Factors {
			if factor.Prime < 5 || factor.Prime >= rec.Cutoff {
				t.Fatalf("factor %d has out-of-range prime %d", i, factor.Prime)
			}
			if i > 0 && rec.Factors[i-1].Prime >= factor.Prime {
				t.Fatalf("factor %d is not strictly ordered", i)
			}
			if factor.AdjustedFactor.Num.Cmp(factor.AdjustedFactor.Den) > 0 {
				count++
			}
		}
		if count != 157 {
			t.Fatalf("independently counted %d nontrivial factors, want 157", count)
		}
	})

	t.Run("a242_forced_3389", func(t *testing.T) {
		a := uint64(242)
		power := new(big.Int).Exp(big.NewInt(2), new(big.Int).SetUint64(a), nil)
		successor := new(big.Int).Add(power, big.NewInt(1))
		if new(big.Int).Mod(successor, big.NewInt(3389)).Sign() != 0 {
			t.Fatal("3389 does not divide 2^242 + 1")
		}

		rec := weightedTestCertify(t, WeightedProductSpec{
			Cutoff: 3037,
			Budget: 243,
			Target: weightedTestTarget(a),
			Mandatory: []MandatoryPrimeConstraint{
				{
					Prime:                3389,
					AllowedExps:          []uint64{2},
					DividesTwoPowPlusOne: &a,
				},
			},
		}, "excluded")

		forced := weightedTestFindFactor(t, rec, 3389)
		if !forced.Mandatory || forced.SelectedExp != 2 || forced.Weight != 1 {
			t.Fatalf("unexpected mandatory state: %+v", *forced)
		}
		if !exactRatLess(forced.AdjustedFactor, weightedTestRat(1, 1)) {
			t.Fatal("mandatory tail factor must remain present even when below one")
		}
		if rec.Factors[len(rec.Factors)-1].Prime != 3389 {
			t.Fatal("mandatory prime outside cutoff was not appended in sorted order")
		}
		if rec.NontrivialCount != 157 {
			t.Fatalf("nontrivial count = %d, want 157", rec.NontrivialCount)
		}
	})

	t.Run("a244_inconclusive", func(t *testing.T) {
		rec := weightedTestCertify(t, WeightedProductSpec{
			Cutoff: 3037,
			Budget: 245,
			Target: weightedTestTarget(244),
		}, "inconclusive")
		if !exactRatGreaterOrEqual(rec.UpperBound, rec.Target) {
			t.Fatal("inconclusive fixture unexpectedly lies strictly below the target")
		}
	})
}

func TestWeightedProductBoundSaturatedOddFixtures(t *testing.T) {
	fixtures := []struct {
		b      uint64
		cutoff uint64
		budget uint64
	}{
		{2, 759, 74},
		{3, 1741, 156},
		{4, 2582, 207},
		{5, 2966, 229},
		{6, 3037, 237},
		{7, 3037, 240},
	}

	for _, fixture := range fixtures {
		fixture := fixture
		t.Run(fmt.Sprintf("b%d_L%d_B%d", fixture.b, fixture.cutoff, fixture.budget),
			func(t *testing.T) {
				prefactor := weightedTestPrimeFactor(3, fixture.b)
				rec := weightedTestCertify(t, WeightedProductSpec{
					Cutoff:    fixture.cutoff,
					Budget:    fixture.budget,
					Prefactor: prefactor,
					Target:    weightedTestTarget(19),
				}, "excluded")

				if !weightedRatEqual(rec.Prefactor, prefactor) {
					t.Fatal("receipt does not preserve saturated prefactor")
				}
				if !exactRatLess(rec.UpperBound, rec.Target) {
					t.Fatal("saturated bound is not strictly below target")
				}
			})
	}
}

func TestWeightedProductBoundAlternativeStateFloor274(t *testing.T) {
	for _, p := range []uint64{7, 97} {
		p := p
		t.Run(fmt.Sprintf("forbid_exp1_at_%d", p), func(t *testing.T) {
			rec := weightedTestCertify(t, WeightedProductSpec{
				Cutoff: 3500,
				Budget: 273,
				Target: weightedTestRat(8192, 4097),
				OptionalOverrides: []OptionalPrimeOverride{
					{Prime: p, ForbiddenExp1: true},
				},
			}, "excluded")

			factor := weightedTestFindFactor(t, rec, p)
			if factor.Mandatory {
				t.Fatalf("override unexpectedly made %d mandatory", p)
			}
			if factor.SelectedExp != 0 && factor.SelectedExp != 2 && factor.SelectedExp != 3 {
				t.Fatalf("forbidden or invalid exponent %d selected at %d",
					factor.SelectedExp, p)
			}

			// Independently check the alternative state floor, including
			// the absent state and the exact weight of the cubic state.
			want := weightedTestRat(1, 1)
			for _, e := range []uint64{2, 3} {
				raw := weightedTestPrimeFactor(p, e)
				w := uint64(raw.Num.TrailingZeroBits())
				candidate := exactRatDiv(raw, exactRatPow(rec.Price, w))
				if exactRatLess(want, candidate) {
					want = candidate
				}
			}
			if !weightedRatEqual(factor.AdjustedFactor, want) {
				t.Fatalf("incorrect alternative maximum at prime %d", p)
			}
		})
	}

	if err := VerifySuccessorValuationCollision(7, 1, []PrimePowerSource{
		{BasePrime: 97, Exp: 1},
	}); err != nil {
		t.Fatalf("v_7(97+1) = 2 should collide with forced exponent 1: %v", err)
	}
	if err := VerifySuccessorValuationCollision(7, 2, []PrimePowerSource{
		{BasePrime: 97, Exp: 1},
	}); err == nil {
		t.Fatal("valuation equality must not establish a strict collision")
	}
}

func TestForcedExponentBatchAndCollision(t *testing.T) {
	spec := ForcedExponentBatchSpec{
		CommonUpperBound: weightedTestRat(2000001206053, 1000000000000),
		Target:           weightedTestTarget(24),
	}
	for _, p := range []uint64{61, 599, 1109} {
		spec.Proposals = append(spec.Proposals, ForcedExponentProposal{
			Prime:      p,
			ForcedExp:  2,
			BestFactor: weightedTestPrimeFactor(p, 2),
			AltFactor:  weightedTestPrimeFactor(p, 3),
		})
	}

	t.Run("Q547_squared", func(t *testing.T) {
		rec, err := CertifyForcedExponentBatch(spec)
		if err != nil {
			t.Fatalf("CertifyForcedExponentBatch: %v", err)
		}
		if rec == nil || rec.Status != "excluded" {
			t.Fatalf("unexpected forced-exponent receipt: %+v", rec)
		}
		if len(rec.Proposals) != 3 {
			t.Fatalf("proposal count = %d, want 3", len(rec.Proposals))
		}
		if err := VerifyForcedExponentBatchReceipt(rec); err != nil {
			t.Fatalf("VerifyForcedExponentBatchReceipt: %v", err)
		}

		for _, proposal := range rec.Proposals {
			discounted := exactRatMul(
				rec.CommonUpperBound,
				exactRatDiv(proposal.AltFactor, proposal.BestFactor),
			)
			if !exactRatLess(discounted, rec.Target) {
				t.Fatalf("proposal for %d does not independently exclude its alternative",
					proposal.Prime)
			}
		}

		rec.Proposals[2].AltFactor = weightedRatClone(rec.Proposals[2].BestFactor)
		if err := VerifyForcedExponentBatchReceipt(rec); err == nil {
			t.Fatal("accepted equal best and alternative factors")
		}
	})

	t.Run("valuation_collision", func(t *testing.T) {
		sources := []PrimePowerSource{
			{BasePrime: 11, Exp: 2},
			{BasePrime: 599, Exp: 2},
			{BasePrime: 1109, Exp: 2},
		}
		if err := VerifySuccessorValuationCollision(61, 2, sources); err != nil {
			t.Fatalf("three distinct valuations should exceed two: %v", err)
		}
		if err := VerifySuccessorValuationCollision(61, 3, sources); err == nil {
			t.Fatal("accepted valuation equality as a strict collision")
		}
		if err := VerifySuccessorValuationCollision(61, 2, sources[:2]); err == nil {
			t.Fatal("accepted insufficient valuation sum")
		}
		if err := VerifySuccessorValuationCollision(61, 2, []PrimePowerSource{
			{BasePrime: 11, Exp: 2},
			{BasePrime: 11, Exp: 2},
			{BasePrime: 599, Exp: 2},
		}); err == nil {
			t.Fatal("accepted duplicate valuation source")
		}
		if err := VerifySuccessorValuationCollision(61, 1, []PrimePowerSource{
			{BasePrime: 11, Exp: 2},
			{BasePrime: 11, Exp: 6},
		}); err == nil {
			t.Fatal("accepted different powers of the same source prime")
		}
	})

	t.Run("discounts_must_not_be_combined", func(t *testing.T) {
		// Use genuine prime-power factors for p=5 (e=1: g=6/5, h=26/25, h/g=13/15)
		// and p=7 (e=1: g=8/7, h=50/49, h/g=25/28). With U=2 and Target=17/10:
		//   U * (13/15) = 26/15 = 1.7333... >= 1.7
		//   U * (25/28) = 25/14 = 1.7857... >= 1.7
		// yet U * (13/15) * (25/28) = 65/42 = 1.5476... < 1.7.
		bad := ForcedExponentBatchSpec{
			CommonUpperBound: weightedTestRat(2, 1),
			Target:           weightedTestRat(17, 10),
			Proposals: []ForcedExponentProposal{
				{
					Prime:      5,
					ForcedExp:  1,
					BestFactor: weightedTestRat(6, 5),
					AltFactor:  weightedTestRat(26, 25),
				},
				{
					Prime:      7,
					ForcedExp:  1,
					BestFactor: weightedTestRat(8, 7),
					AltFactor:  weightedTestRat(50, 49),
				},
			},
		}
		combined := bad.CommonUpperBound
		for _, proposal := range bad.Proposals {
			discount := exactRatDiv(proposal.AltFactor, proposal.BestFactor)
			single := exactRatMul(bad.CommonUpperBound, discount)
			if !exactRatGreaterOrEqual(single, bad.Target) {
				t.Fatal("negative control has an independently successful proposal")
			}
			combined = exactRatMul(combined, discount)
		}
		if !exactRatLess(combined, bad.Target) {
			t.Fatal("negative control does not distinguish combined discounts")
		}
		if rec, err := CertifyForcedExponentBatch(bad); err == nil || rec != nil {
			t.Fatal("certified a batch requiring improperly combined discounts")
		}
		forged := &ForcedExponentBatchReceipt{
			ForcedExponentBatchSpec: bad,
			Status:                  "excluded",
		}
		if err := VerifyForcedExponentBatchReceipt(forged); err == nil {
			t.Fatal("verified a batch requiring improperly combined discounts")
		}
	})

	t.Run("one_failing_proposal", func(t *testing.T) {
		bad := spec
		bad.Proposals = append([]ForcedExponentProposal(nil), spec.Proposals...)
		// p=3001 at e=2 has tiny discount; U * h/g stays above R(24).
		bad.Proposals[1] = ForcedExponentProposal{
			Prime:      3001,
			ForcedExp:  2,
			BestFactor: weightedTestRat(3001*3001+1, 3001*3001),
			AltFactor:  weightedTestRat(3001*3001*3001+1, 3001*3001*3001),
		}
		if rec, err := CertifyForcedExponentBatch(bad); err == nil || rec != nil {
			t.Fatal("accepted a batch containing one independently failing proposal")
		}
	})

	t.Run("strict_equality", func(t *testing.T) {
		// p=5, e=1: g=6/5, h=26/25, U=15/13 => U*h/g = 1 == Target.
		bad := ForcedExponentBatchSpec{
			CommonUpperBound: weightedTestRat(15, 13),
			Target:           weightedTestRat(1, 1),
			Proposals: []ForcedExponentProposal{
				{
					Prime:      5,
					ForcedExp:  1,
					BestFactor: weightedTestRat(6, 5),
					AltFactor:  weightedTestRat(26, 25),
				},
			},
		}
		if rec, err := CertifyForcedExponentBatch(bad); err == nil || rec != nil {
			t.Fatal("accepted equality in independent forced-exponent exclusion")
		}
	})

	t.Run("unrelated_factors_rejected", func(t *testing.T) {
		forged := ForcedExponentBatchSpec{
			CommonUpperBound: weightedTestRat(2, 1),
			Target:           weightedTestRat(3, 2),
			Proposals: []ForcedExponentProposal{
				{
					Prime:      61,
					ForcedExp:  2,
					BestFactor: weightedTestRat(2, 1),
					AltFactor:  weightedTestRat(1, 1),
				},
			},
		}
		if rec, err := CertifyForcedExponentBatch(forged); err == nil || rec != nil {
			t.Fatal("accepted forced-exponent proposal with factors unrelated to prime/exponent")
		}
		if err := VerifyForcedExponentBatchReceipt(&ForcedExponentBatchReceipt{
			ForcedExponentBatchSpec: forged,
			Status:                  "excluded",
		}); err == nil {
			t.Fatal("verified forced-exponent receipt with factors unrelated to prime/exponent")
		}
	})

	t.Run("malformed_batch", func(t *testing.T) {
		if err := VerifyForcedExponentBatchReceipt(nil); err == nil {
			t.Fatal("accepted nil batch receipt")
		}
		for _, tc := range []struct {
			name   string
			mutate func(*ForcedExponentBatchReceipt)
		}{
			{
				"empty_proposals",
				func(r *ForcedExponentBatchReceipt) { r.Proposals = nil },
			},
			{
				"duplicate_prime",
				func(r *ForcedExponentBatchReceipt) { r.Proposals[1].Prime = r.Proposals[0].Prime },
			},
			{
				"composite_prime",
				func(r *ForcedExponentBatchReceipt) { r.Proposals[0].Prime = 49 },
			},
			{
				"zero_exponent",
				func(r *ForcedExponentBatchReceipt) { r.Proposals[0].ForcedExp = 0 },
			},
			{
				"noncanonical_upper_bound",
				func(r *ForcedExponentBatchReceipt) {
					r.CommonUpperBound = ExactRat{Num: big.NewInt(4), Den: big.NewInt(2)}
				},
			},
			{
				"nonpositive_target",
				func(r *ForcedExponentBatchReceipt) { r.Target = weightedTestRat(0, 1) },
			},
			{
				"nil_best_factor",
				func(r *ForcedExponentBatchReceipt) { r.Proposals[0].BestFactor = ExactRat{} },
			},
			{
				"zero_alternative",
				func(r *ForcedExponentBatchReceipt) {
					r.Proposals[0].AltFactor = weightedTestRat(0, 1)
				},
			},
			{
				"wrong_status",
				func(r *ForcedExponentBatchReceipt) { r.Status = "inconclusive" },
			},
		} {
			tc := tc
			t.Run(tc.name, func(t *testing.T) {
				rec, err := CertifyForcedExponentBatch(spec)
				if err != nil {
					t.Fatal(err)
				}
				tc.mutate(rec)
				if err := VerifyForcedExponentBatchReceipt(rec); err == nil {
					t.Fatal("accepted malformed forced-exponent batch")
				}
			})
		}
	})
}

func TestWeightedProductBoundTamperRejections(t *testing.T) {
	a := uint64(242)
	spec := WeightedProductSpec{
		Cutoff: 43,
		Budget: 4,
		Target: weightedTestRat(3, 1),
		Mandatory: []MandatoryPrimeConstraint{
			{
				Prime:                3389,
				AllowedExps:          []uint64{2},
				DividesTwoPowPlusOne: &a,
			},
		},
	}

	if err := VerifyWeightedProductBoundReceipt(nil); err == nil {
		t.Fatal("accepted nil weighted product receipt")
	}

	tests := []struct {
		name   string
		mutate func(*testing.T, *WeightedProductReceipt)
	}{
		{
			"changed_cutoff",
			func(_ *testing.T, r *WeightedProductReceipt) {
				r.Cutoff = 44
			},
		},
		{
			"cutoff_below_five",
			func(_ *testing.T, r *WeightedProductReceipt) {
				r.Cutoff = 4
			},
		},
		{
			"missing_prime",
			func(_ *testing.T, r *WeightedProductReceipt) {
				r.Factors = append(r.Factors[:1], r.Factors[2:]...)
			},
		},
		{
			"missing_mandatory_tail",
			func(_ *testing.T, r *WeightedProductReceipt) {
				r.Factors = r.Factors[:len(r.Factors)-1]
			},
		},
		{
			"extra_prime",
			func(_ *testing.T, r *WeightedProductReceipt) {
				r.Factors = append(r.Factors, WeightedPrimeFactor{
					Prime:          3391,
					AdjustedFactor: weightedTestRat(1, 1),
				})
			},
		},
		{
			"mandatory_absent",
			func(t *testing.T, r *WeightedProductReceipt) {
				f := weightedTestFindFactor(t, r, 3389)
				f.SelectedExp = 0
				f.Weight = 0
				f.AdjustedFactor = weightedTestRat(1, 1)
			},
		},
		{
			"mandatory_flag",
			func(t *testing.T, r *WeightedProductReceipt) {
				weightedTestFindFactor(t, r, 3389).Mandatory = false
			},
		},
		{
			"wrong_weight",
			func(_ *testing.T, r *WeightedProductReceipt) {
				r.Factors[0].Weight++
			},
		},
		{
			"wrong_adjusted_factor",
			func(_ *testing.T, r *WeightedProductReceipt) {
				r.Factors[0].AdjustedFactor = weightedTestRat(3, 2)
			},
		},
		{
			"nonmaximizing_state",
			func(t *testing.T, r *WeightedProductReceipt) {
				f := weightedTestFindFactor(t, r, 7)
				f.SelectedExp = 0
				f.Weight = 0
				f.AdjustedFactor = weightedTestRat(1, 1)
			},
		},
		{
			"wrong_upper_bound",
			func(_ *testing.T, r *WeightedProductReceipt) {
				r.UpperBound = weightedTestRat(1, 1)
			},
		},
		{
			"wrong_nontrivial_count",
			func(_ *testing.T, r *WeightedProductReceipt) {
				r.NontrivialCount++
			},
		},
		{
			"excluded_at_equality",
			func(_ *testing.T, r *WeightedProductReceipt) {
				r.Target = weightedRatClone(r.UpperBound)
				r.Status = "excluded"
			},
		},
		{
			"excluded_above_target",
			func(_ *testing.T, r *WeightedProductReceipt) {
				r.Target = weightedTestRat(1, 2)
				r.Status = "excluded"
			},
		},
		{
			"inconclusive_below_target",
			func(_ *testing.T, r *WeightedProductReceipt) {
				r.Status = "inconclusive"
			},
		},
		{
			"unknown_status",
			func(_ *testing.T, r *WeightedProductReceipt) {
				r.Status = "verified"
			},
		},
		{
			"false_divisibility",
			func(_ *testing.T, r *WeightedProductReceipt) {
				bad := uint64(241)
				r.Mandatory[0].DividesTwoPowPlusOne = &bad
			},
		},
		{
			"unsorted_primes",
			func(_ *testing.T, r *WeightedProductReceipt) {
				r.Factors[0], r.Factors[1] = r.Factors[1], r.Factors[0]
			},
		},
		{
			"duplicate_prime",
			func(_ *testing.T, r *WeightedProductReceipt) {
				r.Factors[1] = r.Factors[0]
			},
		},
		{
			"price_below_tail",
			func(_ *testing.T, r *WeightedProductReceipt) {
				r.Price = weightedTestRat(45, 44)
			},
		},
		{
			"missing_price",
			func(_ *testing.T, r *WeightedProductReceipt) {
				r.Price = ExactRat{}
			},
		},
		{
			"zero_price",
			func(_ *testing.T, r *WeightedProductReceipt) {
				r.Price = weightedTestRat(0, 1)
			},
		},
		{
			"prefactor_below_one",
			func(_ *testing.T, r *WeightedProductReceipt) {
				r.Prefactor = weightedTestRat(1, 2)
			},
		},
		{
			"missing_prefactor",
			func(_ *testing.T, r *WeightedProductReceipt) {
				r.Prefactor = ExactRat{}
			},
		},
		{
			"zero_target",
			func(_ *testing.T, r *WeightedProductReceipt) {
				r.Target = weightedTestRat(0, 1)
			},
		},
		{
			"nil_target_numerator",
			func(_ *testing.T, r *WeightedProductReceipt) {
				r.Target.Num = nil
			},
		},
		{
			"negative_denominator",
			func(_ *testing.T, r *WeightedProductReceipt) {
				r.Target.Den = big.NewInt(-1)
			},
		},
		{
			"zero_denominator",
			func(_ *testing.T, r *WeightedProductReceipt) {
				r.Price.Den = big.NewInt(0)
			},
		},
		{
			"noncanonical_price",
			func(_ *testing.T, r *WeightedProductReceipt) {
				r.Price.Num.Mul(r.Price.Num, big.NewInt(2))
				r.Price.Den.Mul(r.Price.Den, big.NewInt(2))
			},
		},
		{
			"noncanonical_factor",
			func(_ *testing.T, r *WeightedProductReceipt) {
				f := &r.Factors[0].AdjustedFactor
				f.Num.Mul(f.Num, big.NewInt(2))
				f.Den.Mul(f.Den, big.NewInt(2))
			},
		},
		{
			"noncanonical_upper_bound",
			func(_ *testing.T, r *WeightedProductReceipt) {
				r.UpperBound.Num.Mul(r.UpperBound.Num, big.NewInt(2))
				r.UpperBound.Den.Mul(r.UpperBound.Den, big.NewInt(2))
			},
		},
		{
			"missing_allowed_exponents",
			func(_ *testing.T, r *WeightedProductReceipt) {
				r.Mandatory[0].AllowedExps = nil
			},
		},
		{
			"empty_allowed_exponents",
			func(_ *testing.T, r *WeightedProductReceipt) {
				r.Mandatory[0].AllowedExps = []uint64{}
			},
		},
		{
			"zero_allowed_exponent",
			func(_ *testing.T, r *WeightedProductReceipt) {
				r.Mandatory[0].AllowedExps = []uint64{0, 2}
			},
		},
		{
			"duplicate_allowed_exponent",
			func(_ *testing.T, r *WeightedProductReceipt) {
				r.Mandatory[0].AllowedExps = []uint64{2, 2}
			},
		},
		{
			"descending_allowed_exponents",
			func(_ *testing.T, r *WeightedProductReceipt) {
				r.Mandatory[0].AllowedExps = []uint64{2, 1}
			},
		},
		{
			"duplicate_mandatory_prime",
			func(_ *testing.T, r *WeightedProductReceipt) {
				r.Mandatory = append(r.Mandatory, r.Mandatory[0])
			},
		},
		{
			"composite_mandatory_prime",
			func(_ *testing.T, r *WeightedProductReceipt) {
				r.Mandatory[0].Prime = 49
			},
		},
		{
			"override_at_cutoff",
			func(_ *testing.T, r *WeightedProductReceipt) {
				r.OptionalOverrides = []OptionalPrimeOverride{
					{Prime: 43, ForbiddenExp1: true},
				}
			},
		},
		{
			"composite_override",
			func(_ *testing.T, r *WeightedProductReceipt) {
				r.OptionalOverrides = []OptionalPrimeOverride{
					{Prime: 25, ForbiddenExp1: true},
				}
			},
		},
		{
			"duplicate_override",
			func(_ *testing.T, r *WeightedProductReceipt) {
				r.OptionalOverrides = []OptionalPrimeOverride{
					{Prime: 7, ForbiddenExp1: true},
					{Prime: 7, ForbiddenExp1: true},
				}
			},
		},
		{
			"mandatory_override_overlap",
			func(_ *testing.T, r *WeightedProductReceipt) {
				r.Mandatory = append(r.Mandatory, MandatoryPrimeConstraint{
					Prime:       7,
					AllowedExps: []uint64{1, 2},
				})
				r.OptionalOverrides = []OptionalPrimeOverride{
					{Prime: 7, ForbiddenExp1: true},
				}
			},
		},
	}

	for _, tc := range tests {
		tc := tc
		t.Run(tc.name, func(t *testing.T) {
			rec := weightedTestCertify(t, spec, "excluded")
			tc.mutate(t, rec)
			if err := VerifyWeightedProductBoundReceipt(rec); err == nil {
				t.Fatal("accepted tampered weighted product receipt")
			}
		})
	}

	t.Run("equality_is_inconclusive", func(t *testing.T) {
		rec := weightedTestCertify(t, spec, "excluded")
		rec.Target = weightedRatClone(rec.UpperBound)
		rec.Status = "inconclusive"
		if err := VerifyWeightedProductBoundReceipt(rec); err != nil {
			t.Fatalf("legitimate equality must be inconclusive: %v", err)
		}
	})

	t.Run("certifier_rejects_unsound_tail", func(t *testing.T) {
		bad := spec
		bad.Price = weightedTestRat(45, 44)
		if rec, err := CertifyWeightedProductBound(bad); err == nil || rec != nil {
			t.Fatal("certifier accepted unsound tail price")
		}
	})

	t.Run("certifier_rejects_explicit_empty_exponents", func(t *testing.T) {
		bad := spec
		bad.Mandatory = []MandatoryPrimeConstraint{
			{Prime: 3389, AllowedExps: []uint64{}},
		}
		if rec, err := CertifyWeightedProductBound(bad); err == nil || rec != nil {
			t.Fatal("certifier accepted explicitly empty mandatory states")
		}
	})

	t.Run("receipt_owns_inputs", func(t *testing.T) {
		exponent := uint64(242)
		input := WeightedProductSpec{
			Cutoff:    43,
			Budget:    4,
			Price:     weightedTestRat(44, 43),
			Prefactor: weightedTestRat(1, 1),
			Target:    weightedTestRat(3, 1),
			Mandatory: []MandatoryPrimeConstraint{
				{
					Prime:                3389,
					AllowedExps:          []uint64{2},
					DividesTwoPowPlusOne: &exponent,
				},
			},
			OptionalOverrides: []OptionalPrimeOverride{
				{Prime: 7, ForbiddenExp1: true},
			},
		}
		rec := weightedTestCertify(t, input, "excluded")
		input.Price.Num.SetUint64(0)
		input.Prefactor.Den.SetUint64(0)
		input.Target.Num.SetUint64(0)
		input.Mandatory[0].AllowedExps[0] = 0
		input.OptionalOverrides[0].Prime = 9
		exponent = 241
		if err := VerifyWeightedProductBoundReceipt(rec); err != nil {
			t.Fatalf("input mutation changed receipt: %v", err)
		}
	})
}

func TestWeightedProductBoundExactArithmetic(t *testing.T) {
	t.Run("canonicalization", func(t *testing.T) {
		num := big.NewInt(-12)
		den := big.NewInt(18)
		r, err := newExactRat(num, den)
		if err != nil {
			t.Fatal(err)
		}
		if r.Num.Cmp(big.NewInt(-2)) != 0 || r.Den.Cmp(big.NewInt(3)) != 0 {
			t.Fatalf("canonical fraction = %s/%s, want -2/3", r.Num, r.Den)
		}
		num.SetInt64(1)
		den.SetInt64(1)
		if r.Num.Cmp(big.NewInt(-2)) != 0 || r.Den.Cmp(big.NewInt(3)) != 0 {
			t.Fatal("canonical rational aliases constructor arguments")
		}

		for _, bad := range []ExactRat{
			{},
			{Num: nil, Den: big.NewInt(1)},
			{Num: big.NewInt(1), Den: nil},
			{Num: big.NewInt(1), Den: big.NewInt(0)},
			{Num: big.NewInt(1), Den: big.NewInt(-1)},
		} {
			if _, err := newExactRat(bad.Num, bad.Den); err == nil {
				t.Fatal("accepted invalid rational constructor arguments")
			}
		}
	})

	t.Run("strict_large_cross_products", func(t *testing.T) {
		n := new(big.Int).Lsh(big.NewInt(1), 512)
		a := ExactRat{
			Num: new(big.Int).Add(n, big.NewInt(1)),
			Den: new(big.Int).Set(n),
		}
		b := ExactRat{
			Num: new(big.Int).Set(n),
			Den: new(big.Int).Sub(n, big.NewInt(1)),
		}
		// (n+1)(n-1) = n^2-1, so these cross-products differ by one.
		if !exactRatLess(a, b) || exactRatLess(b, a) {
			t.Fatal("failed strict comparison with cross-products differing by one")
		}
		if exactRatLess(a, a) || !exactRatGreaterOrEqual(a, a) {
			t.Fatal("strict comparison mishandled equality")
		}
		if !exactRatGreaterOrEqual(b, a) || exactRatGreaterOrEqual(a, b) {
			t.Fatal("greater-or-equal comparison disagrees with exact ordering")
		}

		product := exactRatMul(a, b)
		if !weightedRatEqual(exactRatDiv(product, b), a) {
			t.Fatal("exact multiplication/division round trip failed")
		}
		if !weightedRatEqual(exactRatPow(a, 0), weightedTestRat(1, 1)) {
			t.Fatal("zeroth power is not one")
		}
		if !weightedRatEqual(exactRatPow(a, 3), exactRatMul(a, exactRatMul(a, a))) {
			t.Fatal("exact integer exponentiation disagrees with multiplication")
		}
	})

	t.Run("empty_sieve_and_mandatory_cutoff", func(t *testing.T) {
		empty := weightedTestCertify(t, WeightedProductSpec{
			Cutoff: 5,
			Budget: 0,
			Target: weightedTestRat(1, 1),
		}, "inconclusive")
		if len(empty.Factors) != 0 || empty.NontrivialCount != 0 ||
			!weightedRatEqual(empty.UpperBound, weightedTestRat(1, 1)) {
			t.Fatal("incorrect empty product")
		}

		rec := weightedTestCertify(t, WeightedProductSpec{
			Cutoff: 5,
			Price:  weightedTestRat(0, 1),
			Target: weightedTestRat(1, 1),
			Mandatory: []MandatoryPrimeConstraint{
				{Prime: 7},
				{Prime: 5},
			},
		}, "excluded")
		if len(rec.Factors) != 2 || rec.Factors[0].Prime != 5 || rec.Factors[1].Prime != 7 {
			t.Fatal("mandatory primes at and above cutoff are not sorted exactly once")
		}
		if !weightedRatEqual(rec.Price, weightedTestRat(6, 5)) {
			t.Fatal("zero input price did not receive the tail default")
		}
		if len(rec.Mandatory[0].AllowedExps) != 2 ||
			rec.Mandatory[0].AllowedExps[0] != 1 ||
			rec.Mandatory[0].AllowedExps[1] != 2 {
			t.Fatal("incorrect default states for mandatory prime congruent to 1 modulo 3")
		}
		if len(rec.Mandatory[1].AllowedExps) != 1 ||
			rec.Mandatory[1].AllowedExps[0] != 2 {
			t.Fatal("incorrect default states for mandatory prime congruent to 2 modulo 3")
		}
		for _, f := range rec.Factors {
			if !f.Mandatory || f.SelectedExp == 0 {
				t.Fatalf("mandatory prime %d opted out", f.Prime)
			}
		}
	})

	t.Run("sieve_coverage", func(t *testing.T) {
		for _, cutoff := range []uint64{5, 6, 7, 8, 25, 26, 49, 50, 97, 98, 3037, 3500} {
			var got []uint64
			if err := weightedSieve(cutoff, func(p uint64) error {
				got = append(got, p)
				return nil
			}); err != nil {
				t.Fatal(err)
			}

			index := 0
			for p := uint64(5); p < cutoff; p += 2 {
				prime := true
				for d := uint64(3); d <= p/d; d += 2 {
					if p%d == 0 {
						prime = false
						break
					}
				}
				if !prime {
					continue
				}
				if index >= len(got) || got[index] != p {
					t.Fatalf("cutoff %d: missing or misplaced prime %d", cutoff, p)
				}
				index++
			}
			if index != len(got) {
				t.Fatalf("cutoff %d: unexpected extra sieve entries", cutoff)
			}
		}
	})

	t.Run("deterministic_primality", func(t *testing.T) {
		for _, p := range []uint64{2, 3, 5, 61, 599, 1109, 3389, 18446744073709551557} {
			if !weightedIsPrime(p) {
				t.Fatalf("rejected prime %d", p)
			}
		}
		for _, n := range []uint64{
			0, 1, 4, 9, 25, 49, 341, 561, 3215031751,
			341550071728321, 3825123056546413051, 18446744073709551615,
		} {
			if weightedIsPrime(n) {
				t.Fatalf("accepted composite or nonprime %d", n)
			}
		}
	})

	t.Run("invalid_collision_sources", func(t *testing.T) {
		for _, tc := range []struct {
			target  uint64
			sources []PrimePowerSource
		}{
			{49, []PrimePowerSource{{BasePrime: 97, Exp: 1}}},
			{7, nil},
			{7, []PrimePowerSource{{BasePrime: 97, Exp: 0}}},
			{7, []PrimePowerSource{{BasePrime: 48, Exp: 1}}},
			{7, []PrimePowerSource{
				{BasePrime: 97, Exp: 1},
				{BasePrime: 49, Exp: 1},
			}},
		} {
			if err := VerifySuccessorValuationCollision(tc.target, 1, tc.sources); err == nil {
				t.Fatalf("accepted malformed collision for target %d, sources %+v",
					tc.target, tc.sources)
			}
		}
	})
}

func TestWeightedProductBoundResourceCaps(t *testing.T) {
	huge := new(big.Int).Lsh(big.NewInt(1), uint(maxWeightedRatBits+1))
	hugeRat := ExactRat{Num: new(big.Int).Add(huge, big.NewInt(1)), Den: big.NewInt(1)}
	target := ExactRat{Num: big.NewInt(2), Den: big.NewInt(1)}

	if _, err := CertifyWeightedProductBound(WeightedProductSpec{
		Cutoff: maxWeightedCutoff + 1,
		Budget: 1,
		Target: target,
	}); err == nil {
		t.Fatal("expected cutoff cap rejection")
	}
	if _, err := CertifyWeightedProductBound(WeightedProductSpec{
		Cutoff: 10,
		Budget: maxWeightedBudget + 1,
		Target: target,
	}); err == nil {
		t.Fatal("expected budget cap rejection")
	}
	if _, err := CertifyWeightedProductBound(WeightedProductSpec{
		Cutoff: 10,
		Budget: 1,
		Target: target,
		Mandatory: []MandatoryPrimeConstraint{
			{Prime: 7, AllowedExps: []uint64{maxWeightedExp + 1}},
		},
	}); err == nil {
		t.Fatal("expected mandatory exponent cap rejection")
	}
	if _, err := CertifyWeightedProductBound(WeightedProductSpec{
		Cutoff: 10,
		Budget: 1,
		Target: hugeRat,
	}); err == nil {
		t.Fatal("expected target bit-length cap rejection")
	}
	if _, err := CertifyForcedExponentBatch(ForcedExponentBatchSpec{
		CommonUpperBound: hugeRat,
		Target:           target,
		Proposals: []ForcedExponentProposal{{
			Prime:      7,
			ForcedExp:  2,
			BestFactor: ExactRat{Num: big.NewInt(50), Den: big.NewInt(49)},
			AltFactor:  ExactRat{Num: big.NewInt(344), Den: big.NewInt(343)},
		}},
	}); err == nil {
		t.Fatal("expected forced-exponent batch bit-length cap rejection")
	}
	if _, err := CertifyForcedExponentBatch(ForcedExponentBatchSpec{
		CommonUpperBound: ExactRat{Num: big.NewInt(3), Den: big.NewInt(2)},
		Target:           target,
		Proposals: []ForcedExponentProposal{{
			Prime:      7,
			ForcedExp:  maxWeightedExp + 1,
			BestFactor: ExactRat{Num: big.NewInt(50), Den: big.NewInt(49)},
			AltFactor:  ExactRat{Num: big.NewInt(344), Den: big.NewInt(343)},
		}},
	}); err == nil {
		t.Fatal("expected forced-exponent batch exponent cap rejection")
	}
	if err := VerifySuccessorValuationCollision(7, 1, []PrimePowerSource{
		{BasePrime: 97, Exp: maxWeightedExp + 1},
	}); err == nil {
		t.Fatal("expected successor valuation collision exponent cap rejection")
	}
}

func TestWeightedProductBoundIntermediateBitCap(t *testing.T) {
	// An 8192-bit price raised to Budget=4096 would exceed 33M bits without
	// intermediate power bounds; must fail closed immediately.
	bigDen := new(big.Int).Lsh(big.NewInt(1), uint(maxWeightedRatBits-1))
	bigNum := new(big.Int).Add(bigDen, big.NewInt(1))
	price := ExactRat{Num: bigNum, Den: bigDen}
	if _, err := CertifyWeightedProductBound(WeightedProductSpec{
		Cutoff: 10,
		Price:  price,
		Budget: maxWeightedBudget,
		Target: ExactRat{Num: big.NewInt(2), Den: big.NewInt(1)},
	}); err == nil {
		t.Fatal("expected intermediate bit cap rejection for large Price^Budget")
	}
}
