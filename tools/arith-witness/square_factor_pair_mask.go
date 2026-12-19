package main

import (
	"math/big"
	"math/bits"
)

var (
	mod96SqMaskK1 [96]uint64
	mod96SqMaskK5 [96]uint64
	mod48SqMaskK1 [48]uint64
	mod48SqMaskK5 [48]uint64

	bigNinetySix  = big.NewInt(96)
	bigFortyEight = big.NewInt(48)
)

func init() {
	buildSquareResidueMasks(mod96SqMaskK1[:], mod96SqMaskK5[:])
	buildSquareResidueMasks(mod48SqMaskK1[:], mod48SqMaskK5[:])
}

// buildSquareResidueMasks constructs the masks directly from the quadratic
// residues. For either modulus q, (j+q/2)^2 is congruent to j^2 modulo q.
func buildSquareResidueMasks(k1, k5 []uint64) {
	q := len(k1)
	var square [96]bool
	for s := 0; s < q; s++ {
		square[s*s%q] = true
	}
	for m := 0; m < q; m++ {
		for j := 0; j < q/2; j++ {
			j2 := j * j % q
			bit := uint64(1) << j
			if square[(m+q-j2)%q] {
				k1[m] |= bit
			}
			if square[(m+q-5*j2%q)%q] {
				k5[m] |= bit
			}
		}
	}
}

// bigMod96 returns m modulo 96 for nonnegative m. The caller owns scratch
// and can reuse its backing storage across rows.
func bigMod96(m, scratch *big.Int) uint64 {
	return scratch.Rem(m, bigNinetySix).Uint64()
}

// residueMaskRowBudget computes the number of values that may be evaluated
// before the stop-before-evaluation step limit. Comparing the endpoint
// difference rather than the inclusive length also handles [0, MaxUint64].
func residueMaskRowBudget(lo, hi uint64, startSteps, maxSteps int64) (uint64, bool) {
	budget := uint64(maxSteps) - uint64(startSteps) - 1
	if hi-lo >= budget {
		return budget, true
	}
	return hi - lo + 1, false
}

// walkResidueMaskAsc visits the surviving values of [lo, hi] in ascending
// order. Masked-out values still consume their original logical steps.
// The caller supplies a period of 24 or 48 and a mask for that period.
func walkResidueMaskAsc(lo, hi uint64, mask uint64, period uint64, steps *int64, maxSteps int64, hitLimit *bool, fn func(val uint64) bool) bool {
	if lo > hi {
		return true
	}
	startSteps := *steps
	if startSteps >= maxSteps {
		*steps = maxSteps
		*hitLimit = true
		return false
	}

	evalCount, willHitLimit := residueMaskRowBudget(lo, hi, startSteps, maxSteps)
	mask &= (uint64(1) << period) - 1
	if evalCount != 0 && mask != 0 {
		last := lo + (evalCount - 1)
		firstBit := lo % period
		lastBit := last % period
		blockBase := lo - firstBit
		lastBase := last - lastBit
		m := mask & (^uint64(0) << firstBit)

		for {
			if blockBase == lastBase {
				m &= (uint64(1) << (lastBit + 1)) - 1
			}
			for m != 0 {
				bit := bits.TrailingZeros64(m)
				m &= m - 1
				val := blockBase + uint64(bit)
				*steps = startSteps + int64(val-lo) + 1
				if !fn(val) {
					return false
				}
			}
			if blockBase == lastBase {
				break
			}
			blockBase += period
			m = mask
		}
	}

	if willHitLimit {
		*steps = maxSteps
		*hitLimit = true
		return false
	}
	*steps = startSteps + int64(evalCount)
	return true
}

// walkResidueMaskDesc is the descending counterpart of walkResidueMaskAsc.
// In particular, an early callback stop retains the logical step of the
// candidate, not the step at the end of its residue block.
func walkResidueMaskDesc(hi, lo uint64, mask uint64, period uint64, steps *int64, maxSteps int64, hitLimit *bool, fn func(val uint64) bool) bool {
	if hi < lo {
		return true
	}
	startSteps := *steps
	if startSteps >= maxSteps {
		*steps = maxSteps
		*hitLimit = true
		return false
	}

	evalCount, willHitLimit := residueMaskRowBudget(lo, hi, startSteps, maxSteps)
	mask &= (uint64(1) << period) - 1
	if evalCount != 0 && mask != 0 {
		last := hi - (evalCount - 1)
		firstBit := hi % period
		lastBit := last % period
		blockBase := hi - firstBit
		lastBase := last - lastBit
		m := mask & ((uint64(1) << (firstBit + 1)) - 1)

		for {
			if blockBase == lastBase {
				m &= ^uint64(0) << lastBit
			}
			for m != 0 {
				bit := 63 - bits.LeadingZeros64(m)
				m &^= uint64(1) << bit
				val := blockBase + uint64(bit)
				*steps = startSteps + int64(hi-val) + 1
				if !fn(val) {
					return false
				}
			}
			if blockBase == lastBase {
				break
			}
			blockBase -= period
			m = mask
		}
	}

	if willHitLimit {
		*steps = maxSteps
		*hitLimit = true
		return false
	}
	*steps = startSteps + int64(evalCount)
	return true
}

func walkMod96Asc(lo, hi, mask uint64, steps *int64, maxSteps int64, hitLimit *bool, fn func(uint64) bool) bool {
	return walkResidueMaskAsc(lo, hi, mask, 48, steps, maxSteps, hitLimit, fn)
}

func walkMod96Desc(hi, lo, mask uint64, steps *int64, maxSteps int64, hitLimit *bool, fn func(uint64) bool) bool {
	return walkResidueMaskDesc(hi, lo, mask, 48, steps, maxSteps, hitLimit, fn)
}
