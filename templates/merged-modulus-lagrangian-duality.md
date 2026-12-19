# Merged-Modulus Lagrangian Weak Duality

## Mathematical shape

Proving that a multiplicative abundance / weight product

$$\prod_{p \in S} \frac{\sigma(p^e)}{p^e}$$

cannot exceed a target threshold $k$ when candidate prime factors are constrained
by **overlapping arithmetic-progression return-order caps** (e.g., primes grouped
by multiplicative orders modulo several small primes).

## Non-origin consumer families

- Odd multiperfect numbers ($k = 4, 6, 8, 2p_0^\beta$)
- Weird, pseudoperfect, and practical number exclusions
- General weighted disjoint packing over overlapping arithmetic progressions

## Method overview

1. **Why greedy matching fails:** Matching primes greedily against progression caps can strictly underestimate the maximum achievable disjoint weight sum.
2. **Exact Lagrangian dual certificate:** Merge moduli cleanly, split underfilled progressions explicitly, and emit an exact `Fraction`/`int` weak-duality certificate with monotone sentinel envelopes covering all tail contributions.
3. **Independent coverage binding (critical invariant):**
   - Derive expected subcase configuration and shape counts **independently** from closed-form block-cost generating functions (sharing zero code with the sweeper).
   - Bind every subcase to its exact `(parameter_spec, individual_max, cfg_cnt, shape_cnt)` tuple and verify sentinel-shape completeness **before** building the envelope.
4. **Exact-verifier hygiene:**
   - Use exact integer and rational arithmetic only (zero floats; integer nanosecond timing via `time.perf_counter_ns()`).
   - Reject `bool`-as-`int` and reject `python3 -O` (`if not __debug__: raise RuntimeError(...)`).
   - Run **live mutation negative controls**: return `(0, 0)` from dual sweep functions, swap equal-size subcases, and drop shape tiers — every mutation must fail loudly.
