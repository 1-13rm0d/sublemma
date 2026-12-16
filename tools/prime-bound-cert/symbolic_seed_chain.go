package main

import (
	"encoding/json"
	"fmt"
	"math/big"
)

const (
	modeSymbolicSeedChain       = "symbolic_seed_chain"
	seedSourcePow2PlusOne       = "pow2_plus_one"
	seedSourceFixedSeed         = "fixed_seed"
	maxSymbolicChainD           = 65536
	maxSymbolicChainLen         = 64
	maxSymbolicPrimeBits        = 512
	maxSymbolicSeedBits         = 1024
	maxSymbolicPrimalityCerts   = 128
	maxSymbolicTotalCertNodes   = 256
	maxSymbolicTotalModPowSteps = 8192
	maxSymbolicLeanBytes        = 512 * 1024
	smallSymbolicTrialDivCap    = 10_000
	maxSymbolicPockCertFactorN  = 64
)

// SymbolicSeedArm is one directed chain of simple odd primes (> 3) starting at a seed
// divisor and ending at a supplier of TargetPrime.
type SymbolicSeedArm struct {
	SeedSource string
	Primes     []*big.Int
}

// SymbolicSeedChainSpec is the parsed, validated spec for mode="symbolic_seed_chain".
type SymbolicSeedChainSpec struct {
	D              uint64
	FixedSeed      *big.Int // non-nil when provided (required if any arm uses fixed_seed)
	TargetPrime    *big.Int
	Arms           [2]SymbolicSeedArm
	PrimalityCerts []*PocklingtonCert
}

// SymbolicSeedArmResult is the JSON summary for one verified arm.
type SymbolicSeedArmResult struct {
	SeedSource string   `json:"seed_source"`
	Primes     []string `json:"primes"`
}

// SymbolicSeedChainResult is the JSON summary for a verified symbolic_seed_chain.
type SymbolicSeedChainResult struct {
	D                    uint64                   `json:"d"`
	FixedSeed            string                   `json:"fixed_seed,omitempty"`
	TargetPrime          string                   `json:"target_prime"`
	Arms                 [2]SymbolicSeedArmResult `json:"arms"`
	TerminalSuppliers    [2]string                `json:"terminal_suppliers"`
	CertifiedPrimesCount int                      `json:"certified_primes_count"`
	PocklingtonCertsUsed int                      `json:"pocklington_certs_used"`

	// Internal ordered primality plan populated by verifySymbolicSeedChain for EmitLean.
	orderedPrimes []*big.Int
	certByPrime   map[string]*PocklingtonCert
	usesFixedSeed bool
}

type rawSymbolicSeedArm struct {
	SeedSource *string           `json:"seed_source"`
	Primes     []json.RawMessage `json:"primes"`
}

func parseSymbolicSeedChainSpec(rs *rawSpec) (*SymbolicSeedChainSpec, error) {
	if rs.SymbolicD == nil {
		return nil, fmt.Errorf("symbolic_seed_chain requires d")
	}
	if *rs.SymbolicD == 0 || *rs.SymbolicD > maxSymbolicChainD {
		return nil, fmt.Errorf("d=%d must be in 1..%d", *rs.SymbolicD, maxSymbolicChainD)
	}
	targetPrime, err := parseBigUint(rs.TargetPrime)
	if err != nil {
		return nil, fmt.Errorf("target_prime: %w", err)
	}
	if targetPrime.BitLen() > maxSymbolicPrimeBits {
		return nil, fmt.Errorf("target_prime bit length %d exceeds cap %d", targetPrime.BitLen(), maxSymbolicPrimeBits)
	}
	if len(rs.Arms) != 2 {
		return nil, fmt.Errorf("arms must contain exactly 2 arms, got %d", len(rs.Arms))
	}

	var fixedSeed *big.Int
	if len(rs.FixedSeed) > 0 && string(rs.FixedSeed) != "null" {
		fixedSeed, err = parseBigUint(rs.FixedSeed)
		if err != nil {
			return nil, fmt.Errorf("fixed_seed: %w", err)
		}
		if fixedSeed.Cmp(big.NewInt(2)) < 0 {
			return nil, fmt.Errorf("fixed_seed must be >= 2")
		}
		if fixedSeed.BitLen() > maxSymbolicSeedBits {
			return nil, fmt.Errorf("fixed_seed bit length %d exceeds cap %d", fixedSeed.BitLen(), maxSymbolicSeedBits)
		}
	}

	var arms [2]SymbolicSeedArm
	needsFixedSeed := false
	for i, ra := range rs.Arms {
		if ra.SeedSource == nil {
			return nil, fmt.Errorf("arms[%d].seed_source is required", i)
		}
		src := *ra.SeedSource
		if src != seedSourcePow2PlusOne && src != seedSourceFixedSeed {
			return nil, fmt.Errorf("arms[%d].seed_source %q must be %q or %q", i, src, seedSourcePow2PlusOne, seedSourceFixedSeed)
		}
		if src == seedSourceFixedSeed {
			needsFixedSeed = true
		}
		if len(ra.Primes) == 0 || len(ra.Primes) > maxSymbolicChainLen {
			return nil, fmt.Errorf("arms[%d].primes must have 1..%d entries", i, maxSymbolicChainLen)
		}
		primes := make([]*big.Int, len(ra.Primes))
		for j, rp := range ra.Primes {
			p, err := parseBigUint(rp)
			if err != nil {
				return nil, fmt.Errorf("arms[%d].primes[%d]: %w", i, j, err)
			}
			if p.BitLen() > maxSymbolicPrimeBits {
				return nil, fmt.Errorf("arms[%d].primes[%d] bit length %d exceeds cap %d", i, j, p.BitLen(), maxSymbolicPrimeBits)
			}
			primes[j] = p
		}
		arms[i] = SymbolicSeedArm{
			SeedSource: src,
			Primes:     primes,
		}
	}
	if needsFixedSeed && fixedSeed == nil {
		return nil, fmt.Errorf("fixed_seed is required when an arm uses seed_source=%q", seedSourceFixedSeed)
	}

	if len(rs.PrimalityCerts) > maxSymbolicPrimalityCerts {
		return nil, fmt.Errorf("primality_certs length %d exceeds cap %d", len(rs.PrimalityCerts), maxSymbolicPrimalityCerts)
	}
	certs := make([]*PocklingtonCert, 0, len(rs.PrimalityCerts))
	seenCertN := make(map[string]bool, len(rs.PrimalityCerts))
	for i, rc := range rs.PrimalityCerts {
		c, err := parsePocklington(rc.N, rc.Base, rc.Factors, 0)
		if err != nil {
			return nil, fmt.Errorf("primality_certs[%d]: %w", i, err)
		}
		if c.N.BitLen() > maxSymbolicPrimeBits {
			return nil, fmt.Errorf("primality_certs[%d].n bit length %d exceeds cap %d", i, c.N.BitLen(), maxSymbolicPrimeBits)
		}
		key := c.N.String()
		if seenCertN[key] {
			return nil, fmt.Errorf("duplicate primality_cert for n=%s", key)
		}
		seenCertN[key] = true
		certs = append(certs, c)
	}

	return &SymbolicSeedChainSpec{
		D:              *rs.SymbolicD,
		FixedSeed:      fixedSeed,
		TargetPrime:    targetPrime,
		Arms:           arms,
		PrimalityCerts: certs,
	}, nil
}

func isExcludedSmallPrime(p *big.Int) bool {
	return p.Cmp(big.NewInt(5)) < 0
}

// verifySymbolicSeedChain verifies the symbolic odd-multiple seed chain and distinct-prime
// collision, returning an exact Result with ordered Bare-Init primality plan on success.
func verifySymbolicSeedChain(spec *SymbolicSeedChainSpec, res Result) Result {
	if isExcludedSmallPrime(spec.TargetPrime) {
		res.Reason = "excluded_target_prime"
		res.Detail = fmt.Sprintf("target_prime=%s must be a prime >= 5 (excluding 2 and 3)", spec.TargetPrime.String())
		return res
	}
	for i, arm := range spec.Arms {
		seenArm := make(map[string]bool, len(arm.Primes))
		for j, p := range arm.Primes {
			if isExcludedSmallPrime(p) {
				res.Reason = "excluded_arm_prime"
				res.Detail = fmt.Sprintf("arms[%d].primes[%d]=%s must be a prime >= 5 (excluding 2 and 3)", i, j, p.String())
				return res
			}
			k := p.String()
			if seenArm[k] {
				res.Reason = "duplicate_arm_node"
				res.Detail = fmt.Sprintf("arms[%d] repeats prime %s", i, k)
				return res
			}
			seenArm[k] = true
		}
	}

	// Reject identical arms (a single path entered twice must not count twice).
	if spec.Arms[0].SeedSource == spec.Arms[1].SeedSource && len(spec.Arms[0].Primes) == len(spec.Arms[1].Primes) {
		same := true
		for i := range spec.Arms[0].Primes {
			if spec.Arms[0].Primes[i].Cmp(spec.Arms[1].Primes[i]) != 0 {
				same = false
				break
			}
		}
		if same {
			res.Reason = "duplicate_arm"
			res.Detail = "both arms specify the exact same path"
			return res
		}
	}

	// Reject identical terminal suppliers.
	last0 := spec.Arms[0].Primes[len(spec.Arms[0].Primes)-1]
	last1 := spec.Arms[1].Primes[len(spec.Arms[1].Primes)-1]
	if last0.Cmp(last1) == 0 {
		res.Reason = "identical_terminal_suppliers"
		res.Detail = fmt.Sprintf("both arms terminate at identical supplier %s", last0.String())
		return res
	}

	// Build lookup map of explicit Pocklington certificates (including nested sub-proofs),
	// enforcing global recursive node cap and rejecting any conflicting certs for the same n.
	certMap := make(map[string]*PocklingtonCert, len(spec.PrimalityCerts))
	certOrder := make([]string, 0, len(spec.PrimalityCerts))
	totalCertNodes := 0
	var indexNested func(c *PocklingtonCert, depth int) (string, string)
	indexNested = func(c *PocklingtonCert, depth int) (string, string) {
		if c == nil {
			return "", ""
		}
		if depth > maxPockDepth {
			return "pocklington_depth_exceeded", fmt.Sprintf("primality proof depth exceeds %d at %s", maxPockDepth, c.N.String())
		}
		totalCertNodes++
		if totalCertNodes > maxSymbolicTotalCertNodes {
			return "cert_budget_exceeded", fmt.Sprintf("total recursive primality certificate nodes exceed cap %d", maxSymbolicTotalCertNodes)
		}
		k := c.N.String()
		if existing, exists := certMap[k]; exists {
			if !pocklingtonCertsEqual(existing, c) {
				return "conflicting_primality_cert", fmt.Sprintf("conflicting primality certificates supplied for n=%s", k)
			}
		} else {
			certMap[k] = c
			certOrder = append(certOrder, k)
		}
		for _, f := range c.Factors {
			if f.Proof != nil {
				if reason, detail := indexNested(f.Proof, depth+1); reason != "" {
					return reason, detail
				}
			}
		}
		return "", ""
	}
	for _, c := range spec.PrimalityCerts {
		if reason, detail := indexNested(c, 0); reason != "" {
			res.Reason = reason
			res.Detail = detail
			return res
		}
	}

	// Topologically verify every needed prime (target + all arm nodes + Pocklington factor leaves).
	verified := make(map[string]bool)
	visiting := make(map[string]bool)
	orderedPrimes := make([]*big.Int, 0, 16)
	usedCerts := make(map[string]*PocklingtonCert)
	smallCap := big.NewInt(smallSymbolicTrialDivCap)

	var ensurePrime func(p *big.Int, depth int) (string, string)
	ensurePrime = func(p *big.Int, depth int) (string, string) {
		if depth > maxPockDepth {
			return "pocklington_depth_exceeded", fmt.Sprintf("primality proof depth exceeds %d at %s", maxPockDepth, p.String())
		}
		if p.BitLen() > maxSymbolicPrimeBits {
			return "prime_bits_exceeded", fmt.Sprintf("prime %s exceeds %d-bit cap", p.String(), maxSymbolicPrimeBits)
		}
		key := p.String()
		if verified[key] {
			return "", ""
		}
		if visiting[key] {
			return "cyclic_primality_cert", fmt.Sprintf("cyclic primality dependency at %s", key)
		}
		if p.Cmp(smallCap) <= 0 {
			if !p.IsUint64() || !isPrimeUint64(p.Uint64()) {
				return "composite_prime", fmt.Sprintf("n=%s is not prime", key)
			}
			verified[key] = true
			orderedPrimes = append(orderedPrimes, new(big.Int).Set(p))
			return "", ""
		}
		cert, ok := certMap[key]
		if !ok {
			return "unproved_prime", fmt.Sprintf("prime %s > %d requires an explicit Pocklington certificate in primality_certs", key, smallSymbolicTrialDivCap)
		}
		visiting[key] = true
		reason, detail := verifySymbolicPockCert(cert, certMap, depth, ensurePrime)
		delete(visiting, key)
		if reason != "" {
			return reason, detail
		}
		verified[key] = true
		usedCerts[key] = cert
		orderedPrimes = append(orderedPrimes, new(big.Int).Set(p))
		return "", ""
	}

	if reason, detail := ensurePrime(spec.TargetPrime, 0); reason != "" {
		res.Reason = reason
		res.Detail = detail
		return res
	}
	for _, arm := range spec.Arms {
		for _, p := range arm.Primes {
			if reason, detail := ensurePrime(p, 0); reason != "" {
				res.Reason = reason
				res.Detail = detail
				return res
			}
		}
	}

	// Reject any supplied primality certificate that was not used by the verified plan
	// so invalid/unrelated certificates cannot silently slip past verification.
	for _, key := range certOrder {
		if _, used := usedCerts[key]; !used {
			res.Reason = "unused_primality_cert"
			res.Detail = fmt.Sprintf("primality certificate for n=%s is unused by target_prime or arms", key)
			return res
		}
	}

	// Enforce aggregate modular-power step budget across all Pocklington certs and pow2 seed heads.
	totalModPowSteps := 0
	for _, key := range certOrder {
		cert := usedCerts[key]
		if cert == nil {
			continue
		}
		nMinus1 := new(big.Int).Sub(cert.N, big.NewInt(1))
		totalModPowSteps += nMinus1.BitLen() + 1
		for _, f := range cert.Factors {
			expQ := new(big.Int).Quo(nMinus1, f.Q)
			totalModPowSteps += expQ.BitLen() + 1
		}
		if totalModPowSteps > maxSymbolicTotalModPowSteps {
			res.Reason = "mod_pow_budget_exceeded"
			res.Detail = fmt.Sprintf("aggregate modular-power steps exceed cap %d", maxSymbolicTotalModPowSteps)
			return res
		}
	}

	// Verify seed divisibility, chain edges, and collision edges.
	two := big.NewInt(2)
	one := big.NewInt(1)
	dBig := new(big.Int).SetUint64(spec.D)
	zero := big.NewInt(0)
	usesFixed := false
	var armResults [2]SymbolicSeedArmResult

	for i, arm := range spec.Arms {
		head := arm.Primes[0]
		switch arm.SeedSource {
		case seedSourcePow2PlusOne:
			totalModPowSteps += dBig.BitLen() + 1
			if totalModPowSteps > maxSymbolicTotalModPowSteps {
				res.Reason = "mod_pow_budget_exceeded"
				res.Detail = fmt.Sprintf("aggregate modular-power steps exceed cap %d", maxSymbolicTotalModPowSteps)
				return res
			}
			// head ∣ 2^d + 1 iff 2^d % head == head - 1 (since head >= 5).
			rem := new(big.Int).Exp(two, dBig, head)
			want := new(big.Int).Sub(head, one)
			if rem.Cmp(want) != 0 {
				res.Reason = "seed_not_divisible"
				res.Detail = fmt.Sprintf("arms[%d] head %s does not divide 2^%d + 1 (2^%d mod %s = %s)", i, head.String(), spec.D, spec.D, head.String(), rem.String())
				return res
			}
		case seedSourceFixedSeed:
			usesFixed = true
			rem := new(big.Int).Mod(spec.FixedSeed, head)
			if rem.Cmp(zero) != 0 {
				res.Reason = "seed_not_divisible"
				res.Detail = fmt.Sprintf("arms[%d] head %s does not divide fixed_seed=%s", i, head.String(), spec.FixedSeed.String())
				return res
			}
		}

		// Edge divisibility: (p_j + 1) % p_{j+1} == 0.
		for j := 0; j+1 < len(arm.Primes); j++ {
			pPlus1 := new(big.Int).Add(arm.Primes[j], one)
			rem := new(big.Int).Mod(pPlus1, arm.Primes[j+1])
			if rem.Cmp(zero) != 0 {
				res.Reason = "edge_not_divisible"
				res.Detail = fmt.Sprintf("arms[%d] edge %s+1 is not divisible by %s", i, arm.Primes[j].String(), arm.Primes[j+1].String())
				return res
			}
		}

		// Terminal supplier -> collision target: (last + 1) % target == 0.
		last := arm.Primes[len(arm.Primes)-1]
		lastPlus1 := new(big.Int).Add(last, one)
		if new(big.Int).Mod(lastPlus1, spec.TargetPrime).Cmp(zero) != 0 {
			res.Reason = "collision_not_divisible"
			res.Detail = fmt.Sprintf("arms[%d] terminal supplier %s+1 is not divisible by target_prime=%s", i, last.String(), spec.TargetPrime.String())
			return res
		}

		pStrs := make([]string, len(arm.Primes))
		for j, p := range arm.Primes {
			pStrs[j] = p.String()
		}
		armResults[i] = SymbolicSeedArmResult{
			SeedSource: arm.SeedSource,
			Primes:     pStrs,
		}
	}

	out := &SymbolicSeedChainResult{
		D:                    spec.D,
		TargetPrime:          spec.TargetPrime.String(),
		Arms:                 armResults,
		TerminalSuppliers:    [2]string{last0.String(), last1.String()},
		CertifiedPrimesCount: len(orderedPrimes),
		PocklingtonCertsUsed: len(usedCerts),
		orderedPrimes:        orderedPrimes,
		certByPrime:          usedCerts,
		usesFixedSeed:        usesFixed,
	}
	if usesFixed && spec.FixedSeed != nil {
		out.FixedSeed = spec.FixedSeed.String()
	}
	res.OK = true
	res.SymbolicSeedChain = out
	return res
}

func pocklingtonCertsEqual(a, b *PocklingtonCert) bool {
	if a == nil || b == nil {
		return a == b
	}
	if a.N.Cmp(b.N) != 0 || a.Base.Cmp(b.Base) != 0 || len(a.Factors) != len(b.Factors) {
		return false
	}
	for i := range a.Factors {
		if a.Factors[i].Q.Cmp(b.Factors[i].Q) != 0 || a.Factors[i].Exp != b.Factors[i].Exp {
			return false
		}
		if !pocklingtonCertsEqual(a.Factors[i].Proof, b.Factors[i].Proof) {
			return false
		}
	}
	return true
}

// verifySymbolicPockCert checks a PocklingtonCert and recursively verifies every prime
// factor q down to Bare-Init trial-division leaves (<= smallSymbolicTrialDivCap).
func verifySymbolicPockCert(
	cert *PocklingtonCert,
	certMap map[string]*PocklingtonCert,
	depth int,
	ensurePrime func(p *big.Int, depth int) (string, string),
) (string, string) {
	n := cert.N
	a := cert.Base
	one := big.NewInt(1)
	two := big.NewInt(2)
	if n.Cmp(big.NewInt(3)) < 0 {
		return "invalid_n", fmt.Sprintf("pocklington n=%s must be >= 3", n.String())
	}
	if a.Cmp(two) < 0 || a.Cmp(n) >= 0 {
		return "invalid_base", fmt.Sprintf("pocklington base=%s must satisfy 2 <= a < n=%s", a.String(), n.String())
	}
	if len(cert.Factors) == 0 || len(cert.Factors) > maxSymbolicPockCertFactorN {
		return "invalid_factors", fmt.Sprintf("pocklington n=%s must have 1..%d factors", n.String(), maxSymbolicPockCertFactorN)
	}

	nMinus1 := new(big.Int).Sub(n, one)
	remN := new(big.Int).Set(nMinus1)
	fProd := big.NewInt(1)
	seenQ := make(map[string]bool, len(cert.Factors))

	for _, f := range cert.Factors {
		if f.Q.Cmp(two) < 0 || f.Exp <= 0 {
			return "invalid_factor", fmt.Sprintf("factor q=%s exp=%d must satisfy q >= 2 and exp >= 1", f.Q.String(), f.Exp)
		}
		if f.Q.Cmp(n) >= 0 {
			return "factor_not_smaller", fmt.Sprintf("factor q=%s must be < n=%s", f.Q.String(), n.String())
		}
		qKey := f.Q.String()
		if seenQ[qKey] {
			return "duplicate_factor", fmt.Sprintf("duplicate factor q=%s for n=%s", qKey, n.String())
		}
		seenQ[qKey] = true

		// Ensure factor q is proved prime (either <= smallSymbolicTrialDivCap or via nested/top-level cert).
		if f.Proof != nil {
			if f.Proof.N.Cmp(f.Q) != 0 {
				return "proof_n_mismatch", fmt.Sprintf("nested proof n=%s does not match factor q=%s", f.Proof.N.String(), qKey)
			}
			if _, exists := certMap[qKey]; !exists {
				certMap[qKey] = f.Proof
			}
		}
		if reason, detail := ensurePrime(f.Q, depth+1); reason != "" {
			return reason, detail
		}

		qe, ok := powBounded(f.Q, f.Exp, remN)
		if !ok {
			return "factor_does_not_divide_n_minus_1", fmt.Sprintf("q^exp=%s^%d exceeds remaining cofactor of n-1 for n=%s", qKey, f.Exp, n.String())
		}
		quot, rem := new(big.Int).QuoRem(remN, qe, new(big.Int))
		if rem.Sign() != 0 {
			return "factor_does_not_divide_n_minus_1", fmt.Sprintf("q^exp=%s^%d does not divide n-1 for n=%s", qKey, f.Exp, n.String())
		}
		remN = quot
		fProd.Mul(fProd, qe)
	}

	// Check F^2 > n (Pocklington bound).
	fSq := new(big.Int).Mul(fProd, fProd)
	if fSq.Cmp(n) <= 0 {
		return "pocklington_bound_failed", fmt.Sprintf("F^2 <= n for n=%s (F=%s)", n.String(), fProd.String())
	}

	// Fermat check: a^(n-1) mod n == 1.
	fermat := new(big.Int).Exp(a, nMinus1, n)
	if fermat.Cmp(one) != 0 {
		return "fermat_check_failed", fmt.Sprintf("a^(n-1) mod n = %s != 1 for n=%s a=%s", fermat.String(), n.String(), a.String())
	}

	// GCD check: for every distinct prime factor q | F, gcd(a^((n-1)/q) mod n - 1, n) == 1.
	for _, f := range cert.Factors {
		expQ := new(big.Int).Quo(nMinus1, f.Q)
		r := new(big.Int).Exp(a, expQ, n)
		if r.Sign() == 0 {
			return "gcd_check_failed", fmt.Sprintf("a^((n-1)/%s) mod %s == 0", f.Q.String(), n.String())
		}
		rMinus1 := new(big.Int).Sub(r, one)
		g := new(big.Int).GCD(nil, nil, rMinus1, n)
		if g.Cmp(one) != 0 {
			return "gcd_check_failed", fmt.Sprintf("gcd(a^((n-1)/%s) mod %s - 1, %s) = %s != 1", f.Q.String(), n.String(), n.String(), g.String())
		}
	}

	return "", ""
}
