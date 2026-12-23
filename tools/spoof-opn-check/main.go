package main

import (
	"embed"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"math/big"
	"os"

	"github.com/1-13rm0d/sublemma/tools/internal/safefile"
	"github.com/1-13rm0d/sublemma/tools/internal/strictjson"
)

//go:embed spoofs.json
var defaultSpoofsFS embed.FS

const (
	maxSpecBytes  = 16 << 20
	maxFactors    = 64
	maxExp        = 4096
	maxFactorBits = 65536
)

// Factor represents a single base^exp factor in a spoof perfect factorization.
type Factor struct {
	Base              int64  `json:"base"`
	Exp               int64  `json:"exp"`
	IsPrime           bool   `json:"is_prime"`
	TrueFactorization string `json:"true_factorization,omitempty"`
}

// Spoof represents a spoof odd perfect factorization candidate.
type Spoof struct {
	ID          string   `json:"id"`
	Source      string   `json:"source"`
	AllPositive bool     `json:"all_positive"`
	Factors     []Factor `json:"factors"`
	Notes       string   `json:"notes,omitempty"`
}

type rawFactor struct {
	Base              *int64 `json:"base"`
	Exp               *int64 `json:"exp"`
	IsPrime           *bool  `json:"is_prime"`
	TrueFactorization string `json:"true_factorization,omitempty"`
}

type rawSpoof struct {
	ID          *string     `json:"id"`
	Source      string      `json:"source"`
	AllPositive *bool       `json:"all_positive"`
	Factors     []rawFactor `json:"factors"`
	Notes       string      `json:"notes,omitempty"`
}

// VerifyResult captures verified properties of a spoof factorization.
type VerifyResult struct {
	ID           string `json:"id"`
	AllPositive  bool   `json:"all_positive"`
	FactorCount  int    `json:"factor_count"`
	SpecialBase  int64  `json:"special_base,omitempty"`
	SpecialExp   int64  `json:"special_exp,omitempty"`
	SpecialIndex string `json:"special_index,omitempty"`
}

// sigmaSpoofFactor computes the exact geometric sum (base^(exp+1) - 1) / (base - 1)
// for odd base != +-1 and 0 < exp <= maxExp with bounded bit length.
func sigmaSpoofFactor(base, exp int64) (*big.Int, error) {
	if exp <= 0 || base == 1 || base == -1 || base%2 == 0 {
		return nil, fmt.Errorf("invalid odd spoof factor (%d^%d)", base, exp)
	}
	if exp > maxExp {
		return nil, fmt.Errorf("exponent %d exceeds limit %d", exp, maxExp)
	}
	b := big.NewInt(base)
	bits := int64(new(big.Int).Abs(b).BitLen())
	if bits*exp > maxFactorBits {
		return nil, fmt.Errorf("factor %d^%d bit length %d exceeds limit %d", base, exp, bits*exp, maxFactorBits)
	}
	num := new(big.Int).Exp(b, big.NewInt(exp+1), nil)
	num.Sub(num, big.NewInt(1))
	den := new(big.Int).Sub(b, big.NewInt(1))
	q, r := new(big.Int).QuoRem(num, den, new(big.Int))
	if r.Sign() != 0 {
		return nil, fmt.Errorf("non-exact geometric sum for %d^%d", base, exp)
	}
	return q, nil
}

// verifySpoof checks all structural, resource-bound, coprimality, primality-flag,
// and exact sigma_spoof(N) = 2*N identities for s.
func verifySpoof(s Spoof) (VerifyResult, error) {
	if s.ID == "" {
		return VerifyResult{}, errors.New("empty spoof id")
	}
	if len(s.Factors) == 0 {
		return VerifyResult{}, fmt.Errorf("%s: empty factor list", s.ID)
	}
	if len(s.Factors) > maxFactors {
		return VerifyResult{}, fmt.Errorf("%s: factor count %d exceeds limit %d", s.ID, len(s.Factors), maxFactors)
	}
	lhs := big.NewInt(1)
	rhs := big.NewInt(1)
	allPos := true
	seenSpecial := 0
	var specialBase, specialExp int64

	for i, f := range s.Factors {
		if f.Exp <= 0 || f.Base%2 == 0 || f.Base == 1 || f.Base == -1 {
			return VerifyResult{}, fmt.Errorf("%s: invalid odd spoof factor (%d^%d)", s.ID, f.Base, f.Exp)
		}
		if f.Exp > maxExp {
			return VerifyResult{}, fmt.Errorf("%s: exponent %d exceeds limit %d", s.ID, f.Exp, maxExp)
		}
		if f.Base < 0 {
			allPos = false
		}
		actualPrime := f.Base > 1 && big.NewInt(f.Base).ProbablyPrime(40)
		if actualPrime != f.IsPrime {
			return VerifyResult{}, fmt.Errorf("%s: factor %d primality mismatch (claimed %v, actual %v)", s.ID, f.Base, f.IsPrime, actualPrime)
		}
		if f.Exp%2 == 1 {
			seenSpecial++
			specialBase = f.Base
			specialExp = f.Exp
		}
		bi := new(big.Int).Abs(big.NewInt(f.Base))
		for j := i + 1; j < len(s.Factors); j++ {
			bj := new(big.Int).Abs(big.NewInt(s.Factors[j].Base))
			g := new(big.Int).GCD(nil, nil, bi, bj)
			if g.Cmp(big.NewInt(1)) != 0 {
				return VerifyResult{}, fmt.Errorf("%s: bases %d and %d not coprime (gcd=%s)", s.ID, f.Base, s.Factors[j].Base, g)
			}
		}
		sf, err := sigmaSpoofFactor(f.Base, f.Exp)
		if err != nil {
			return VerifyResult{}, fmt.Errorf("%s: %w", s.ID, err)
		}
		lhs.Mul(lhs, sf)
		rhs.Mul(rhs, new(big.Int).Exp(big.NewInt(f.Base), big.NewInt(f.Exp), nil))
	}
	if allPos != s.AllPositive {
		return VerifyResult{}, fmt.Errorf("%s: all_positive mismatch (claimed %v, actual %v)", s.ID, s.AllPositive, allPos)
	}
	rhs.Mul(rhs, big.NewInt(2))
	if lhs.Cmp(rhs) != 0 {
		return VerifyResult{}, fmt.Errorf("%s: spoof sigma mismatch: lhs=%s rhs=%s", s.ID, lhs, rhs)
	}

	res := VerifyResult{
		ID:          s.ID,
		AllPositive: s.AllPositive,
		FactorCount: len(s.Factors),
	}
	if seenSpecial == 1 {
		qk := new(big.Int).Exp(big.NewInt(specialBase), big.NewInt(specialExp), nil)
		sf, err := sigmaSpoofFactor(specialBase, specialExp)
		if err != nil {
			return VerifyResult{}, fmt.Errorf("%s: %w", s.ID, err)
		}
		sigM2 := new(big.Int).Quo(lhs, sf)
		t, r := new(big.Int).QuoRem(sigM2, qk, new(big.Int))
		if r.Sign() != 0 {
			return VerifyResult{}, fmt.Errorf("%s: q^k does not divide sigma_spoof(m^2)", s.ID)
		}
		res.SpecialBase = specialBase
		res.SpecialExp = specialExp
		res.SpecialIndex = t.String()
	}
	return res, nil
}

func decodeSpoofs(data []byte) ([]Spoof, error) {
	var raw []rawSpoof
	err := strictjson.DecodeBytes(data, &raw, strictjson.Options{
		MaxBytes:              maxSpecBytes,
		DisallowUnknownFields: true,
		RejectNulls:           true,
	})
	if err != nil {
		return nil, err
	}
	if len(raw) == 0 {
		return nil, errors.New("empty spoof list")
	}
	spoofs := make([]Spoof, len(raw))
	for i, rs := range raw {
		if rs.ID == nil {
			return nil, fmt.Errorf("spoofs[%d]: missing required field id", i)
		}
		if rs.AllPositive == nil {
			return nil, fmt.Errorf("spoofs[%d]: missing required field all_positive", i)
		}
		factors := make([]Factor, len(rs.Factors))
		for j, rf := range rs.Factors {
			if rf.Base == nil {
				return nil, fmt.Errorf("spoofs[%d].factors[%d]: missing required field base", i, j)
			}
			if rf.Exp == nil {
				return nil, fmt.Errorf("spoofs[%d].factors[%d]: missing required field exp", i, j)
			}
			if rf.IsPrime == nil {
				return nil, fmt.Errorf("spoofs[%d].factors[%d]: missing required field is_prime", i, j)
			}
			factors[j] = Factor{
				Base:              *rf.Base,
				Exp:               *rf.Exp,
				IsPrime:           *rf.IsPrime,
				TrueFactorization: rf.TrueFactorization,
			}
		}
		spoofs[i] = Spoof{
			ID:          *rs.ID,
			Source:      rs.Source,
			AllPositive: *rs.AllPositive,
			Factors:     factors,
			Notes:       rs.Notes,
		}
	}
	return spoofs, nil
}

// searchEulerSpoofs searches odd prime-power combinations m^2 = prod p_i^{e_i}
// using 3 to 5 distinct odd primes <= 47 with even exponents (e <= 6 for p <= 5,
// e <= 4 for p <= 11, e = 2 otherwise) for exact k = 1 Euler spoof perfect
// factorizations N = q * m^2 satisfying (q + 1) * sigma(m^2) = 2 * q * m^2
// with q odd, |q| > 1, and gcd(|q|, m) = 1.
func searchEulerSpoofs() []Spoof {
	primes := []int64{3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47}
	var results []Spoof

	var dfs func(idx int, maxBases int, factors []Factor, m2, sigM2 *big.Int)
	dfs = func(idx int, maxBases int, factors []Factor, m2, sigM2 *big.Int) {
		if len(factors) >= 3 {
			denom := new(big.Int).Lsh(m2, 1)
			denom.Sub(denom, sigM2)
			if denom.Sign() != 0 {
				q, rem := new(big.Int).QuoRem(sigM2, denom, new(big.Int))
				if rem.Sign() == 0 && q.Bit(0) == 1 && q.IsInt64() {
					qi := q.Int64()
					qAbs := qi
					if qAbs < 0 {
						qAbs = -qAbs
					}
					if qAbs > 1 {
						qb := big.NewInt(qAbs)
						if new(big.Int).GCD(nil, nil, qb, m2).Cmp(big.NewInt(1)) == 0 {
							allF := make([]Factor, len(factors)+1)
							copy(allF, factors)
							allF[len(factors)] = Factor{
								Base:    qi,
								Exp:     1,
								IsPrime: qi > 1 && big.NewInt(qi).ProbablyPrime(40),
							}
							results = append(results, Spoof{
								ID:          fmt.Sprintf("euler-q%d-bases%d", qi, len(allF)),
								Source:      "exact search (q = sigma(m^2)/(2m^2 - sigma(m^2)))",
								AllPositive: qi > 0,
								Factors:     allF,
							})
						}
					}
				}
			}
		}
		if len(factors) >= maxBases {
			return
		}
		for i := idx; i < len(primes); i++ {
			p := primes[i]
			maxE := int64(2)
			if p <= 5 {
				maxE = 6
			} else if p <= 11 {
				maxE = 4
			}
			for e := int64(2); e <= maxE; e += 2 {
				pe := new(big.Int).Exp(big.NewInt(p), big.NewInt(e), nil)
				sf, err := sigmaSpoofFactor(p, e)
				if err != nil {
					continue
				}
				nextM2 := new(big.Int).Mul(m2, pe)
				nextSig := new(big.Int).Mul(sigM2, sf)
				fNext := make([]Factor, len(factors)+1)
				copy(fNext, factors)
				fNext[len(factors)] = Factor{Base: p, Exp: e, IsPrime: true}
				dfs(i+1, maxBases, fNext, nextM2, nextSig)
			}
		}
	}

	dfs(0, 5, nil, big.NewInt(1), big.NewInt(1))
	return results
}

func run(args []string, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("spoof-opn-check", flag.ContinueOnError)
	fs.SetOutput(stderr)
	specPath := fs.String("spec", "", "path to JSON array of spoof factorizations (defaults to built-in Descartes & Voight fixtures)")
	doSearch := fs.Bool("search", false, "search for exact k=1 Euler spoofs (3..5 even-exponent prime bases <= 47 with caps 6/4/2, plus q^1)")
	outPath := fs.String("out", "", "optional output JSON file when -search is set")
	if err := fs.Parse(args); err != nil {
		return 2
	}
	if fs.NArg() != 0 {
		fmt.Fprintln(stderr, "unexpected positional arguments")
		return 2
	}
	if *doSearch && *specPath != "" {
		fmt.Fprintln(stderr, "-search and -spec are mutually exclusive")
		return 2
	}
	if *outPath != "" && !*doSearch {
		fmt.Fprintln(stderr, "-out requires -search")
		return 2
	}

	if *doSearch {
		found := searchEulerSpoofs()
		for _, s := range found {
			if _, err := verifySpoof(s); err != nil {
				fmt.Fprintf(stderr, "internal verification failure: %v\n", err)
				return 1
			}
		}
		encoded, err := json.MarshalIndent(found, "", "  ")
		if err != nil {
			fmt.Fprintf(stderr, "marshal: %v\n", err)
			return 1
		}
		encoded = append(encoded, '\n')
		if *outPath != "" {
			if err := safefile.WriteAtomic(*outPath, encoded, 0o644); err != nil {
				fmt.Fprintf(stderr, "write %s: %v\n", *outPath, err)
				return 1
			}
		} else {
			if _, err := stdout.Write(encoded); err != nil {
				fmt.Fprintf(stderr, "stdout: %v\n", err)
				return 1
			}
		}
		return 0
	}

	var data []byte
	var err error
	if *specPath != "" {
		var exists bool
		data, exists, err = safefile.ReadRegularBounded(*specPath, maxSpecBytes, "spec")
		if err == nil && !exists {
			err = fmt.Errorf("open %s: %w", *specPath, os.ErrNotExist)
		}
	} else {
		data, err = defaultSpoofsFS.ReadFile("spoofs.json")
	}
	if err != nil {
		fmt.Fprintf(stderr, "read spec: %v\n", err)
		return 1
	}
	spoofs, err := decodeSpoofs(data)
	if err != nil {
		fmt.Fprintf(stderr, "parse spec: %v\n", err)
		return 1
	}
	results := make([]VerifyResult, 0, len(spoofs))
	for _, s := range spoofs {
		res, err := verifySpoof(s)
		if err != nil {
			fmt.Fprintf(stderr, "FAIL: %v\n", err)
			return 1
		}
		results = append(results, res)
	}
	encoded, err := json.MarshalIndent(results, "", "  ")
	if err != nil {
		fmt.Fprintf(stderr, "marshal: %v\n", err)
		return 1
	}
	encoded = append(encoded, '\n')
	if _, err := stdout.Write(encoded); err != nil {
		fmt.Fprintf(stderr, "stdout: %v\n", err)
		return 1
	}
	return 0
}

func main() {
	os.Exit(run(os.Args[1:], os.Stdout, os.Stderr))
}
