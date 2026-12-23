package main

import (
	"fmt"
	"strconv"
	"strings"
)

// leanCore uses only the automatically available Init environment. All
// arithmetic is on Nat, and every recursive definition consumes structural
// Nat fuel or an explicitly decreasing list. No external evaluator is used.
const leanCore = `private def noDivisorUpTo (n : Nat) : Nat -> Bool
  | 0 => true
  | 1 => true
  | d + 2 =>
    let div := d + 2
    ((div * div > n) || (n % div != 0)) && noDivisorUpTo n (d + 1)

private def isPrimeCert (q maxDiv : Nat) : Bool :=
  decide (2 <= q) &&
  decide (maxDiv <= 65) &&
  decide (q < (maxDiv + 1) * (maxDiv + 1)) &&
  noDivisorUpTo q maxDiv

private def stripFactor (n q : Nat) : Nat -> Nat
  | 0 => n
  | k + 1 =>
    if n % q == 0 then
      stripFactor (n / q) q k
    else
      n

private def coverFactorsAux (n prev : Nat) : List (Prod Nat Nat) -> Bool
  | [] => n == 1
  | (q, maxDiv) :: rest =>
    decide (prev < q) &&
    isPrimeCert q maxDiv &&
    n % q == 0 &&
    coverFactorsAux (stripFactor n q 13) q rest

private def allPrimeFactorsCovered (d : Nat) (qs : List (Prod Nat Nat)) : Bool :=
  coverFactorsAux d 1 qs

private def gf2ValidTaps (bound : Nat) : List Nat -> Bool
  | [] => false
  | t :: rest =>
    decide (t < bound) &&
    if t == 0 then rest.isEmpty else gf2ValidTaps t rest

private def gf2SpreadAux (a : Nat) : Nat -> Nat
  | 0 => 0
  | k + 1 =>
    (a &&& 1) ||| (gf2SpreadAux (a >>> 1) k <<< 15)

private def gf2Spread (a d : Nat) : Nat :=
  gf2SpreadAux a d

private def gf2FoldSpreadAux (p : Nat) (d : Nat) (lowTaps : List Nat) : Nat -> Nat
  | 0 => p
  | k + 1 =>
    if ((p >>> (15 * (d + k))) &&& 1) == 0 then
      gf2FoldSpreadAux p d lowTaps k
    else
      gf2FoldSpreadAux
        (lowTaps.foldl (fun acc t => acc ^^^ (1 <<< (15 * (k + t)))) p)
        d lowTaps k

private def gf2ExtractParity (p : Nat) : Nat -> Nat
  | 0 => 0
  | k + 1 =>
    (p &&& 1) ||| (gf2ExtractParity (p >>> 15) k <<< 1)

private def gf2SpreadMulFold (a b d : Nat) (lowTaps : List Nat) : Nat :=
  let p := gf2Spread a d * gf2Spread b d
  gf2ExtractParity (gf2FoldSpreadAux p d lowTaps (d - 1)) d

private def gf2SquareMod (a d : Nat) (lowTaps : List Nat) : Nat :=
  gf2SpreadMulFold a a d lowTaps

private def gf2FrobIter (a d : Nat) (lowTaps : List Nat) : Nat -> Nat
  | 0 => a
  | k + 1 =>
    gf2FrobIter (gf2SquareMod a d lowTaps) d lowTaps k

private def gf2CheckSteps (d : Nat) (lowTaps : List Nat) (prev y : Nat) :
    List (Prod Nat (Prod Nat Nat)) -> Bool
  | [] =>
    gf2FrobIter y d lowTaps (d - prev) == 2
  | (q, (_, v)) :: rest =>
    let e := d / q
    decide (prev < e) &&
    decide (e < d) &&
    decide (0 < v) &&
    decide (v < (1 <<< d)) &&
    let z := gf2FrobIter y d lowTaps (e - prev)
    gf2SpreadMulFold v (z ^^^ 2) d lowTaps == 1 &&
    gf2CheckSteps d lowTaps e z rest

private def checkGF2Rabin (d : Nat) (lowTaps : List Nat)
    (invs : List (Prod Nat (Prod Nat Nat))) : Bool :=
  decide (2 <= d) &&
  decide (d <= 4096) &&
  gf2ValidTaps d lowTaps &&
  allPrimeFactorsCovered d (invs.map (fun e => (e.1, e.2.1))) &&
  gf2CheckSteps d lowTaps 0 2 invs.reverse

`

// primeMaxDiv supplies the largest trial divisor needed to cover sqrt(q).
// Lean independently checks both q < (maxDiv + 1)^2 and every divisor 2..maxDiv.
func primeMaxDiv(q uint64) int {
	maxDiv := 1
	for uint64(maxDiv+1)*uint64(maxDiv+1) <= q {
		maxDiv++
	}
	return maxDiv
}

// EmitLean emits the compact standalone certificate after independently
// verifying every supplied witness.
func EmitLean(spec Spec, witnesses []*GF2Witness, wrapper string) (string, error) {
	if wrapper != "standalone" {
		return "", fmt.Errorf("unknown Lean wrapper %q", wrapper)
	}
	if err := spec.Validate(); err != nil {
		return "", err
	}
	if len(witnesses) != len(spec.Polys) {
		return "", fmt.Errorf("%w: expected %d witnesses, got %d",
			ErrInvalidWitness, len(spec.Polys), len(witnesses))
	}
	for i, p := range spec.Polys {
		if err := VerifyWitness(p.Exponents, witnesses[i]); err != nil {
			return "", fmt.Errorf("polys[%d]: %w", i, err)
		}
	}

	source, err := renderLean(spec, witnesses, wrapper)
	if err != nil {
		return "", err
	}
	return source, nil
}

// EstimateLeanBytes returns the exact standalone byte count for structurally
// well-formed inputs without recomputing Frobenius checkpoints. Invalid inputs
// return zero.
func EstimateLeanBytes(spec Spec, witnesses []*GF2Witness) int {
	if err := spec.Validate(); err != nil || len(witnesses) != len(spec.Polys) {
		return 0
	}
	source, err := renderLean(spec, witnesses, "standalone")
	if err != nil {
		return 0
	}
	return len(source)
}

// renderLean canonicalizes every inverse before interpolation. Labels never
// enter the generated source, so even valid identifiers cannot introduce
// reserved words or affect the certificate's namespace.
func renderLean(spec Spec, witnesses []*GF2Witness, _ string) (string, error) {
	namespace, theorem := "Gf2RabinCert", "certificate"

	var out strings.Builder
	fmt.Fprintf(&out, "namespace %s\n\n", namespace)
	out.WriteString(leanCore)

	chunks := (len(spec.Polys) + leanChunkSize - 1) / leanChunkSize
	for chunk := 0; chunk < chunks; chunk++ {
		start := chunk * leanChunkSize
		end := start + leanChunkSize
		if end > len(spec.Polys) {
			end = len(spec.Polys)
		}

		fmt.Fprintf(&out, "def certChunk_%d : Bool :=\n", chunk)
		for i := start; i < end; i++ {
			p := spec.Polys[i]
			w := witnesses[i]
			d := p.Exponents[0]
			if w == nil || w.Degree != d {
				return "", fmt.Errorf("%w: polys[%d]: missing witness or degree mismatch",
					ErrInvalidWitness, i)
			}
			factors := primeFactorsUint64(uint64(d))
			if len(w.Inverses) != len(factors) {
				return "", fmt.Errorf("%w: polys[%d]: wrong inverse count",
					ErrInvalidWitness, i)
			}

			fmt.Fprintf(&out, "  checkGF2Rabin %d [", d)
			for j, t := range p.Exponents[1:] {
				if j != 0 {
					out.WriteByte(',')
				}
				out.WriteString(strconv.Itoa(t))
			}
			out.WriteString("] [")

			for j, inv := range w.Inverses {
				if inv.PrimeFactor != factors[j] {
					return "", fmt.Errorf("%w: polys[%d]: unexpected prime factor at index %d",
						ErrInvalidWitness, i, j)
				}
				v, err := parseHexBitmask(inv.InverseHex, d)
				if err != nil {
					return "", fmt.Errorf("%w: polys[%d].inverses[%d]: %v",
						ErrInvalidWitness, i, j, err)
				}
				if j != 0 {
					out.WriteByte(',')
				}
				fmt.Fprintf(&out, "(%d,(%d,0x%s))",
					inv.PrimeFactor, primeMaxDiv(inv.PrimeFactor), v.Text(16))
			}
			out.WriteByte(']')
			if i+1 < end {
				out.WriteString(" &&")
			}
			out.WriteByte('\n')
		}
		out.WriteByte('\n')
	}

	// Each chunk is independently reduced by the kernel. The enclosing
	// theorem combines the resulting equalities without evaluating the
	// polynomial checks a second time.
	fmt.Fprintf(&out, "theorem %s :\n", theorem)
	for i := 0; i < chunks; i++ {
		fmt.Fprintf(&out, "    certChunk_%d = true", i)
		if i+1 < chunks {
			out.WriteString(" /\\")
		}
		out.WriteByte('\n')
	}
	out.WriteString("    := by\n")
	for i := 0; i < chunks; i++ {
		fmt.Fprintf(&out, "  have h_chunk_%d : certChunk_%d = true := by decide +kernel\n", i, i)
	}
	out.WriteString("  exact ")
	for i := 0; i+1 < chunks; i++ {
		fmt.Fprintf(&out, "And.intro h_chunk_%d (", i)
	}
	fmt.Fprintf(&out, "h_chunk_%d", chunks-1)
	for i := 1; i < chunks; i++ {
		out.WriteByte(')')
	}
	fmt.Fprintf(&out, "\n\nend %s\n", namespace)
	return out.String(), nil
}
