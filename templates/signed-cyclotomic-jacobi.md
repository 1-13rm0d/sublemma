# Signed Cyclotomic Jacobi Lemma

## Mathematical shape

For an integer $u > 1$ with $u \equiv 1 \pmod 4$ and odd coprime positive integers $i, j$, the normalized signed cyclotomic / repunit values

$$L_n(-u) = \frac{(-u)^n - 1}{-u - 1}$$

satisfy the Jacobi-symbol identity

$$\left(\frac{L_i(-u)}{L_j(-u)}\right) = 1.$$

In particular, this yields direct congruence obstructions of the form

$$L_q(-u) \ne q y^2$$

with **zero divisor-sum or Euler assumptions**.

## Non-origin consumer families

- Signed repunit equations
- Cyclotomic Diophantine equations $L_q(-u) = q y^2$
- Prime-power parity and quadratic-residue obstructions on alternating geometric sums

## Verification checklist

- Check small odd coprime pairs $(i, j)$ and $u \equiv 1 \pmod 4$ with exact integer Jacobi symbol computation (zero floating-point operations).
- Include negative controls with $u \equiv 3 \pmod 4$ and non-coprime $(i, j)$ to confirm the hypotheses are necessary.
- When embedding inside a larger proof script, bind the verified `(u, i, j)` target tuple from the caller rather than trusting self-reported certificate fields.
