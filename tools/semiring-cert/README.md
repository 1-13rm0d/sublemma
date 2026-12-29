# semiring-cert

Compute and replay canonical forms in the free commutative semiring over
natural numbers (`N`) or the Boolean ring with idempotent variables (`B`).
All indices start at zero. Run from `tools/`.

```sh
echo '{"version":1,"mode":"normalize","domain":"N","n":1,"goal":"value","steps":[{"op":"var","args":[0]},{"op":"add","args":[0,0]}]}' |
  go run ./semiring-cert normalize | go run ./semiring-cert verify
# {"poly":[[[1],2]]}

echo '{"version":1,"domain":"B","n":1,"left":{"op":"mul","args":[{"op":"var","index":0},{"op":"var","index":0}]},"right":{"op":"var","index":0}}' |
  go run ./semiring-cert equiv
# {"equivalent":true,"left":[1],"right":[1]}

echo '{"version":1,"n":2,"formula":{"op":"imp","args":[{"op":"var","index":0},{"op":"var","index":1}]}}' |
  go run ./semiring-cert anf
# The anf field is [3,1,0]. Pass the trace field alone to verify.
```

Every command reads one UTF-8 JSON object from stdin or `-in FILE`.
The three producers accept `-out FILE` to publish a new file atomically
on platforms supported by `safefile`. Otherwise results go to stdout.
Failures exit nonzero with diagnostics on stderr. Numbers must be unquoted
unsigned decimal integers without leading zeros except 0. Unknown fields,
duplicate keys, case collisions, nulls and trailing values are errors.

## Traces

Use the six fields in the first example. Each step has `op` and an `args`
array. Use one numeral for `const` (only 0 or 1 in B), one variable index
below n for `var` or B-only `axiom_idemp` (the reduction of a squared
variable to itself), or two strictly earlier step indices for `add`, `mul`
or `assert_eq`. Every assertion must hold. The last step is the root.
Goal `value` accepts any root, `equal` requires a final assertion,
and B goals `tautology` and `unsat` require one and zero respectively.

`normalize` forbids `poly` and `pairs` and emits a trace with mode `verify`.
In that mode every step must declare `poly`. An assertion uses its first
reference number as an alias. Other steps use a list with strict descending
keys. Zero is always `[]`.

- N terms are `[[e0,...],c]` with exactly n exponents in lexicographic
  order across terms and positive coefficient c. For n=0 one is `[[[],1]]`.
- B terms are integer masks below 2^n in numeric order. Bit i denotes
  variable i. One is `[0]`. Addition toggles membership and multiplication
  toggles each pair's bitwise union.

Only verify-mode multiplication may include `pairs`. Supply every left/right
term index pair `[i,j]` exactly once in nonincreasing product-key order.
Otherwise the checker heap-merges product rows, radix sorting each B row first.
`verify` checks every declaration and returns only the expanded root in
`{"poly":...}`. Verification certifies the submitted circuit. To bind a
separate source claim, compare the circuit and goal with that source.

## Expressions and formulas

`equiv` takes version 1, domain, n, left and right as shown above.
Expressions are `{"op":"const","value":0}`, `{"op":"var","index":0}`
or binary `add` and `mul` with two expressions in `args`. Both sides share
one budget. Inequality is a successful result with `equivalent:false`.

`anf` takes version 1, n and exactly one of `formula` or `cnf`. Formulas
use the same leaves, unary `not` and binary `and`, `or`, `xor`, `imp`, `iff`
with child arrays in `args`. CNF is an array of clauses such as
`[[{"index":0,"positive":false}]]`. Empty clauses are false and empty
CNF is true. The result contains `anf`, `tautology`, `unsat`, `satisfiable`
and a replayable B `trace` with goal `value`.

## Admission limits

Input and output each fit in 2 MiB. JSON depth is at most 12 containers
including the root. Allow 0–12 variables, 1–65,536 steps, 4,096 terms per
form, N total degree 256 and N coefficients of at most 1,234 decimal digits
and 4,096 bits. Limits apply throughout computation.

At most 1,000,000 term products and 20,000,000 work units are allowed.
For input lengths r,s let p = rs, h = min(r,s). Charge one per step plus
twice its output length (including aliases), then add the following.

| Operation | Additional units |
| --- | --- |
| Leaf or assertion | 1 |
| Addition | r + s |
| Heap product | 7p ceil(log2(h+1)), plus 2np in B |
| Witness product | 5p |

Cancellation never refunds products. Budget exhaustion leaves the claim unresolved.
