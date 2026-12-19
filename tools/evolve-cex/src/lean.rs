//! Standalone bare `Init` Lean 4.36.0 `decide +kernel` witness emitter and static linter.
//!
//! All emitted proofs are:
//! - Pure ASCII, bare `Init`-only (zero `import` statements).
//! - Zero `native_decide`, zero `#eval`, zero `sorry`, zero `partial def`, zero `WellFounded.fix`.
//! - Strictly structural recursion on a single `Nat` or `List` argument.
//! - Chunked lists (`<= 16` elements per chunk).
//! - Isolated inside `namespace EvolveCex` -> `namespace Internal` ... `end Internal`.

use std::collections::BTreeSet;

use crate::witness::{CapSetWitness, RamseyWitness, SidonWitness, Witness};

pub const LEAN_CHUNK_SIZE: usize = 16;
const MAX_LEAN_IDENT_LEN: usize = 128;

const LEAN_RESERVED_NAMES: &[&str] = &[
    "_",
    "abbrev",
    "admit",
    "at",
    "attribute",
    "axiom",
    "binder_predicate",
    "builtin_initialize",
    "by",
    "calc",
    "catch",
    "class",
    "coinductive",
    "decreasing_by",
    "declare_syntax_cat",
    "def",
    "deriving",
    "do",
    "elab",
    "elab_rules",
    "else",
    "end",
    "example",
    "exists",
    "export",
    "extends",
    "finally",
    "for",
    "forall",
    "from",
    "fun",
    "have",
    "hiding",
    "if",
    "import",
    "in",
    "include",
    "inductive",
    "infix",
    "infixl",
    "infixr",
    "initialize",
    "instance",
    "lemma",
    "let",
    "local",
    "macro",
    "macro_rules",
    "match",
    "meta",
    "mut",
    "mutual",
    "namespace",
    "native_decide",
    "nofun",
    "nomatch",
    "noncomputable",
    "nonrec",
    "notation",
    "omit",
    "opaque",
    "open",
    "partial",
    "postfix",
    "prefix",
    "private",
    "protected",
    "public",
    "rec",
    "renaming",
    "return",
    "scoped",
    "section",
    "set_option",
    "show",
    "sorry",
    "structure",
    "suffices",
    "syntax",
    "termination_by",
    "then",
    "theorem",
    "this",
    "try",
    "universe",
    "unless",
    "unsafe",
    "variable",
    "where",
    "with",
    // Common Init.Prelude names
    "Add",
    "And",
    "Array",
    "BEq",
    "BitVec",
    "Bool",
    "ByteArray",
    "Char",
    "Classical",
    "Coe",
    "Decidable",
    "DecidableEq",
    "Div",
    "Empty",
    "Eq",
    "Exists",
    "False",
    "Fin",
    "Float",
    "Function",
    "HEq",
    "IO",
    "Iff",
    "Inhabited",
    "Init",
    "Int",
    "LE",
    "LT",
    "Lean",
    "List",
    "Mod",
    "Mul",
    "Nat",
    "Neg",
    "Nonempty",
    "Not",
    "OfNat",
    "Option",
    "Or",
    "Ord",
    "PEmpty",
    "PSigma",
    "PUnit",
    "Pow",
    "Prod",
    "Prop",
    "Quot",
    "Quotient",
    "Rat",
    "Sigma",
    "Sort",
    "Std",
    "String",
    "Sub",
    "Subtype",
    "Sum",
    "True",
    "Type",
    "UInt16",
    "UInt32",
    "UInt64",
    "UInt8",
    "USize",
    "Unit",
    "false",
    "id",
    "rfl",
    "true",
    // Generated namespace/helper names
    "EvolveCex",
    "Internal",
    "checkAll",
];

const FORBIDDEN_LEAN_TOKENS: &[&str] = &[
    "native_decide",
    "native",
    "sorry",
    "admit",
    "axiom",
    "unsafe",
    "partial",
    "opaque",
    "implemented_by",
    "extern",
    "attribute",
    "set_option",
    "skipKernelTC",
    "sorryAx",
    "ofReduceBool",
    "ofReduceNat",
    "trustCompiler",
    "run_cmd",
    "run_tac",
    "run_elab",
    "run_meta",
    "elab",
    "elab_rules",
    "macro",
    "macro_rules",
    "syntax",
    "declare_syntax_cat",
    "notation",
    "prefix",
    "infix",
    "infixl",
    "infixr",
    "postfix",
    "dbg_trace",
    "include_str",
    "initialize",
    "builtin_initialize",
    "import",
    "WellFounded",
    "termination_by",
    "decreasing_by",
];

const GENERATED_PREFIXES: &[&str] = &["pointsChunk", "masksChunk"];

/// Validates a caller-supplied Lean theorem identifier.
pub fn validate_theorem_name(name: &str) -> Result<(), String> {
    if name.is_empty() {
        return Err("theorem name must not be empty".to_string());
    }
    if name.len() > MAX_LEAN_IDENT_LEN {
        return Err(format!(
            "theorem name length {} exceeds limit {MAX_LEAN_IDENT_LEN}",
            name.len()
        ));
    }
    let bytes = name.as_bytes();
    for (idx, &b) in bytes.iter().enumerate() {
        let is_alpha = b.is_ascii_alphabetic() || b == b'_';
        let is_digit = b.is_ascii_digit();
        if idx == 0 && !is_alpha {
            return Err(format!(
                "theorem name {name:?} must start with ASCII letter or '_'"
            ));
        }
        if !is_alpha && !is_digit {
            return Err(format!(
                "theorem name {name:?} contains invalid byte {:?}",
                b as char
            ));
        }
    }
    if LEAN_RESERVED_NAMES.contains(&name) {
        return Err(format!(
            "theorem name {name:?} is a reserved Lean keyword or generated identifier"
        ));
    }
    if FORBIDDEN_LEAN_TOKENS.contains(&name) {
        return Err(format!(
            "theorem name {name:?} is a forbidden Lean trust-boundary token"
        ));
    }
    for prefix in GENERATED_PREFIXES {
        if name.starts_with(prefix) {
            return Err(format!(
                "theorem name {name:?} collides with generated prefix {prefix:?}"
            ));
        }
    }
    Ok(())
}

/// Emits a standalone bare `Init` Lean 4.36.0 `decide +kernel` witness proof.
///
/// Fail-closed: independently verifies the witness first and statically lints
/// the emitted Lean source before returning.
pub fn emit_lean(witness: &Witness, theorem_name: Option<&str>) -> Result<String, String> {
    witness.verify()?;
    let thm = theorem_name.unwrap_or_else(|| witness.default_theorem_name());
    validate_theorem_name(thm)?;

    let src = match witness {
        Witness::CapSet(w) => emit_cap_set_lean(w, thm),
        Witness::Ramsey(w) => emit_ramsey_lean(w, thm),
        Witness::Sidon(w) => emit_sidon_lean(w, thm),
    };

    lint_lean_source(&src)?;
    Ok(src)
}

fn emit_chunked_nat_list(out: &mut String, base_name: &str, chunk_prefix: &str, vals: &[u64]) {
    if vals.len() <= LEAN_CHUNK_SIZE {
        out.push_str(&format!("def {base_name} : List Nat :=\n  ["));
        for (i, v) in vals.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            out.push_str(&v.to_string());
        }
        out.push_str("]\n\n");
        return;
    }

    let mut chunk_names = Vec::new();
    for (ci, chunk) in vals.chunks(LEAN_CHUNK_SIZE).enumerate() {
        let cname = format!("{chunk_prefix}{ci}");
        out.push_str(&format!("def {cname} : List Nat :=\n  ["));
        for (i, v) in chunk.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            out.push_str(&v.to_string());
        }
        out.push_str("]\n\n");
        chunk_names.push(cname);
    }

    out.push_str(&format!("def {base_name} : List Nat :=\n  "));
    out.push_str(&chunk_names.join(" ++ "));
    out.push_str("\n\n");
}

fn emit_cap_set_lean(w: &CapSetWitness, thm: &str) -> String {
    let mut out = String::new();
    out.push_str("-- Auto-generated by tools/evolve-cex (cap-set witness).\n");
    out.push_str("-- Standalone bare Init Lean 4.36.0 decide +kernel proof.\n");
    out.push_str("-- Trust boundary: Internal.checkAll = true verifies the exact finite\n");
    out.push_str(
        "-- F_3^d cap-set witness (strictly sorted, in range, zero collinear triples).\n\n",
    );
    out.push_str("namespace EvolveCex\n\n");
    out.push_str("namespace Internal\n\n");
    out.push_str(&format!("def capDim : Nat := {}\n", w.dim));
    out.push_str(&format!("def capTarget : Nat := {}\n\n", w.target));

    let pts_u64: Vec<u64> = w.points.iter().map(|&p| p as u64).collect();
    emit_chunked_nat_list(&mut out, "capPoints", "pointsChunk", &pts_u64);

    out.push_str(
        r#"def pow3 : Nat -> Nat
  | 0 => 1
  | k + 1 => 3 * pow3 k

def thirdPt : Nat -> Nat -> Nat -> Nat
  | 0, _, _ => 0
  | d + 1, x, y =>
    let cx := x % 3
    let cy := y % 3
    let cz := (6 - cx - cy) % 3
    cz + 3 * thirdPt d (x / 3) (y / 3)

def natMem (target : Nat) : List Nat -> Bool
  | [] => false
  | x :: xs => if x == target then true else natMem target xs

def checkStrictAfter (prev bound : Nat) : List Nat -> Bool
  | [] => true
  | x :: xs => prev < x && x < bound && checkStrictAfter x bound xs

def isStrictSortedLt (bound : Nat) : List Nat -> Bool
  | [] => true
  | x :: xs => x < bound && checkStrictAfter x bound xs

def noCollinearWith (d x : Nat) : List Nat -> Bool
  | [] => true
  | y :: rest =>
    !(natMem (thirdPt d x y) rest) && noCollinearWith d x rest

def noCollinearAll (d : Nat) : List Nat -> Bool
  | [] => true
  | x :: xs => noCollinearWith d x xs && noCollinearAll d xs
"#,
    );

    if w.maximal == Some(true) {
        out.push_str(
            r#"
def isBlockedByPair (d u x : Nat) : List Nat -> Bool
  | [] => false
  | y :: ys => thirdPt d x y == u || isBlockedByPair d u x ys

def isBlockedBySet (d u : Nat) : List Nat -> Bool
  | [] => false
  | x :: xs => isBlockedByPair d u x xs || isBlockedBySet d u xs

def allNatAux (f : Nat -> Bool) : Nat -> Nat -> Bool
  | 0, _ => true
  | k + 1, i => f i && allNatAux f k (i + 1)

def checkMaximal : Bool :=
  allNatAux (fun u => natMem u capPoints || isBlockedBySet capDim u capPoints) (pow3 capDim) 0

def checkAll : Bool :=
  capPoints.length == capTarget &&
  isStrictSortedLt (pow3 capDim) capPoints &&
  noCollinearAll capDim capPoints &&
  checkMaximal
"#,
        );
    } else {
        out.push_str(
            r#"
def checkAll : Bool :=
  capPoints.length == capTarget &&
  isStrictSortedLt (pow3 capDim) capPoints &&
  noCollinearAll capDim capPoints
"#,
        );
    }

    out.push_str("\nend Internal\n\n");
    out.push_str(&format!(
        "theorem {thm} : Internal.checkAll = true := by\n  decide +kernel\n\n"
    ));
    out.push_str("end EvolveCex\n");
    out
}

fn emit_ramsey_lean(w: &RamseyWitness, thm: &str) -> String {
    let mut out = String::new();
    out.push_str("-- Auto-generated by tools/evolve-cex (ramsey witness).\n");
    out.push_str("-- Standalone bare Init Lean 4.36.0 decide +kernel proof.\n");
    out.push_str("-- Trust boundary: Internal.checkAll = true verifies the exact finite\n");
    out.push_str("-- n-vertex symmetric 2-coloring has no red K_s and no blue K_t.\n\n");
    out.push_str("namespace EvolveCex\n\n");
    out.push_str("namespace Internal\n\n");
    out.push_str(&format!("def numVertices : Nat := {}\n", w.n));
    out.push_str(&format!("def redClique : Nat := {}\n", w.s));
    out.push_str(&format!("def blueClique : Nat := {}\n\n", w.t));

    emit_chunked_nat_list(&mut out, "redMasks", "masksChunk", &w.red_masks);

    out.push_str(
        r#"def listGetNatD : List Nat -> Nat -> Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => listGetNatD xs i

def rangeAux : Nat -> Nat -> List Nat
  | 0, _ => []
  | k + 1, start => start :: rangeAux k (start + 1)

def natRange (n : Nat) : List Nat :=
  rangeAux n 0

def allNatAux (f : Nat -> Bool) : Nat -> Nat -> Bool
  | 0, _ => true
  | k + 1, i => f i && allNatAux f k (i + 1)

def allNat (n : Nat) (f : Nat -> Bool) : Bool :=
  allNatAux f n 0

def hasBit (mask v : Nat) : Bool :=
  (mask / Nat.pow 2 v) % 2 == 1

def hasEdge (isRed : Bool) (uRow v : Nat) : Bool :=
  let bit := hasBit uRow v
  if isRed then bit else !bit

def checkRows : Bool :=
  redMasks.length == numVertices &&
  allNat numVertices (fun u =>
    let row := listGetNatD redMasks u
    row < Nat.pow 2 numVertices &&
    !(hasBit row u) &&
    allNat numVertices (fun v =>
      hasBit row v == hasBit (listGetNatD redMasks v) u))

def filterNbrs (isRed : Bool) (uRow : Nat) : List Nat -> List Nat
  | [] => []
  | v :: vs =>
    if hasEdge isRed uRow v then v :: filterNbrs isRed uRow vs
    else filterNbrs isRed uRow vs

def noCliqueAux (isRed : Bool) (subCheck : List Nat -> Bool) : List Nat -> Bool
  | [] => true
  | u :: us =>
    subCheck (filterNbrs isRed (listGetNatD redMasks u) us) &&
    noCliqueAux isRed subCheck us

def noClique (isRed : Bool) : Nat -> List Nat -> Bool
  | 0, _ => false
  | 1, cands => cands.isEmpty
  | k + 1, cands => noCliqueAux isRed (noClique isRed k) cands
"#,
    );

    if w.red_edge_minimal == Some(true) {
        out.push_str(
            r#"
def filterBlueCommon (u v uRow vRow : Nat) : List Nat -> List Nat
  | [] => []
  | w :: ws =>
    if w != u && w != v && hasEdge false uRow w && hasEdge false vRow w then
      w :: filterBlueCommon u v uRow vRow ws
    else
      filterBlueCommon u v uRow vRow ws

def checkRedEdgeMinimal : Bool :=
  let verts := natRange numVertices
  allNat numVertices (fun u =>
    let uRow := listGetNatD redMasks u
    allNat numVertices (fun v =>
      if u < v && hasBit uRow v then
        let vRow := listGetNatD redMasks v
        !(noClique false (blueClique - 2) (filterBlueCommon u v uRow vRow verts))
      else
        true))

def checkAll : Bool :=
  checkRows &&
  noClique true redClique (natRange numVertices) &&
  noClique false blueClique (natRange numVertices) &&
  checkRedEdgeMinimal
"#,
        );
    } else {
        out.push_str(
            r#"
def checkAll : Bool :=
  checkRows &&
  noClique true redClique (natRange numVertices) &&
  noClique false blueClique (natRange numVertices)
"#,
        );
    }

    out.push_str("\nend Internal\n\n");
    out.push_str(&format!(
        "theorem {thm} : Internal.checkAll = true := by\n  decide +kernel\n\n"
    ));
    out.push_str("end EvolveCex\n");
    out
}

fn emit_sidon_lean(w: &SidonWitness, thm: &str) -> String {
    let mut out = String::new();
    out.push_str("-- Auto-generated by tools/evolve-cex (sidon witness).\n");
    out.push_str("-- Standalone bare Init Lean 4.36.0 decide +kernel proof.\n");
    out.push_str("-- Trust boundary: Internal.checkAll = true verifies the exact finite\n");
    out.push_str("-- Sidon (B_2) set in {0, ..., N-1} has all pairwise sums distinct.\n\n");
    out.push_str("namespace EvolveCex\n\n");
    out.push_str("namespace Internal\n\n");
    out.push_str(&format!("def sidonUniverse : Nat := {}\n", w.universe));
    out.push_str(&format!("def sidonTarget : Nat := {}\n\n", w.target));

    let pts_u64: Vec<u64> = w.points.iter().map(|&p| p as u64).collect();
    emit_chunked_nat_list(&mut out, "sidonPoints", "pointsChunk", &pts_u64);

    out.push_str(
        r#"def checkStrictAfterBound (prev bound : Nat) : List Nat -> Bool
  | [] => true
  | x :: xs => prev < x && x < bound && checkStrictAfterBound x bound xs

def isStrictSortedLt (bound : Nat) : List Nat -> Bool
  | [] => true
  | x :: xs => x < bound && checkStrictAfterBound x bound xs

def checkStrictAfter (prev : Nat) : List Nat -> Bool
  | [] => true
  | x :: xs => prev < x && checkStrictAfter x xs

def isStrictSorted : List Nat -> Bool
  | [] => true
  | x :: xs => checkStrictAfter x xs

def insertNat (x : Nat) : List Nat -> List Nat
  | [] => [x]
  | y :: ys => if x <= y then x :: y :: ys else y :: insertNat x ys

def sortNat : List Nat -> List Nat
  | [] => []
  | x :: xs => insertNat x (sortNat xs)

def pairSumsWith (a : Nat) : List Nat -> List Nat
  | [] => []
  | b :: bs => (a + b) :: pairSumsWith a bs

def allPairSums : List Nat -> List Nat
  | [] => []
  | a :: rest => (a + a) :: (pairSumsWith a rest ++ allPairSums rest)
"#,
    );

    if w.maximal == Some(true) {
        out.push_str(
            r#"
def natMem (target : Nat) : List Nat -> Bool
  | [] => false
  | x :: xs => if x == target then true else natMem target xs

def anySumIn (u : Nat) (sums : List Nat) : List Nat -> Bool
  | [] => false
  | x :: xs => natMem (u + x) sums || anySumIn u sums xs

def allNatAux (f : Nat -> Bool) : Nat -> Nat -> Bool
  | 0, _ => true
  | k + 1, i => f i && allNatAux f k (i + 1)

def checkMaximal : Bool :=
  let sums := allPairSums sidonPoints
  allNatAux (fun u => natMem u sidonPoints || natMem (u + u) sums || anySumIn u sums sidonPoints) sidonUniverse 0

def checkAll : Bool :=
  sidonPoints.length == sidonTarget &&
  isStrictSortedLt sidonUniverse sidonPoints &&
  isStrictSorted (sortNat (allPairSums sidonPoints)) &&
  checkMaximal
"#,
        );
    } else {
        out.push_str(
            r#"
def checkAll : Bool :=
  sidonPoints.length == sidonTarget &&
  isStrictSortedLt sidonUniverse sidonPoints &&
  isStrictSorted (sortNat (allPairSums sidonPoints))
"#,
        );
    }

    out.push_str("\nend Internal\n\n");
    out.push_str(&format!(
        "theorem {thm} : Internal.checkAll = true := by\n  decide +kernel\n\n"
    ));
    out.push_str("end EvolveCex\n");
    out
}

/// Static lexical linter for emitted bare `Init` Lean 4.36.0 sources.
///
/// Checks:
/// 1. Pure ASCII only (no non-ASCII bytes).
/// 2. No `#` commands (e.g. `#eval`, `#check`, `#print`).
/// 3. Balanced `()`, `[]`, `{}` delimiters outside comments and strings.
/// 4. No forbidden trust-boundary tokens (`native_decide`, `sorry`, `partial`, `import`, `WellFounded`, etc.).
/// 5. Unique top-level `def` and `theorem` declaration names.
/// 6. Presence of `decide +kernel`.
pub fn lint_lean_source(src: &str) -> Result<(), String> {
    if !src.is_ascii() {
        return Err("emitted Lean source contains non-ASCII characters".to_string());
    }

    let mut paren_depth: i32 = 0;
    let mut bracket_depth: i32 = 0;
    let mut brace_depth: i32 = 0;
    let mut decl_names: BTreeSet<String> = BTreeSet::new();
    let mut saw_decide_kernel = false;

    for (line_idx, raw_line) in src.lines().enumerate() {
        let line_no = line_idx + 1;
        // Strip `--` line comments.
        let code = match raw_line.find("--") {
            Some(pos) => &raw_line[..pos],
            None => raw_line,
        };
        let trimmed = code.trim();
        if trimmed.is_empty() {
            continue;
        }
        if trimmed.starts_with('#') || code.contains("#eval") {
            return Err(format!(
                "Lean lint error on line {line_no}: '#' command / #eval is forbidden"
            ));
        }
        if trimmed.contains("decide +kernel") {
            saw_decide_kernel = true;
        }

        // Check balanced delimiters.
        for ch in code.chars() {
            match ch {
                '(' => paren_depth += 1,
                ')' => {
                    paren_depth -= 1;
                    if paren_depth < 0 {
                        return Err(format!("unbalanced ')' on line {line_no}"));
                    }
                }
                '[' => bracket_depth += 1,
                ']' => {
                    bracket_depth -= 1;
                    if bracket_depth < 0 {
                        return Err(format!("unbalanced ']' on line {line_no}"));
                    }
                }
                '{' => brace_depth += 1,
                '}' => {
                    brace_depth -= 1;
                    if brace_depth < 0 {
                        return Err(format!("unbalanced '}}' on line {line_no}"));
                    }
                }
                _ => {}
            }
        }

        // Tokenize identifier runs and reject forbidden tokens.
        let mut tok = String::new();
        let mut tokens: Vec<String> = Vec::new();
        for ch in code.chars() {
            if ch.is_ascii_alphanumeric() || ch == '_' {
                tok.push(ch);
            } else if !tok.is_empty() {
                tokens.push(std::mem::take(&mut tok));
            }
        }
        if !tok.is_empty() {
            tokens.push(tok);
        }

        for t in &tokens {
            if FORBIDDEN_LEAN_TOKENS.contains(&t.as_str()) {
                return Err(format!(
                    "Lean lint error on line {line_no}: forbidden token {t:?}"
                ));
            }
        }

        // Track unique `def` / `theorem` names.
        if let Some(first) = tokens.first() {
            if first == "def" || first == "theorem" {
                if let Some(name) = tokens.get(1) {
                    if !decl_names.insert(name.clone()) {
                        return Err(format!(
                            "Lean lint error on line {line_no}: duplicate declaration name {name:?}"
                        ));
                    }
                }
            }
        }
    }

    if paren_depth != 0 || bracket_depth != 0 || brace_depth != 0 {
        return Err(format!(
            "unbalanced delimiters at EOF (paren={paren_depth}, bracket={bracket_depth}, brace={brace_depth})"
        ));
    }
    if !saw_decide_kernel {
        return Err("emitted Lean source missing 'decide +kernel'".to_string());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_reserved_and_invalid_theorem_names() {
        assert!(validate_theorem_name("").is_err());
        assert!(validate_theorem_name("123bad").is_err());
        assert!(validate_theorem_name("bad-name").is_err());
        assert!(validate_theorem_name("theorem").is_err());
        assert!(validate_theorem_name("native_decide").is_err());
        assert!(validate_theorem_name("checkAll").is_err());
        assert!(validate_theorem_name("pointsChunk0").is_err());
        assert!(validate_theorem_name("valid_witness_1").is_ok());
    }

    #[test]
    fn lint_catches_forbidden_and_unbalanced() {
        assert!(lint_lean_source("theorem t : True := by sorry\n").is_err());
        assert!(lint_lean_source("theorem t : True := by native_decide\n").is_err());
        assert!(lint_lean_source("#eval 1 + 1\ntheorem t : True := by decide +kernel\n").is_err());
        assert!(lint_lean_source("def a := (1\ntheorem t : True := by decide +kernel\n").is_err());
        assert!(lint_lean_source(
            "def a := 1\ndef a := 2\ntheorem t : True := by decide +kernel\n"
        )
        .is_err());
    }
}
