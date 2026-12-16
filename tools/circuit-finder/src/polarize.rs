//! Recover ordinary AND/OR/NOT circuit witnesses from signed binary DAGs
//! by selecting wire polarities and sharing materialized NOT gates.

use std::error::Error;
use std::ffi::OsString;
use std::fs::{self, OpenOptions};
use std::io::{self, Read, Write};
use std::path::Path;

pub const INPUTS: usize = 6;
pub const DEFAULT_EXHAUSTIVE_LIMIT: usize = 20;
pub const MAX_SIGNED_GATES: usize = 64;
const MAX_DAG_FILE_BYTES: u64 = 1024 * 1024;

// Column i is 1 precisely on input rows where x[i] is 1 (matching orbit.rs and PEqualNP).
pub const INPUT_COLUMNS: [u64; INPUTS] = [
    0xaaaa_aaaa_aaaa_aaaa,
    0xcccc_cccc_cccc_cccc,
    0xf0f0_f0f0_f0f0_f0f0,
    0xff00_ff00_ff00_ff00,
    0xffff_0000_ffff_0000,
    0xffff_ffff_0000_0000,
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SignedWire {
    pub wire: usize,
    pub neg: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SignedOp {
    And,
    Or,
}

impl SignedOp {
    pub const fn flip(self) -> Self {
        match self {
            Self::And => Self::Or,
            Self::Or => Self::And,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            Self::And => "and",
            Self::Or => "or",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SignedGate {
    pub op: SignedOp,
    pub lhs: SignedWire,
    pub rhs: SignedWire,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedDag {
    pub inputs: usize,
    pub gates: Vec<SignedGate>,
    pub output: SignedWire,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OrdinaryGate {
    And(usize, usize),
    Or(usize, usize),
    Not(usize),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OrdinaryTape {
    pub inputs: usize,
    pub gates: Vec<OrdinaryGate>,
    pub output: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SearchMode {
    Exhaustive,
    Local,
}

impl SearchMode {
    pub const fn name(self) -> &'static str {
        match self {
            Self::Exhaustive => "exhaustive",
            Self::Local => "local",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PolarizeResult {
    pub truth_table: u64,
    pub signed_binary_gates: usize,
    pub paid_aon_gates: usize,
    pub materialized_nots: usize,
    pub polarity_mask: u64,
    pub search_mode: SearchMode,
    pub ordinary: OrdinaryTape,
}

impl SignedWire {
    pub fn format(self) -> String {
        if self.neg {
            format!("~{}", self.wire)
        } else {
            format!("{}", self.wire)
        }
    }
}

impl SignedDag {
    pub fn validate(&self) -> Result<(), String> {
        if self.inputs != INPUTS {
            return Err(format!(
                "unsupported input count {} (expected {INPUTS})",
                self.inputs
            ));
        }
        if self.gates.len() > MAX_SIGNED_GATES {
            return Err(format!(
                "signed DAG has {} gates, exceeding maximum {MAX_SIGNED_GATES}",
                self.gates.len()
            ));
        }
        for (idx, g) in self.gates.iter().enumerate() {
            let limit = self.inputs + idx;
            if g.lhs.wire >= limit {
                return Err(format!(
                    "gate {idx} lhs wire {} does not read back (< {limit})",
                    g.lhs.wire
                ));
            }
            if g.rhs.wire >= limit {
                return Err(format!(
                    "gate {idx} rhs wire {} does not read back (< {limit})",
                    g.rhs.wire
                ));
            }
        }
        let total = self.inputs + self.gates.len();
        if self.output.wire >= total {
            return Err(format!(
                "output wire {} out of range (< {total})",
                self.output.wire
            ));
        }
        Ok(())
    }

    /// Independently replay all 64 input rows of the signed binary DAG.
    pub fn eval(&self) -> Result<u64, String> {
        self.validate()?;
        let mut vals = Vec::with_capacity(self.inputs + self.gates.len());
        vals.extend_from_slice(&INPUT_COLUMNS);
        for g in &self.gates {
            let a = apply_neg(vals[g.lhs.wire], g.lhs.neg);
            let b = apply_neg(vals[g.rhs.wire], g.rhs.neg);
            let v = match g.op {
                SignedOp::And => a & b,
                SignedOp::Or => a | b,
            };
            vals.push(v);
        }
        Ok(apply_neg(vals[self.output.wire], self.output.neg))
    }

    pub fn format_compact(&self) -> String {
        let mut parts = Vec::with_capacity(self.gates.len() + 1);
        for g in &self.gates {
            parts.push(format!(
                "{} {} {}",
                g.op.name(),
                g.lhs.format(),
                g.rhs.format()
            ));
        }
        parts.push(format!("out {}", self.output.format()));
        parts.join("; ")
    }
}

impl OrdinaryTape {
    pub fn validate(&self) -> Result<(), String> {
        if self.inputs != INPUTS {
            return Err(format!(
                "unsupported input count {} (expected {INPUTS})",
                self.inputs
            ));
        }
        for (idx, g) in self.gates.iter().enumerate() {
            let limit = self.inputs + idx;
            match *g {
                OrdinaryGate::And(a, b) | OrdinaryGate::Or(a, b) => {
                    if a >= limit || b >= limit {
                        return Err(format!(
                            "ordinary gate {idx} inputs ({a}, {b}) do not read back (< {limit})"
                        ));
                    }
                }
                OrdinaryGate::Not(a) => {
                    if a >= limit {
                        return Err(format!(
                            "ordinary gate {idx} input {a} does not read back (< {limit})"
                        ));
                    }
                }
            }
        }
        let total = self.inputs + self.gates.len();
        if self.output >= total {
            return Err(format!(
                "ordinary output wire {} out of range (< {total})",
                self.output
            ));
        }
        Ok(())
    }

    /// Independently replay all 64 input rows of the ordinary AON gate tape.
    pub fn eval(&self) -> Result<u64, String> {
        self.validate()?;
        let mut vals = Vec::with_capacity(self.inputs + self.gates.len());
        vals.extend_from_slice(&INPUT_COLUMNS);
        for g in &self.gates {
            let v = match *g {
                OrdinaryGate::And(a, b) => vals[a] & vals[b],
                OrdinaryGate::Or(a, b) => vals[a] | vals[b],
                OrdinaryGate::Not(a) => !vals[a],
            };
            vals.push(v);
        }
        Ok(vals[self.output])
    }

    /// Format as a Lean `PEqualNP.CircuitLowerBounds.Circuit` literal.
    pub fn format_lean(&self) -> String {
        let mut items = Vec::with_capacity(self.gates.len());
        for g in &self.gates {
            match *g {
                OrdinaryGate::And(a, b) => items.push(format!("⟨.and, [{a}, {b}]⟩")),
                OrdinaryGate::Or(a, b) => items.push(format!("⟨.or, [{a}, {b}]⟩")),
                OrdinaryGate::Not(a) => items.push(format!("⟨.not, [{a}]⟩")),
            }
        }
        format!("⟨[{}], {}⟩", items.join(", "), self.output)
    }
}

#[inline]
const fn apply_neg(word: u64, neg: bool) -> u64 {
    if neg {
        !word
    } else {
        word
    }
}

/// Count how many distinct wires need their opposite polarity materialized as a shared NOT
/// under internal-gate polarity assignment `pol_mask` (bit `g` = 1 means gate `g` computes
/// the inverted polarity via De Morgan's law).
fn count_materialized_nots(dag: &SignedDag, pol_mask: u64) -> usize {
    let mut need_opposite: u128 = 0;
    let base_pol = |wire: usize| -> bool {
        if wire < dag.inputs {
            false
        } else {
            ((pol_mask >> (wire - dag.inputs)) & 1) != 0
        }
    };
    for (g_idx, g) in dag.gates.iter().enumerate() {
        let inv = ((pol_mask >> g_idx) & 1) != 0;
        let req_lhs = g.lhs.neg ^ inv;
        let req_rhs = g.rhs.neg ^ inv;
        if req_lhs != base_pol(g.lhs.wire) {
            need_opposite |= 1u128 << g.lhs.wire;
        }
        if req_rhs != base_pol(g.rhs.wire) {
            need_opposite |= 1u128 << g.rhs.wire;
        }
    }
    if dag.output.neg != base_pol(dag.output.wire) {
        need_opposite |= 1u128 << dag.output.wire;
    }
    need_opposite.count_ones() as usize
}

/// Materialize an ordinary AON gate tape for `dag` under `pol_mask`, sharing a single
/// materialized NOT gate per wire whose opposite polarity is requested by one or more consumers.
pub fn materialize_ordinary(dag: &SignedDag, pol_mask: u64) -> Result<OrdinaryTape, String> {
    dag.validate()?;
    let total_signed = dag.inputs + dag.gates.len();
    let mut pos_wire: Vec<Option<usize>> = vec![None; total_signed];
    let mut neg_wire: Vec<Option<usize>> = vec![None; total_signed];
    for (i, slot) in pos_wire.iter_mut().enumerate().take(dag.inputs) {
        *slot = Some(i);
    }

    let mut gates: Vec<OrdinaryGate> = Vec::with_capacity(dag.gates.len() + 8);
    let resolve = |w: usize,
                   want_neg: bool,
                   gates: &mut Vec<OrdinaryGate>,
                   pos_wire: &mut [Option<usize>],
                   neg_wire: &mut [Option<usize>]|
     -> Result<usize, String> {
        if want_neg {
            if let Some(idx) = neg_wire[w] {
                return Ok(idx);
            }
            let src = pos_wire[w]
                .ok_or_else(|| format!("wire {w} has no materialized positive polarity"))?;
            let idx = dag.inputs + gates.len();
            gates.push(OrdinaryGate::Not(src));
            neg_wire[w] = Some(idx);
            Ok(idx)
        } else {
            if let Some(idx) = pos_wire[w] {
                return Ok(idx);
            }
            let src = neg_wire[w]
                .ok_or_else(|| format!("wire {w} has no materialized negative polarity"))?;
            let idx = dag.inputs + gates.len();
            gates.push(OrdinaryGate::Not(src));
            pos_wire[w] = Some(idx);
            Ok(idx)
        }
    };

    for (g_idx, g) in dag.gates.iter().enumerate() {
        let inv = ((pol_mask >> g_idx) & 1) != 0;
        let a = resolve(
            g.lhs.wire,
            g.lhs.neg ^ inv,
            &mut gates,
            &mut pos_wire,
            &mut neg_wire,
        )?;
        let b = resolve(
            g.rhs.wire,
            g.rhs.neg ^ inv,
            &mut gates,
            &mut pos_wire,
            &mut neg_wire,
        )?;
        let emit_op = if inv { g.op.flip() } else { g.op };
        let new_idx = dag.inputs + gates.len();
        match emit_op {
            SignedOp::And => gates.push(OrdinaryGate::And(a, b)),
            SignedOp::Or => gates.push(OrdinaryGate::Or(a, b)),
        }
        let signed_w = dag.inputs + g_idx;
        if inv {
            neg_wire[signed_w] = Some(new_idx);
        } else {
            pos_wire[signed_w] = Some(new_idx);
        }
    }

    let out_idx = resolve(
        dag.output.wire,
        dag.output.neg,
        &mut gates,
        &mut pos_wire,
        &mut neg_wire,
    )?;

    Ok(OrdinaryTape {
        inputs: dag.inputs,
        gates,
        output: out_idx,
    })
}

/// Select the best wire-polarity assignment (exhaustively when `gates.len() <= exhaustive_limit`,
/// otherwise via deterministic coordinate-descent local search) and independently replay both
/// the signed DAG and the resulting ordinary AON tape across all 64 inputs.
pub fn polarize(dag: &SignedDag, exhaustive_limit: usize) -> Result<PolarizeResult, String> {
    let signed_word = dag.eval()?;
    let g_count = dag.gates.len();
    let limit = exhaustive_limit.min(DEFAULT_EXHAUSTIVE_LIMIT);

    let (best_mask, best_nots, mode) = if g_count <= limit {
        let total_masks = 1u64 << g_count;
        let mut best_mask = 0u64;
        let mut best_nots = count_materialized_nots(dag, 0);
        for mask in 1..total_masks {
            let nots = count_materialized_nots(dag, mask);
            if nots < best_nots {
                best_nots = nots;
                best_mask = mask;
            }
        }
        (best_mask, best_nots, SearchMode::Exhaustive)
    } else {
        // Deterministic multi-start coordinate descent for large DAGs (> exhaustive_limit).
        let all_ones = if g_count == 64 {
            u64::MAX
        } else {
            (1u64 << g_count) - 1
        };
        let seeds = [0u64, all_ones];
        let mut global_best_mask = 0u64;
        let mut global_best_nots = usize::MAX;
        for &seed in &seeds {
            let mut cur_mask = seed;
            let mut cur_nots = count_materialized_nots(dag, cur_mask);
            loop {
                let mut improved = false;
                for bit in 0..g_count {
                    let cand_mask = cur_mask ^ (1u64 << bit);
                    let cand_nots = count_materialized_nots(dag, cand_mask);
                    if cand_nots < cur_nots {
                        cur_mask = cand_mask;
                        cur_nots = cand_nots;
                        improved = true;
                    }
                }
                if !improved {
                    break;
                }
            }
            if cur_nots < global_best_nots
                || (cur_nots == global_best_nots && cur_mask < global_best_mask)
            {
                global_best_nots = cur_nots;
                global_best_mask = cur_mask;
            }
        }
        (global_best_mask, global_best_nots, SearchMode::Local)
    };

    let ordinary = materialize_ordinary(dag, best_mask)?;
    let ordinary_word = ordinary.eval()?;
    if ordinary_word != signed_word {
        return Err(format!(
            "internal replay mismatch: ordinary tape 0x{ordinary_word:016x} != signed DAG 0x{signed_word:016x}"
        ));
    }
    let expected_paid = g_count + best_nots;
    if ordinary.gates.len() != expected_paid {
        return Err(format!(
            "internal gate count mismatch: materialized {} != expected {expected_paid}",
            ordinary.gates.len()
        ));
    }

    Ok(PolarizeResult {
        truth_table: signed_word,
        signed_binary_gates: g_count,
        paid_aon_gates: ordinary.gates.len(),
        materialized_nots: best_nots,
        polarity_mask: best_mask,
        search_mode: mode,
        ordinary,
    })
}

fn parse_signed_wire(tok: &str) -> Result<SignedWire, String> {
    let (neg, rest) = if let Some(r) = tok.strip_prefix('~').or_else(|| tok.strip_prefix('!')) {
        (true, r)
    } else {
        (false, tok)
    };
    if rest.is_empty() || !rest.bytes().all(|b| b.is_ascii_digit()) {
        return Err(format!("invalid signed wire {tok:?}"));
    }
    let wire: usize = rest
        .parse()
        .map_err(|_| format!("invalid wire index in {tok:?}"))?;
    Ok(SignedWire { wire, neg })
}

/// Parse a signed binary DAG from newline- or semicolon-separated statements:
/// `and <w1> <w2>`, `or <w1> <w2>`, and a single `out <w>` (prefix `~` or `!` negates a wire).
pub fn parse_signed_dag(src: &str) -> Result<SignedDag, String> {
    let mut gates = Vec::new();
    let mut output: Option<SignedWire> = None;

    for raw_line in src.lines() {
        let no_comment = raw_line.split('#').next().unwrap_or("");
        for stmt in no_comment.split(';') {
            let trimmed = stmt.trim();
            if trimmed.is_empty() {
                continue;
            }
            let parts: Vec<&str> = trimmed.split_whitespace().collect();
            match parts.as_slice() {
                ["and", a, b] => {
                    if output.is_some() {
                        return Err("gate declared after 'out'".into());
                    }
                    gates.push(SignedGate {
                        op: SignedOp::And,
                        lhs: parse_signed_wire(a)?,
                        rhs: parse_signed_wire(b)?,
                    });
                }
                ["or", a, b] => {
                    if output.is_some() {
                        return Err("gate declared after 'out'".into());
                    }
                    gates.push(SignedGate {
                        op: SignedOp::Or,
                        lhs: parse_signed_wire(a)?,
                        rhs: parse_signed_wire(b)?,
                    });
                }
                ["out", w] => {
                    if output.is_some() {
                        return Err("duplicate 'out' declaration".into());
                    }
                    output = Some(parse_signed_wire(w)?);
                }
                _ => return Err(format!("invalid signed DAG statement {trimmed:?}")),
            }
        }
    }

    let output = output.ok_or_else(|| "missing 'out <wire>' statement".to_string())?;
    let dag = SignedDag {
        inputs: INPUTS,
        gates,
        output,
    };
    dag.validate()?;
    Ok(dag)
}

fn parse_u64_word(s: &str) -> Result<u64, Box<dyn Error>> {
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        Ok(u64::from_str_radix(hex, 16)?)
    } else {
        Ok(s.parse()?)
    }
}

fn open_regular_nonblocking(path: &Path) -> io::Result<fs::File> {
    let mut opts = OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        #[cfg(all(
            target_os = "linux",
            any(target_arch = "x86_64", target_arch = "x86", target_arch = "riscv64")
        ))]
        const FLAGS: i32 = 0x0000_0800 | 0x0002_0000; // O_NONBLOCK | O_NOFOLLOW
        #[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "arm")))]
        const FLAGS: i32 = 0x0000_0800 | 0x0000_8000; // O_NONBLOCK (04000) | O_NOFOLLOW (0100000)
        #[cfg(any(
            target_os = "macos",
            target_os = "freebsd",
            target_os = "openbsd",
            target_os = "netbsd"
        ))]
        const FLAGS: i32 = 0x0004 | 0x0100; // O_NONBLOCK | O_NOFOLLOW
        #[cfg(not(any(
            all(
                target_os = "linux",
                any(
                    target_arch = "x86_64",
                    target_arch = "x86",
                    target_arch = "riscv64",
                    target_arch = "aarch64",
                    target_arch = "arm"
                )
            ),
            target_os = "macos",
            target_os = "freebsd",
            target_os = "openbsd",
            target_os = "netbsd"
        )))]
        const FLAGS: i32 = 0;
        if FLAGS != 0 {
            opts.custom_flags(FLAGS);
        }
    }
    opts.open(path)
}

fn read_dag_input(arg: &str) -> Result<String, Box<dyn Error>> {
    if arg == "-" {
        let mut buf = Vec::new();
        io::stdin()
            .take(MAX_DAG_FILE_BYTES + 1)
            .read_to_end(&mut buf)?;
        if buf.len() as u64 > MAX_DAG_FILE_BYTES {
            return Err(format!("stdin exceeded {MAX_DAG_FILE_BYTES} bytes").into());
        }
        return Ok(String::from_utf8(buf)?);
    }
    let path = Path::new(arg);
    let meta = fs::symlink_metadata(path)?;
    if meta.file_type().is_symlink() || !meta.file_type().is_file() {
        return Err(format!("refusing non-regular or symlinked DAG input: {arg}").into());
    }
    let file = open_regular_nonblocking(path)?;
    let fmeta = file.metadata()?;
    if !fmeta.file_type().is_file() {
        return Err(format!("refusing non-regular DAG input after open: {arg}").into());
    }
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        if fmeta.dev() != meta.dev() || fmeta.ino() != meta.ino() {
            return Err(format!("DAG input changed during open: {arg}").into());
        }
    }
    let mut buf = Vec::new();
    file.take(MAX_DAG_FILE_BYTES + 1).read_to_end(&mut buf)?;
    if buf.len() as u64 > MAX_DAG_FILE_BYTES {
        return Err(format!("DAG file exceeded {MAX_DAG_FILE_BYTES} bytes").into());
    }
    Ok(String::from_utf8(buf)?)
}

pub fn run(args: &[OsString], mut out: impl Write) -> Result<bool, Box<dyn Error>> {
    let mut exhaustive_limit = DEFAULT_EXHAUSTIVE_LIMIT;
    let mut expect_table: Option<u64> = None;
    let mut input_path: Option<&str> = None;

    let mut i = 0;
    while i < args.len() {
        let s = args[i]
            .to_str()
            .ok_or("polarize arguments must be valid UTF-8")?;
        match s {
            "-h" | "--help" => {
                writeln!(
                    out,
                    "Usage: circuit-finder polarize [--exhaustive-limit N] [--expect-table U64] <signed-dag-file|->"
                )?;
                return Ok(true);
            }
            "--exhaustive-limit" => {
                i += 1;
                let val = args
                    .get(i)
                    .and_then(|v| v.to_str())
                    .ok_or("--exhaustive-limit requires an integer argument")?;
                exhaustive_limit = val.parse()?;
                if exhaustive_limit > DEFAULT_EXHAUSTIVE_LIMIT {
                    return Err(format!(
                        "--exhaustive-limit {exhaustive_limit} exceeds maximum {DEFAULT_EXHAUSTIVE_LIMIT}"
                    )
                    .into());
                }
            }
            "--expect-table" => {
                i += 1;
                let val = args
                    .get(i)
                    .and_then(|v| v.to_str())
                    .ok_or("--expect-table requires a u64 argument")?;
                expect_table = Some(parse_u64_word(val)?);
            }
            other if other.starts_with('-') && other != "-" => {
                return Err(format!("unknown polarize flag {other:?}").into());
            }
            other => {
                if input_path.is_some() {
                    return Err("polarize accepts exactly one signed DAG input path or '-'".into());
                }
                input_path = Some(other);
            }
        }
        i += 1;
    }

    let input_path =
        input_path.ok_or("polarize requires a signed DAG file path or '-' for stdin")?;
    let src = read_dag_input(input_path)?;
    let dag = parse_signed_dag(&src)?;
    let res = polarize(&dag, exhaustive_limit)?;

    if let Some(want) = expect_table {
        if res.truth_table != want {
            writeln!(
                out,
                "mismatch\texpected=0x{want:016x}\tactual=0x{:016x}",
                res.truth_table
            )?;
            return Ok(false);
        }
    }

    writeln!(out, "witness_kind\tupper-witness")?;
    writeln!(out, "search_mode\t{}", res.search_mode.name())?;
    writeln!(out, "truth_table_dec\t{}", res.truth_table)?;
    writeln!(out, "truth_table_hex\t0x{:016x}", res.truth_table)?;
    writeln!(out, "signed_binary_gates\t{}", res.signed_binary_gates)?;
    writeln!(out, "paid_aon_gates\t{}", res.paid_aon_gates)?;
    writeln!(out, "materialized_nots\t{}", res.materialized_nots)?;
    writeln!(out, "polarity_mask\t0x{:x}", res.polarity_mask)?;
    writeln!(out, "signed_dag\t{}", dag.format_compact())?;
    writeln!(out, "ordinary_tape\t{}", res.ordinary.format_lean())?;
    Ok(true)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn inverted_primary_and_shared_opposite_polarity() {
        // Two consumers both request ~0; a single shared NOT(0) must be materialized.
        // Gate 6: ~0 & 1; Gate 7: ~0 | 2; Out: 6 & 7
        let dag = parse_signed_dag("and ~0 1; or ~0 2; and 6 7; out 8").unwrap();
        let res = polarize(&dag, DEFAULT_EXHAUSTIVE_LIMIT).unwrap();
        assert_eq!(res.signed_binary_gates, 3);
        assert_eq!(res.materialized_nots, 1);
        assert_eq!(res.paid_aon_gates, 4);
        assert_eq!(res.ordinary.eval().unwrap(), dag.eval().unwrap());
    }

    #[test]
    fn inverted_final_output_absorbed_by_de_morgan() {
        // Gate 6: ~0 & ~1; Out: ~6 == 0 | 1.
        // Flipping gate 6 polarity computes 0 | 1 directly with 0 materialized NOTs!
        let dag = parse_signed_dag("and ~0 ~1; out ~6").unwrap();
        let res = polarize(&dag, DEFAULT_EXHAUSTIVE_LIMIT).unwrap();
        assert_eq!(res.signed_binary_gates, 1);
        assert_eq!(res.materialized_nots, 0);
        assert_eq!(res.paid_aon_gates, 1);
        assert_eq!(res.truth_table, INPUT_COLUMNS[0] | INPUT_COLUMNS[1]);
        assert_eq!(res.ordinary.eval().unwrap(), dag.eval().unwrap());
    }

    #[test]
    fn shared_internal_opposite_polarity_and_exhaustive_reference() {
        // Gate 6 = x0 & x1. Both 6 and ~6 are used downstream, so exactly 1 NOT is needed on wire 6.
        // Gate 7 = 6 | x2; Gate 8 = ~6 & x3; Gate 9 = ~6 & x4; Gate 10 = 7 & 8; Gate 11 = 10 | 9; Out = 11.
        let dag = parse_signed_dag("and 0 1; or 6 2; and ~6 3; and ~6 4; and 7 8; or 10 9; out 11")
            .unwrap();
        let res = polarize(&dag, DEFAULT_EXHAUSTIVE_LIMIT).unwrap();
        // Verify exhaustive reference: no polarity assignment can beat res.paid_aon_gates.
        let mut min_paid = usize::MAX;
        for mask in 0..(1u64 << dag.gates.len()) {
            let paid = dag.gates.len() + count_materialized_nots(&dag, mask);
            if paid < min_paid {
                min_paid = paid;
            }
            let tape = materialize_ordinary(&dag, mask).unwrap();
            assert_eq!(tape.eval().unwrap(), dag.eval().unwrap());
            assert_eq!(tape.gates.len(), paid);
        }
        assert_eq!(res.paid_aon_gates, min_paid);
        assert_eq!(res.materialized_nots, 1);
        assert_eq!(res.paid_aon_gates, 7);
    }

    struct TempDirGuard(std::path::PathBuf);
    impl Drop for TempDirGuard {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn make_temp_dir(tag: &str) -> TempDirGuard {
        let dir = std::env::temp_dir().join(format!(
            "circuit-finder-polarize-{tag}-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        TempDirGuard(dir)
    }

    #[test]
    fn recovers_13_gate_tape_for_18446655015575194881() {
        const TARGET: u64 = 18_446_655_015_575_194_881;
        let dag = parse_signed_dag(
            "or 5 1; or 2 0; or 6 7; or 2 4; and ~0 9; or ~6 10; and ~3 ~4; or 11 12; and 5 4; and 8 ~14; and 15 13; out ~16",
        )
        .unwrap();
        assert_eq!(dag.eval().unwrap(), TARGET);

        let res = polarize(&dag, DEFAULT_EXHAUSTIVE_LIMIT).unwrap();
        assert_eq!(res.truth_table, TARGET);
        assert_eq!(res.search_mode, SearchMode::Exhaustive);
        assert_eq!(res.signed_binary_gates, 11);
        assert_eq!(res.materialized_nots, 2);
        assert_eq!(res.paid_aon_gates, 13);
        assert_eq!(res.ordinary.eval().unwrap(), TARGET);
        assert_eq!(res.ordinary.gates.len(), 13);

        // Verify CLI output reports paid gates separately from signed binary count and labels upper-witness.
        let mut buf = Vec::new();
        let guard = make_temp_dir("target13");
        let dag_path = guard.0.join("signed.dag");
        fs::write(&dag_path, dag.format_compact()).unwrap();
        let ok = run(
            &[
                OsString::from("--expect-table"),
                OsString::from("18446655015575194881"),
                dag_path.as_os_str().to_os_string(),
            ],
            &mut buf,
        )
        .unwrap();
        assert!(ok);
        let text = String::from_utf8(buf).unwrap();
        assert!(text.contains("witness_kind\tupper-witness\n"));
        assert!(text.contains("signed_binary_gates\t11\n"));
        assert!(text.contains("paid_aon_gates\t13\n"));
        assert!(text.contains("materialized_nots\t2\n"));
        assert!(text.contains("ordinary_tape\t⟨["));

        // Mismatched --expect-table returns Ok(false) (exit 1).
        let mut mismatch_buf = Vec::new();
        let mismatch_ok = run(
            &[
                OsString::from("--expect-table"),
                OsString::from("0"),
                dag_path.as_os_str().to_os_string(),
            ],
            &mut mismatch_buf,
        )
        .unwrap();
        assert!(!mismatch_ok);
    }

    #[test]
    fn boundary_zero_and_max_64_gates_and_exhaustive_limit_bounds() {
        // G = 0: direct primary output and negated primary output.
        let d0 = parse_signed_dag("out 0").unwrap();
        let r0 = polarize(&d0, DEFAULT_EXHAUSTIVE_LIMIT).unwrap();
        assert_eq!(r0.signed_binary_gates, 0);
        assert_eq!(r0.paid_aon_gates, 0);
        assert_eq!(r0.materialized_nots, 0);
        assert_eq!(r0.ordinary.eval().unwrap(), INPUT_COLUMNS[0]);

        let d0n = parse_signed_dag("out ~0").unwrap();
        let r0n = polarize(&d0n, DEFAULT_EXHAUSTIVE_LIMIT).unwrap();
        assert_eq!(r0n.signed_binary_gates, 0);
        assert_eq!(r0n.paid_aon_gates, 1);
        assert_eq!(r0n.materialized_nots, 1);
        assert_eq!(r0n.ordinary.eval().unwrap(), !INPUT_COLUMNS[0]);

        // G = 64: exercises all_ones = u64::MAX and bit = 63 in local search.
        let mut stmts = Vec::with_capacity(65);
        for g in 0..64 {
            let prev = if g == 0 { 0 } else { 6 + g - 1 };
            let op = if g % 2 == 0 { "and" } else { "or" };
            stmts.push(format!("{op} ~{prev} {}", g % 6));
        }
        stmts.push("out ~69".to_string());
        let d64 = parse_signed_dag(&stmts.join("; ")).unwrap();
        let r64 = polarize(&d64, DEFAULT_EXHAUSTIVE_LIMIT).unwrap();
        assert_eq!(r64.search_mode, SearchMode::Local);
        assert_eq!(r64.signed_binary_gates, 64);
        assert_eq!(r64.ordinary.eval().unwrap(), d64.eval().unwrap());

        // G = 65: rejected by validate().
        stmts.pop();
        stmts.push("and 69 0".to_string());
        stmts.push("out 70".to_string());
        assert!(parse_signed_dag(&stmts.join("; ")).is_err());

        // --exhaustive-limit 0 forces local search; --exhaustive-limit 21 is rejected.
        let guard = make_temp_dir("limits");
        let p = guard.0.join("small.dag");
        fs::write(&p, "and ~0 1; out ~6\n").unwrap();
        let mut out = Vec::new();
        assert!(run(
            &[
                OsString::from("--exhaustive-limit"),
                OsString::from("0"),
                p.as_os_str().to_os_string(),
            ],
            &mut out
        )
        .unwrap());
        assert!(String::from_utf8(out)
            .unwrap()
            .contains("search_mode\tlocal\n"));

        let mut err_out = Vec::new();
        assert!(run(
            &[
                OsString::from("--exhaustive-limit"),
                OsString::from("21"),
                p.as_os_str().to_os_string(),
            ],
            &mut err_out
        )
        .is_err());
    }

    #[test]
    fn rejects_oversized_and_symlinked_dag_inputs() {
        let guard = make_temp_dir("security");
        let big = guard.0.join("big.dag");
        let payload = "#".repeat((MAX_DAG_FILE_BYTES as usize) + 16);
        fs::write(&big, payload).unwrap();
        let mut out = Vec::new();
        assert!(run(&[big.as_os_str().to_os_string()], &mut out).is_err());

        #[cfg(unix)]
        {
            let real = guard.0.join("real.dag");
            fs::write(&real, "and 0 1; out 6\n").unwrap();
            let link = guard.0.join("link.dag");
            std::os::unix::fs::symlink(&real, &link).unwrap();
            let mut sym_out = Vec::new();
            assert!(run(&[link.as_os_str().to_os_string()], &mut sym_out).is_err());

            // Verify open_regular_nonblocking itself refuses symlinks and does not hang on FIFOs.
            assert!(open_regular_nonblocking(&link).is_err());
            let fifo = guard.0.join("pipe.dag");
            let status = std::process::Command::new("mkfifo").arg(&fifo).status();
            if let Ok(st) = status {
                if st.success() {
                    let f = open_regular_nonblocking(&fifo).unwrap();
                    assert!(!f.metadata().unwrap().file_type().is_file());
                    let mut fifo_out = Vec::new();
                    assert!(run(&[fifo.as_os_str().to_os_string()], &mut fifo_out).is_err());
                }
            }
        }
    }

    #[test]
    fn local_search_mode_verifies_replay() {
        let dag = parse_signed_dag("and ~0 1; or ~0 2; and 6 7; out ~8").unwrap();
        let res = polarize(&dag, 2).unwrap();
        assert_eq!(res.search_mode, SearchMode::Local);
        assert_eq!(res.ordinary.eval().unwrap(), dag.eval().unwrap());
    }

    #[test]
    fn rejects_invalid_and_non_reads_back_dags() {
        assert!(parse_signed_dag("and 0 6; out 6").is_err());
        assert!(parse_signed_dag("and 0 1").is_err());
        assert!(parse_signed_dag("out 99").is_err());
        assert!(parse_signed_dag("xor 0 1; out 6").is_err());
    }
}
