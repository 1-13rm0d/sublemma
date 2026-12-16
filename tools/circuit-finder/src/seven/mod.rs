//! Index and transport the single-literal mono7-class-v2 statements.
mod orbit;
use crate::{emit, index, source};
use std::collections::HashSet;
use std::error::Error;
use std::ffi::OsString;
use std::fs;
use std::io::{self, BufRead, Write};
use std::path::Path;
use std::sync::OnceLock;

const STATEMENT: &str = "∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit TABLE (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit TABLE (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)";
const MAGIC: &str = "circuit-finder-mono7-v1";

fn number(value: &str) -> Option<u128> {
    if let Some(hex) = value.strip_prefix("0x") {
        if hex.is_empty() || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
            return None;
        }
        u128::from_str_radix(hex, 16).ok()
    } else if !value.is_empty() && value.bytes().all(|b| b.is_ascii_digit()) {
        value.parse().ok()
    } else {
        None
    }
}

// Keep token boundaries: e.g. `Fin7` is not the type `Fin 7`.
fn tokens(mut text: &str) -> impl Iterator<Item = &str> {
    std::iter::from_fn(move || {
        text = text.trim_start();
        let first = text.chars().next()?;
        let word = |c: char| c.is_alphanumeric() || c == '_' || c == '\'';
        let len = if word(first) {
            text.find(|c: char| !word(c)).unwrap_or(text.len())
        } else {
            first.len_utf8()
        };
        let (token, rest) = text.split_at(len);
        text = rest;
        Some(token)
    })
}

fn declaration(text: &str) -> Result<(&str, u64, u128), Box<dyn Error>> {
    let (header, unit) = emit::declaration(text)?;
    let header = header.trim_end_matches(":=").trim_end();
    let (name, ty) = header
        .strip_prefix(source::THEOREM)
        .ok_or("missing seven-input theorem name")?
        .split_once(':')
        .ok_or("missing seven-input signature")?;
    if name.trim_end() != unit.to_string() {
        return Err("expected a canonical decimal unit ID".into());
    }
    let ty = ty.trim();
    let ty = ty
        .strip_prefix('(')
        .and_then(|t| t.strip_suffix(')'))
        .unwrap_or(ty);
    static EXPECTED: OnceLock<Vec<&str>> = OnceLock::new();
    let mut actual = tokens(ty);
    let mut table = None;
    for &expected in EXPECTED.get_or_init(|| tokens(STATEMENT).collect()) {
        let token = actual.next().ok_or("incomplete mono7-class-v2 statement")?;
        if expected == "TABLE" {
            let n = number(token).ok_or("invalid seven-input table literal")?;
            if table.replace(n).is_some_and(|old| old != n) {
                return Err("different premise and conclusion tables".into());
            }
        } else if token != expected {
            return Err("unsupported mono7-class-v2 statement".into());
        }
    }
    if actual.next().is_some() {
        return Err("unexpected trailing seven-input statement tokens".into());
    }
    Ok((header, unit, table.ok_or("missing seven-input table")?))
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct Record {
    key: u128,
    bytes: usize,
    unit: u64,
    word: u128,
}

fn build(repo: &Path, path: &Path, reference: &str) -> Result<usize, Box<dyn Error>> {
    let rev = source::resolve(repo, reference)?;
    let mut records = Vec::new();
    // A newline before the arity is also a possible match. All candidates
    // must pass the full token-level check before entering the index.
    source::visit_candidates(
        repo,
        &rev,
        r"HasCircuitSize([[:space:]]+7([^[:alnum:]_]|$)|[[:space:]]*$)",
        |unit, text| {
            if let Ok((_, id, word)) = declaration(text) {
                if id == unit {
                    records.push(Record {
                        key: orbit::canonical(word).key,
                        bytes: text.len(),
                        unit,
                        word,
                    });
                }
            }
            Ok(())
        },
    )?;
    if records.is_empty() {
        return Err("no supported mono7-class-v2 statements at this revision".into());
    }
    records.sort_unstable();
    index::write_atomically(path, |out| {
        writeln!(out, "{MAGIC}\t{rev}\t{}", records.len())?;
        for r in &records {
            writeln!(
                out,
                "{:032x}\t{}\t{}\t{:032x}",
                r.key, r.bytes, r.unit, r.word
            )?;
        }
        Ok(())
    })?;
    Ok(records.len())
}

struct Index {
    revision: String,
    records: Vec<Record>,
}

impl Index {
    fn open(file: &Path) -> Result<Self, Box<dyn Error>> {
        let mut lines = io::BufReader::new(fs::File::open(file)?).lines();
        let header = lines.next().ok_or("empty seven-input index")??;
        let mut fields = header.split('\t');
        if fields.next() != Some(MAGIC) {
            return Err("invalid seven-input index header".into());
        }
        let rev = fields
            .next()
            .filter(|s| index::valid_revision(s))
            .ok_or("invalid seven-input index revision")?;
        let count: usize = fields
            .next()
            .ok_or("missing seven-input record count")?
            .parse()?;
        if fields.next().is_some() || count == 0 {
            return Err("invalid seven-input record count".into());
        }
        let mut records = Vec::new();
        let mut units = HashSet::new();
        for line in lines {
            let line = line?;
            let mut fields = line.split('\t');
            let mut next = || fields.next().ok_or("truncated seven-input record");
            let key = u128::from_str_radix(next()?, 16)?;
            let bytes = next()?.parse()?;
            let unit = next()?.parse()?;
            let word = u128::from_str_radix(next()?, 16)?;
            if fields.next().is_some() || !units.insert(unit) {
                return Err("invalid or duplicate seven-input record".into());
            }
            let r = Record {
                key,
                bytes,
                unit,
                word,
            };
            if records.last().is_some_and(|last| *last > r) {
                return Err("unsorted seven-input index".into());
            }
            records.push(r);
        }
        if records.len() != count {
            return Err("seven-input index record count mismatch".into());
        }
        Ok(Self {
            revision: rev.to_owned(),
            records,
        })
    }
    fn matches(&self, key: u128) -> &[Record] {
        let start = self.records.partition_point(|r| r.key < key);
        let end = self.records.partition_point(|r| r.key <= key);
        &self.records[start..end]
    }
}

fn mapping(
    record: Record,
    target: orbit::Canonical,
    word: u128,
) -> Result<orbit::Mapping, Box<dyn Error>> {
    orbit::between(orbit::canonical(record.word), target)
        .filter(|m| m.apply(record.word) == word)
        .ok_or_else(|| "indexed mapping failed independent verification on 128 inputs".into())
}

fn draft(
    repo: &Path,
    index: &Index,
    skeleton: &str,
    choice: &str,
) -> Result<String, Box<dyn Error>> {
    let (signature, target_unit, word) = declaration(skeleton)?;
    let (imports, _) = emit::imports_and_body(skeleton)?;
    let target = orbit::canonical(word);
    let selected = if choice == "smallest" {
        None
    } else {
        Some(
            choice
                .strip_prefix("L-meta-")
                .unwrap_or(choice)
                .parse::<u64>()?,
        )
    };
    let mut best: Option<(usize, u64, String)> = None;
    let mut failures = Vec::new();
    for &r in index.matches(target.key) {
        if r.unit == target_unit || selected.is_some_and(|id| id != r.unit) {
            continue;
        }
        let result = (|| -> Result<String, Box<dyn Error>> {
            let map = mapping(r, target, word)?;
            let source = source::read_proof(repo, &index.revision, r.unit)?;
            let (_, id, src) = declaration(&source)?;
            if (id, src, source.len()) != (r.unit, r.word, r.bytes) {
                return Err("record differs from pinned proof".into());
            }
            if map.dual && ((src >> 127) == 0 || (word >> 127) == 0) {
                return Err("dual transport requires true at the all-ones input".into());
            }
            let copied = format!("Mono7Source{target_unit}_{id}");
            emit::Transport {
                revision: &index.revision,
                source_unit: r.unit,
                copied_name: &copied,
                target_unit,
                source_word: src,
                target_word: word,
                perm: map.perm,
                dual: map.dual,
            }
            .render(
                &emit::prepare_seven_text(&source, Some((r.unit, &copied)))?,
                &imports,
                &emit::prepare_seven_text(signature, None)?,
            )
        })();
        match result {
            Ok(code)
                if best
                    .as_ref()
                    .map_or(true, |(size, id, _)| (code.len(), r.unit) < (*size, *id)) =>
            {
                best = Some((code.len(), r.unit, code));
            }
            Ok(_) => {}
            Err(e) => failures.push(format!("L-meta-{}: {e}", r.unit)),
        }
    }
    if let Some((_, _, code)) = best {
        return Ok(code);
    }
    if failures.is_empty() {
        Err("no different indexed mono7 source matches the target".into())
    } else {
        Err(failures.join("; ").into())
    }
}

pub fn run(args: &[OsString], mut out: impl Write) -> Result<bool, Box<dyn Error>> {
    match args {
        [cmd, repo, file, refs @ ..] if cmd == "index" && refs.len() <= 1 => {
            let n = build(
                Path::new(repo),
                Path::new(file),
                crate::git_reference(refs.first())?,
            )?;
            writeln!(out, "Indexed {n} mono7-class-v2 proofs")?;
        }
        [cmd, file, query] if cmd == "find" => {
            let index = Index::open(Path::new(file))?;
            let word = number(crate::text_arg(query, "table")?)
                .ok_or("expected an unsigned 128-bit table")?;
            let target = orbit::canonical(word);
            let hits = index.matches(target.key);
            for &r in hits {
                let m = mapping(r, target, word)?;
                let perm = m.perm.map(|i| i.to_string()).join(",");
                let size = emit::seven_size_hint(r.bytes, m.dual);
                writeln!(
                    out,
                    "L-meta-{}\t{}\t{}\t0x{:032x}\t{}\t{}\t{}\t{}",
                    r.unit,
                    index.revision,
                    source::path(r.unit),
                    r.word,
                    perm,
                    m.dual,
                    r.bytes,
                    size
                )?;
            }
            return Ok(!hits.is_empty());
        }
        [cmd, repo, file, source, skeleton] if cmd == "emit-lean" => {
            let index = Index::open(Path::new(file))?;
            let text = fs::read_to_string(skeleton)?;
            write!(
                out,
                "{}",
                draft(
                    Path::new(repo),
                    &index,
                    &text,
                    crate::text_arg(source, "source unit")?
                )?
            )?;
        }
        _ => return Err(crate::HELP.into()),
    }
    Ok(true)
}
