use crate::index::{Index, Record};
use crate::orbit;
use crate::source;
use std::collections::HashMap;
use std::error::Error;
use std::fmt::Write;
use std::fs;
use std::path::Path;

const TEMPLATE: &str = include_str!("../lean/transport.lean.in");
const PERMUTATION_TEMPLATE: &str = include_str!("../lean/permutation.lean.in");
const FILE_LIMIT: usize = 512 * 1024;

pub(crate) fn seven_size_hint(source_bytes: usize, dual: bool) -> &'static str {
    let transport_bytes = if dual {
        TEMPLATE.len()
    } else {
        PERMUTATION_TEMPLATE.len()
    };
    if source_bytes > FILE_LIMIT {
        "source-over-limit"
    } else if source_bytes.saturating_add(transport_bytes) >= FILE_LIMIT {
        "near-limit"
    } else {
        "check-draft-size"
    }
}

pub(crate) fn declaration(text: &str) -> Result<(&str, u64), Box<dyn Error>> {
    let mut declarations = std::iter::once(0)
        .chain(text.match_indices('\n').map(|(index, _)| index + 1))
        .filter(|&index| text[index..].starts_with(source::THEOREM));
    let start = declarations
        .next()
        .ok_or("missing top-level table theorem")?;
    let start = match declarations.next() {
        None => uncommented_declaration(text, std::iter::once(start), true)
            .ok_or("missing top-level table theorem")?,
        Some(second) => {
            uncommented_declaration(text, [start, second].into_iter().chain(declarations), false)
                .ok_or("expected exactly one top-level table theorem")?
        }
    };
    let declaration = &text[start..];
    let body = declaration.find(":=").ok_or("missing theorem body")?;
    let signature = declaration[..body].trim_end();
    let id = signature[source::THEOREM.len()..]
        .split_once(':')
        .ok_or("missing theorem signature")?
        .0
        .trim()
        .parse()?;
    Ok((&declaration[..body + 2], id))
}

fn find_declaration(text: &str) -> Result<(&str, u64, u64), Box<dyn Error>> {
    let (header, id) = declaration(text)?;
    let word = source::extract(header, id).ok_or("unsupported table theorem signature")?;
    Ok((header.trim_end_matches(":=").trim_end(), id, word))
}

// The caller supplies candidate start offsets in source order.
pub(crate) fn uncommented_declaration(
    text: &str,
    candidates: impl Iterator<Item = usize>,
    scan_literals: bool,
) -> Option<usize> {
    let mut position = 0;
    let mut last_code_end = 0;
    let mut selected = None;
    for candidate in candidates {
        while position < candidate {
            position = skip_ws_and_comments(text, position).ok()?;
            if position >= candidate {
                break;
            }
            let rest = &text[position..];
            let ch = rest.chars().next()?;
            position = match ch {
                '"' if scan_literals => {
                    let interpolated = interpolation_prefix(text, last_code_end);
                    if interpolated && last_code_end != position {
                        return Some(candidate);
                    }
                    match skip_string(text, position, interpolated) {
                        Some(end) => end,
                        None if interpolated => return Some(candidate),
                        None => return None,
                    }
                }
                '«' if scan_literals => position + rest.find('»')? + '»'.len_utf8(),
                '\'' if scan_literals && starts_token(text, position) => {
                    position + character_len(rest).unwrap_or(1)
                }
                '`' if scan_literals && rest.starts_with("`(") => {
                    let Some(end) = plain_group_end(text, position + 1, '(', ')') else {
                        return Some(candidate);
                    };
                    end
                }
                '`' if scan_literals => position + 1,
                // Multiple apparent headers retain the conservative
                // ambiguity check from the nested-comment fallback.
                '"' | '«' | '`' => return None,
                _ => position + ch.len_utf8(),
            };
            last_code_end = position;
        }
        if position == candidate && selected.replace(candidate).is_some() {
            return None;
        }
    }
    selected
}

fn starts_token(text: &str, position: usize) -> bool {
    !text[..position]
        .chars()
        .next_back()
        .is_some_and(|ch| is_ident_char(ch) || matches!(ch, '!' | '?' | '»'))
}

fn interpolation_prefix(text: &str, end: usize) -> bool {
    ["s!", "m!", "f!"].into_iter().any(|prefix| {
        text[..end]
            .strip_suffix(prefix)
            .is_some_and(|before| !before.ends_with(['.', '`']) && starts_token(text, before.len()))
    })
}

fn character_len(text: &str) -> Option<usize> {
    let body = text.strip_prefix('\'')?;
    let body = body.strip_prefix('\\').unwrap_or(body);
    let (_, end) = body.split_at(body.chars().next()?.len_utf8());
    Some(text.len() - end.strip_prefix('\'')?.len())
}

fn plain_group_end(text: &str, start: usize, open: char, close: char) -> Option<usize> {
    let mut depth = 1;
    let mut position = start + open.len_utf8();
    loop {
        position = skip_ws_and_comments(text, position).ok()?;
        let ch = text[position..].chars().next()?;
        position += ch.len_utf8();
        match ch {
            '"' | '\'' | '«' | '`' => return None,
            ch if ch == open => depth += 1,
            ch if ch == close => {
                depth -= 1;
                if depth == 0 {
                    return Some(position);
                }
            }
            _ => {}
        }
    }
}

fn skip_string(text: &str, quote: usize, interpolated: bool) -> Option<usize> {
    let body = &text[quote + 1..];
    let prefix = text[..quote].trim_end_matches('#');
    if let Some(before) = prefix.strip_suffix('r') {
        if starts_token(text, before.len()) {
            let hashes = &text[prefix.len()..quote];
            return body.match_indices('"').find_map(|(offset, _)| {
                body[offset + 1..]
                    .starts_with(hashes)
                    .then_some(quote + 2 + offset + hashes.len())
            });
        }
    }
    let mut position = quote + 1;
    while let Some(ch) = text[position..].chars().next() {
        let next = position + ch.len_utf8();
        position = match ch {
            '\\' => next + text[next..].chars().next()?.len_utf8(),
            '"' => return Some(next),
            '{' if interpolated => plain_group_end(text, position, '{', '}')?,
            _ => next,
        };
    }
    None
}

fn skip_block_comment(text: &str, start: usize) -> Result<usize, &'static str> {
    let mut pos = start + 2;
    let mut depth = 1usize;
    while depth > 0 {
        let rest = &text[pos..];
        if rest.is_empty() {
            return Err("unclosed block comment in Lean header");
        }
        if rest.starts_with("/-") {
            depth += 1;
            pos += 2;
        } else if rest.starts_with("-/") {
            depth -= 1;
            pos += 2;
        } else {
            pos += rest.chars().next().unwrap().len_utf8();
        }
    }
    Ok(pos)
}

fn skip_ws_and_comments(text: &str, mut pos: usize) -> Result<usize, &'static str> {
    loop {
        let trimmed = text[pos..].trim_start();
        pos = text.len() - trimmed.len();
        let rest = &text[pos..];
        if rest.starts_with("--") {
            pos = rest.find('\n').map_or(text.len(), |nl| pos + nl + 1);
        } else if rest.starts_with("/-") {
            pos = skip_block_comment(text, pos)?;
        } else {
            return Ok(pos);
        }
    }
}

fn is_ident_char(ch: char) -> bool {
    ch.is_alphanumeric() || ch == '_' || ch == '\''
}

fn valid_module_name(module: &str) -> bool {
    let ok_part = |part: &str| !part.is_empty() && part.chars().all(is_ident_char);
    !module.is_empty() && module.split('.').all(ok_part)
}

fn is_import_boundary(rest: &str) -> bool {
    let starts_ws = rest.chars().next().is_some_and(char::is_whitespace);
    rest.is_empty() || rest.starts_with("--") || rest.starts_with("/-") || starts_ws
}

fn module_token_len(rest: &str) -> usize {
    for (idx, ch) in rest.char_indices() {
        let tail = &rest[idx..];
        if ch.is_whitespace() || tail.starts_with("--") || tail.starts_with("/-") {
            return idx;
        }
    }
    rest.len()
}

pub(crate) fn imports_and_body(text: &str) -> Result<(Vec<&str>, &str), &'static str> {
    let mut body_start = 0;
    let mut imports = Vec::new();
    loop {
        let pos = skip_ws_and_comments(text, body_start)?;
        let Some(after_kw) = text[pos..].strip_prefix("import") else {
            break;
        };
        if !is_import_boundary(after_kw) {
            break;
        }
        let mod_start = skip_ws_and_comments(text, pos + "import".len())?;
        let mod_end = mod_start + module_token_len(&text[mod_start..]);
        let module = &text[mod_start..mod_end];
        if !valid_module_name(module) {
            return Err("invalid or missing module name in Lean import");
        }
        if !imports.contains(&module) {
            imports.push(module);
        }
        let mut end = mod_end;
        loop {
            let line_rest = text[end..].trim_start_matches([' ', '\t', '\r']);
            end = text.len() - line_rest.len();
            if text[end..].starts_with("--") {
                end = text[end..].find('\n').map_or(text.len(), |nl| end + nl + 1);
                break;
            }
            if text[end..].starts_with("/-") {
                let after_comment = skip_block_comment(text, end)?;
                if !text[end..after_comment].contains('\n') {
                    end = after_comment;
                    continue;
                }
            }
            if text[end..].starts_with('\n') {
                end += 1;
            }
            break;
        }
        body_start = end;
    }
    Ok((imports, &text[body_start..]))
}

fn permutation_text<const N: usize>(perm: [usize; N]) -> String {
    perm.map(|i| i.to_string()).join(", ")
}

struct Target<'a> {
    signature: &'a str,
    unit: u64,
    word: u64,
    canonical: orbit::Canonical,
    // Report a bad header only after the candidate's source and mapping checks.
    imports: Result<Vec<&'a str>, &'static str>,
}

impl<'a> Target<'a> {
    fn parse(text: &'a str) -> Result<Self, Box<dyn Error>> {
        let (signature, unit, word) = find_declaration(text)?;
        Ok(Self {
            signature,
            unit,
            word,
            canonical: orbit::canonical(word),
            imports: imports_and_body(text).map(|(imports, _)| imports),
        })
    }
}

pub fn draft(
    repo: &Path,
    index: &mut Index,
    source_unit: u64,
    skeleton: &Path,
) -> Result<String, Box<dyn Error>> {
    let skeleton = fs::read_to_string(skeleton)?;
    let target = Target::parse(&skeleton)?;
    if source_unit == target.unit {
        return Err("source proof must be a different unit".into());
    }
    let record = index
        .matches(target.canonical.word)?
        .into_iter()
        .find(|record| record.unit == source_unit)
        .ok_or("source unit is not indexed as equivalent to this target")?;
    draft_record(repo, &index.revision, &target, record)
}

fn draft_record(
    repo: &Path,
    revision: &str,
    target: &Target<'_>,
    record: Record,
) -> Result<String, Box<dyn Error>> {
    let (signature, target_unit, target_word) = (target.signature, target.unit, target.word);
    let source_unit = record.unit;
    let mapping = orbit::mapping(orbit::canonical(record.word), target.canonical)
        .filter(|mapping| mapping.apply(record.word) == target_word)
        .ok_or("source mapping failed verification on the 64 input rows")?;
    if target_word >> 63 == 0 || record.word >> 63 == 0 {
        return Err("this transport template requires both tables to be true at all ones".into());
    }
    let source = source::read_proof(repo, revision, source_unit)?;
    let (_, actual_unit, actual_word) = find_declaration(&source)?;
    if (actual_unit, actual_word) != (source_unit, record.word) {
        return Err("indexed proof differs from its committed source; rebuild the index".into());
    }
    let target_imports = target.imports.as_ref().map_err(|&error| error)?;
    Transport {
        revision,
        source_unit,
        target_unit,
        copied_name: &format!("L_meta_{source_unit}"),
        source_word: u128::from(record.word),
        target_word: u128::from(target_word),
        perm: mapping.target_to_source,
        dual: mapping.dual,
    }
    .render(&source, target_imports, signature)
}

pub(crate) struct Transport<'a, const N: usize> {
    pub revision: &'a str,
    pub source_unit: u64,
    pub target_unit: u64,
    pub copied_name: &'a str,
    pub source_word: u128,
    pub target_word: u128,
    pub perm: [usize; N],
    pub dual: bool,
}

impl<const N: usize> Transport<'_, N> {
    pub(crate) fn render(
        self,
        source: &str,
        target_imports: &[&str],
        signature: &str,
    ) -> Result<String, Box<dyn Error>> {
        let Self {
            revision,
            source_unit,
            target_unit,
            copied_name,
            source_word,
            target_word,
            perm,
            dual,
        } = self;
        let limb_bits = 1usize << (N - 1);
        let mask = (1u128 << limb_bits) - 1;
        let mut inverse = [0; N];
        for (target, source) in perm.into_iter().enumerate() {
            inverse[source] = target;
        }
        let (mut imports, certificate) = imports_and_body(source)?;
        if imports.iter().any(|module| {
            !target_imports.contains(module)
                && *module != "Mathlib"
                && !module.starts_with("Mathlib.")
        }) {
            return Err("source proof needs imports absent from the target skeleton".into());
        }
        if !imports.contains(&"PEqualNP.Defs") {
            if !target_imports.contains(&"PEqualNP.Defs") {
                return Err("transport requires PEqualNP.Defs in the target skeleton".into());
            }
            imports.push("PEqualNP.Defs");
        }

        let aux = format!("PEqualNP.Outside.L_meta_{target_unit}_aux");
        let wrapper = format!("{aux}.Source");
        let transport = format!("{aux}.Transport");
        let render = |template: &str| {
            template
                .replace("@NAMESPACE@", &transport)
                .replace("@INPUTS@", &N.to_string())
                .replace("@LIMB_BITS@", &limb_bits.to_string())
                .replace("@TARGET_HIGH@", &(target_word >> limb_bits).to_string())
                .replace("@TARGET_LOW@", &(target_word & mask).to_string())
                .replace("@SOURCE_HIGH@", &(source_word >> limb_bits).to_string())
                .replace("@SOURCE_LOW@", &(source_word & mask).to_string())
                .replace("@TO_KNOWN@", &permutation_text(perm))
                .replace("@TO_THIS@", &permutation_text(inverse))
                .replace("@DUAL@", if dual { "true" } else { "false" })
        };

        let mut output = String::new();
        for module in imports {
            writeln!(output, "import {module}")?;
        }
        writeln!(
            output,
            "\n-- Source L-meta-{source_unit} at {} ({})\n\nnamespace {wrapper}\n",
            revision,
            source::path(source_unit)
        )?;
        let certificate = certificate.trim();
        let closing = format!("\n\nend {wrapper}\n\n");
        let suffix = format!(
        "\n{signature} := by\n  exact {transport}.transport {wrapper}.PEqualNP.Outside.{copied_name}\n"
    );
        let remaining_without_code = certificate.len() + closing.len() + suffix.len();
        let outer_size = output.len() + remaining_without_code;
        let template = if N == 7 && !dual {
            PERMUTATION_TEMPLATE
        } else {
            TEMPLATE
        };
        let mut code = render(template);
        if N == 6 && !dual && outer_size + code.len() > FILE_LIMIT {
            code = render(PERMUTATION_TEMPLATE);
        }
        if outer_size + code.len() > FILE_LIMIT {
            return Err("draft exceeds the 512 KiB file limit".into());
        }
        output.reserve_exact(remaining_without_code + code.len());
        output.push_str(certificate);
        output.push_str(&closing);
        output.push_str(&code);
        output.push_str(&suffix);
        Ok(output)
    }
}

/// Rank by actual emitted bytes. This is a size heuristic, not a runtime estimate.
pub fn smallest_draft(
    repo: &Path,
    index: &mut Index,
    skeleton: &Path,
) -> Result<String, Box<dyn Error>> {
    let text = fs::read_to_string(skeleton)?;
    let target = Target::parse(&text)?;
    let mut best: Option<(usize, u64, String)> = None;
    let mut failures = Vec::new();
    let mut first_by_unit = HashMap::new();
    for record in index.matches(target.canonical.word)? {
        if record.unit == target.unit {
            continue;
        }
        // Preserve the same first match as `draft` even for a pre-existing index
        // with repeated source units.
        let record = *first_by_unit.entry(record.unit).or_insert(record);
        match draft_record(repo, &index.revision, &target, record) {
            Ok(code) => {
                let rank = (code.len(), record.unit);
                if best
                    .as_ref()
                    .map_or(true, |(bytes, unit, _)| rank < (*bytes, *unit))
                {
                    best = Some((rank.0, rank.1, code));
                }
            }
            Err(error) => failures.push(format!("L-meta-{}: {error}", record.unit)),
        }
    }
    if let Some((_, _, code)) = best {
        Ok(code)
    } else if failures.is_empty() {
        Err("no different indexed source matches the target".into())
    } else {
        Err(format!(
            "no equivalent source could emit a draft: {}",
            failures.join("; ")
        )
        .into())
    }
}

/// The seven-input template has up to 39 decimal digits. Preserve Lean's
/// natural-number token value while meeting the decimal-literal limit.
/// Comments and quoted literals are preserved. When requested, also rename
/// the copied unit and its helper namespaces inside the certificate.
pub(crate) fn prepare_seven_text(
    text: &str,
    rename: Option<(u64, &str)>,
) -> Result<String, &'static str> {
    let mut output = String::with_capacity(text.len());
    let names = rename.map(|(source, target)| (format!("L_meta_{source}"), target));
    let mut copied = 0;
    let mut pos = 0;
    while pos < text.len() {
        let rest = &text[pos..];
        let ch = rest.chars().next().unwrap();
        if rest.starts_with("--") {
            pos += rest.find('\n').unwrap_or(rest.len());
            continue;
        }
        if rest.starts_with("/-") {
            pos = skip_block_comment(text, pos)?;
            continue;
        }
        if ch == '«' {
            pos += rest.find('»').ok_or("unterminated quoted identifier")? + '»'.len_utf8();
            continue;
        }
        if ch == '"' {
            pos = skip_string(text, pos, interpolation_prefix(text, pos))
                .ok_or("unterminated string")?;
            continue;
        }
        if ch == '\'' && starts_token(text, pos) {
            if let Some(len) = character_len(rest) {
                pos += len;
                continue;
            }
        }
        if matches!(ch, 'L' | 'M') && starts_token(text, pos) {
            if let Some((old, new)) = &names {
                let unit_name = |name: &str| {
                    rest.strip_prefix(name).is_some_and(|tail| {
                        tail.starts_with('_') || !tail.chars().next().is_some_and(is_ident_char)
                    })
                };
                if unit_name(new) {
                    return Err("source already mentions the target name");
                }
                if unit_name(old) {
                    output.push_str(&text[copied..pos]);
                    output.push_str(new);
                    pos += old.len();
                    copied = pos;
                    continue;
                }
            }
        }
        if ch.is_ascii_digit() {
            let len = rest.bytes().take_while(u8::is_ascii_digit).count();
            let end = pos + len;
            if len > 20
                && starts_token(text, pos)
                && !text[end..].chars().next().is_some_and(is_ident_char)
            {
                if text[..pos].ends_with('.') || text[end..].starts_with('.') {
                    return Err("unsupported long numeral adjacent to a decimal point");
                }
                output.push_str(&text[copied..pos]);
                output.push_str("0x");
                // Start with a short leading group; subsequent base-10^9 groups
                // fit in u64 even during multiplication of a full 32-bit limb.
                let mut limbs = vec![0u32];
                let mut digits = &text[pos..end];
                let mut group = (len - 1) % 9 + 1;
                while !digits.is_empty() {
                    let (head, tail) = digits.split_at(group);
                    let mut carry = u64::from(head.parse::<u32>().unwrap());
                    for limb in &mut limbs {
                        let v = u64::from(*limb) * 1_000_000_000 + carry;
                        *limb = v as u32;
                        carry = v >> 32;
                    }
                    if carry != 0 {
                        limbs.push(carry as u32);
                    }
                    digits = tail;
                    group = 9;
                }
                write!(output, "{:x}", limbs.pop().unwrap()).unwrap();
                for limb in limbs.iter().rev() {
                    write!(output, "{limb:08x}").unwrap();
                }
                copied = end;
            }
            pos = end;
        } else {
            pos += ch.len_utf8();
        }
    }
    output.push_str(&text[copied..]);
    Ok(output)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::index;
    use std::path::PathBuf;
    use std::process::Command;
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::time::{SystemTime, UNIX_EPOCH};

    static NEXT_ID: AtomicU64 = AtomicU64::new(0);

    struct TempDir(PathBuf);

    impl TempDir {
        fn new() -> Self {
            let now = SystemTime::now().duration_since(UNIX_EPOCH).unwrap();
            let nanos = now.as_nanos();
            let seq = NEXT_ID.fetch_add(1, Ordering::Relaxed);
            let pid = std::process::id();
            let name = format!("cfi-emit-{pid}-{nanos}-{seq}");
            let dir = std::env::temp_dir().join(name);
            fs::create_dir_all(&dir).unwrap();
            Self(dir)
        }
    }

    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn git(repo: &Path, args: &[&str]) {
        let out = Command::new("git")
            .arg("-C")
            .arg(repo)
            .args(["-c", "commit.gpgsign=false"])
            .args(args)
            .env("GIT_CONFIG_NOSYSTEM", "1")
            .env("GIT_CONFIG_GLOBAL", "/dev/null")
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{stderr}");
    }

    fn theorem_line(unit: u64, word: u64) -> String {
        let high = word >> 32;
        let low = word as u32;
        let row = "(∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)";
        let lit = format!("({high} * 2 ^ 32 + {low})");
        format!(
            "theorem PEqualNP.Outside.L_meta_{unit} : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit {lit} {row}) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit {lit} {row} := by"
        )
    }

    #[test]
    fn parses_wrapped_exact_target_signature() {
        let word = 0xfeeaece0eee0e8c0;
        let theorem = theorem_line(15999, word)
            .replacen(" : ", " :\n  ", 1)
            .replace(" := by", "\n  := by");
        let file = format!("import PEqualNP.Defs\n\n{theorem}\n  trivial\n");
        let (signature, unit, got) = find_declaration(&file).unwrap();
        assert_eq!(unit, 15999);
        assert_eq!(got, word);
        assert_eq!(signature, theorem.split_once(":=").unwrap().0.trim_end());
        assert!(find_declaration(&file.replace("Monotone2 C", "Monotone C")).is_err());
    }

    #[test]
    fn ignores_nested_comment_decoys_without_resolving_quoted_or_active_duplicates() {
        let word = 0xfeeaece0eee0e8c0;
        let theorem = theorem_line(15999, word).replacen(" : ", " :\n  ", 1);
        let decoy = theorem_line(15999, word ^ 1);
        let commented = format!("/- archive /- inner\n{decoy}\n-/ -/");
        let expected = find_declaration(&theorem).unwrap();
        for file in [
            format!("{commented}\n{theorem}"),
            format!("{theorem}\n{commented}"),
            format!("def marker := \"/-\"\n{theorem}"),
        ] {
            assert_eq!(find_declaration(&file).unwrap(), expected);
        }
        for file in [
            format!("{theorem}\n{decoy}"),
            format!("def archive := r#\"\"\n{decoy}\n\"#\n{theorem}"),
        ] {
            let err = find_declaration(&file).unwrap_err();
            assert_eq!(
                err.to_string(),
                "expected exactly one top-level table theorem"
            );
        }
    }

    #[test]
    fn rejects_a_sole_theorem_header_in_non_code() {
        let theorem = theorem_line(15999, 0xfeeaece0eee0e8c0);
        for file in [
            format!("/- outer /- inner\n{theorem}\n-/ -/"),
            format!("def archive : String := \"\n{theorem}\n\""),
            format!("def archive : String := r###\"\"##\n{theorem}\n\"###"),
            format!("def «archive\n{theorem}\n» : Bool := true"),
            format!(
                "def archive : Lean.MacroM (Lean.TSyntax `command) := `(command|\n{theorem}\n)"
            ),
        ] {
            let err = find_declaration(&file).unwrap_err();
            assert_eq!(err.to_string(), "missing top-level table theorem");
        }
    }

    #[test]
    fn accepts_a_theorem_after_closed_literals() {
        let theorem = theorem_line(15999, 0xfeeaece0eee0e8c0);
        let expected = find_declaration(&theorem).unwrap();
        for preceding in [
            "def marker : String := \"\\\"/-\"",
            "def marker : String := r###\"\"## /-\n\"###",
            "def marker : String := r\"\\\"",
            "def marker : Char := '\"'",
            "def «/-» : Bool := true",
            "def marker : String := s!\"/-\"",
            "def marker : String := s!\"{1}\"",
            "def marker : Lean.MessageData := m!\"{1}\"",
            "def marker : Std.Format := f!\"{1}\"",
            "def marker : Lean.MacroM (Lean.TSyntax `term) := `(term| 1)",
        ] {
            let file = format!("{preceding}\n{theorem}");
            assert_eq!(find_declaration(&file).unwrap(), expected);
        }
    }

    #[test]
    fn retains_a_sole_header_after_unclassified_quotation() {
        let theorem = theorem_line(15999, 0xfeeaece0eee0e8c0);
        let expected = find_declaration(&theorem).unwrap();
        for preceding in [
            "def marker : String := s!\"{\"inner\"}\"",
            "def marker : String := s! \"{\"inner\"}\"",
            "def marker : Lean.MacroM (Lean.TSyntax `term) := `(term| \"inner\")",
        ] {
            let file = format!("{preceding}\n{theorem}");
            assert_eq!(find_declaration(&file).unwrap(), expected);
        }
    }

    #[test]
    fn ordinary_strings_after_bang_names_do_not_interpolate() {
        let theorem = theorem_line(15999, 0xfeeaece0eee0e8c0);
        for name in ["keep!", "keeps!", "Fixture.s!"] {
            let file =
                format!("def {name} (s : String) := s\ndef archive := {name} \"{{\n{theorem}\n\"");
            let err = find_declaration(&file).unwrap_err();
            assert_eq!(err.to_string(), "missing top-level table theorem");
        }
        let name_literal = format!(
            "def keepNamed (_ : Lean.Name) (s : String) := s\ndef archive := keepNamed `s! \"{{\n{theorem}\n\""
        );
        let err = find_declaration(&name_literal).unwrap_err();
        assert_eq!(err.to_string(), "missing top-level table theorem");
    }

    #[test]
    fn parses_header_comments_whitespace_and_deduplicates_imports() {
        let sample = concat!(
            "/-! Module header\n  /- nested comment -/\n-/\n",
            "-- Leading line comment\n",
            "import\t  PEqualNP.Defs   -- trailing comment\n",
            "/- between imports -/\n",
            "import Mathlib.Data.Bool.Basic /- inline -/\n",
            "import PEqualNP.Defs\n\n",
            "/-- Docstring on helper -/\n",
            "def importHelper : Nat := 1\n",
        );
        let (imports, body) = imports_and_body(sample).unwrap();
        assert_eq!(imports, vec!["PEqualNP.Defs", "Mathlib.Data.Bool.Basic"]);
        let trimmed = body.trim_start();
        assert!(trimmed.starts_with("/-- Docstring on helper -/"));
        assert!(body.contains("def importHelper"));

        assert!(imports_and_body("/- unclosed\nimport PEqualNP.Defs\n").is_err());
        assert!(imports_and_body("import\n").is_err());
        assert!(imports_and_body("import Mathlib.\n").is_err());
        assert!(imports_and_body("import Mathlib.Foo;evil\n").is_err());
    }

    #[test]
    fn falls_back_only_for_oversize_permutation_drafts() {
        let tmp = TempDir::new();
        let repo = tmp.0.join("repo");
        let source_unit = 49373;
        let source_path = repo.join(source::path(source_unit));
        fs::create_dir_all(source_path.parent().unwrap()).unwrap();
        git(&repo, &["init", "-b", "main"]);
        git(&repo, &["config", "user.name", "Fixture"]);
        git(&repo, &["config", "user.email", "fixture@example.invalid"]);

        let source_word = 0xfee8_e8a8_ea88_e880;
        let permuted = (4_276_676_832_u64 << 32) | 4_171_294_848;
        let dual = (4_276_678_312_u64 << 32) | 3_941_132_416;
        let target = tmp.0.join("target.lean");
        let dual_target = tmp.0.join("dual.lean");
        let signature = theorem_line(999999, permuted);
        for (file, theorem) in [
            (&target, signature.as_str()),
            (&dual_target, &theorem_line(999998, dual)),
        ] {
            fs::write(file, format!("import PEqualNP.Defs\n{theorem}\n  sorry\n")).unwrap();
        }
        let index_path = tmp.0.join("index.cfi");
        let with_padding = |size: usize| {
            let comment = if size == 0 {
                String::new()
            } else {
                format!("\n--{}", "x".repeat(size - 3))
            };
            let theorem = theorem_line(source_unit, source_word);
            fs::write(
                &source_path,
                format!("import PEqualNP.Defs\n{theorem}\n  trivial{comment}\n"),
            )
            .unwrap();
            git(&repo, &["add", "."]);
            git(&repo, &["commit", "-m", "Set proof padding"]);
            let revision = source::resolve(&repo, "HEAD").unwrap();
            index::write(
                &index_path,
                &revision,
                &mut [Record::new(source_word, source_unit)],
            )
            .unwrap();
            Index::open(&index_path).unwrap()
        };

        let mut index = with_padding(0);
        let small = draft(&repo, &mut index, source_unit, &target).unwrap();
        assert!(small.contains("def useDual : Bool := false"));
        let limit_padding = FILE_LIMIT - small.len();
        let mut index = with_padding(limit_padding);
        let exact = draft(&repo, &mut index, source_unit, &target).unwrap();
        assert_eq!(exact.len(), FILE_LIMIT);
        assert!(exact.contains("def useDual : Bool := false"));

        let mut index = with_padding(limit_padding + 1);
        let fallback = draft(&repo, &mut index, source_unit, &target).unwrap();
        assert!(fallback.len() < FILE_LIMIT);
        assert!(fallback.contains("theorem swap_size"));
        assert!(fallback.contains("toKnownPerm : Fin 6 → Fin 6 := ![1, 2, 0, 3, 4, 5]"));
        assert!(fallback.contains("toThisPerm : Fin 6 → Fin 6 := ![2, 0, 1, 3, 4, 5]"));
        assert!(fallback.contains(&signature));
        assert_eq!(
            smallest_draft(&repo, &mut index, &target).unwrap(),
            fallback
        );

        let fallback_padding = limit_padding + 1 + FILE_LIMIT - fallback.len();
        let mut index = with_padding(fallback_padding);
        let exact = draft(&repo, &mut index, source_unit, &target).unwrap();
        assert_eq!(exact.len(), FILE_LIMIT);
        let dual_error = draft(&repo, &mut index, source_unit, &dual_target).unwrap_err();
        assert!(dual_error.to_string().contains("512 KiB"));

        let mut index = with_padding(fallback_padding + 1);
        let oversized = draft(&repo, &mut index, source_unit, &target).unwrap_err();
        assert!(oversized.to_string().contains("512 KiB"));
    }

    #[test]
    fn emits_verified_draft_and_enforces_guardrails() {
        let tmp = TempDir::new();
        let repo = tmp.0.join("repo");
        let outside = repo.join("lean/PEqualNP/Outside");
        fs::create_dir_all(&outside).unwrap();
        git(&repo, &["init", "-b", "main"]);
        git(&repo, &["config", "user.name", "Fixture"]);
        git(&repo, &["config", "user.email", "fixture@example.invalid"]);

        let src_word = 0xeee8_eaa0_eaa0_a080;
        let tgt_word = (4_276_808_426_u64 << 32) | 4_008_241_280;

        let thm_src = theorem_line(48184, src_word);
        let body_src = format!(
            "/-! Source header -/\nimport Mathlib.Data.List.Basic -- ok\n\n{thm_src}\n  trivial\n"
        );
        fs::write(outside.join("L_meta_48184.lean"), body_src).unwrap();

        let thm_10 = theorem_line(10, src_word);
        let body_10 = format!("import Forbidden.Custom\n{thm_10}\n  trivial\n");
        fs::write(outside.join("L_meta_10.lean"), body_10).unwrap();

        let thm_11 = theorem_line(11, src_word);
        let pad = "x".repeat(FILE_LIMIT);
        let body_11 = format!("import PEqualNP.Defs\n-- {pad}\n{thm_11}\n  trivial\n");
        fs::write(outside.join("L_meta_11.lean"), body_11).unwrap();

        let zero_word = 0_u64;
        let thm_12 = theorem_line(12, zero_word);
        let body_12 = format!("import PEqualNP.Defs\n{thm_12}\n  trivial\n");
        fs::write(outside.join("L_meta_12.lean"), body_12).unwrap();

        let thm_13 = theorem_line(13, tgt_word);
        let body_13 = format!("import PEqualNP.Defs\n{thm_13}\n  trivial\n");
        fs::write(outside.join("L_meta_13.lean"), body_13).unwrap();

        git(&repo, &["add", "."]);
        git(&repo, &["commit", "-m", "Fixture"]);

        let rev = source::resolve(&repo, "HEAD").unwrap();
        let mut records = source::scan_revision(&repo, &rev).unwrap();
        let idx_path = tmp.0.join("pnp.cfi");
        index::write(&idx_path, &rev, &mut records).unwrap();
        let mut idx = Index::open(&idx_path).unwrap();

        let skel = tmp.0.join("L_meta_92423.lean");
        let thm_tgt = theorem_line(92423, tgt_word);
        let skel_body = format!("-- Target skeleton\nimport PEqualNP.Defs\n\n{thm_tgt}\n  sorry\n");
        fs::write(&skel, skel_body).unwrap();

        let emitted = draft(&repo, &mut idx, 48184, &skel).unwrap();
        assert!(emitted.contains("import Mathlib.Data.List.Basic\nimport PEqualNP.Defs\n"));
        assert!(emitted.contains("namespace PEqualNP.Outside.L_meta_92423_aux.Source"));
        assert!(emitted.contains(concat!(
            "\n\nend PEqualNP.Outside.L_meta_92423_aux.Source\n\n",
            "namespace PEqualNP.Outside.L_meta_92423_aux.Transport",
        )));
        assert!(emitted.contains("def useDual : Bool := true"));
        let expected_exact = concat!(
            "exact PEqualNP.Outside.L_meta_92423_aux.Transport.transport ",
            "PEqualNP.Outside.L_meta_92423_aux.Source.PEqualNP.Outside.L_meta_48184",
        );
        assert!(emitted.contains(expected_exact));

        let wrapped = tmp.0.join("wrapped.lean");
        let wrapped_signature = thm_tgt
            .strip_suffix(" := by")
            .unwrap()
            .replacen(" : ", " :\n  ", 1);
        let wrapped_body =
            format!("import PEqualNP.Defs\n\n{wrapped_signature}\n  := by\n  sorry\n");
        fs::write(&wrapped, &wrapped_body).unwrap();
        let wrapped_draft = draft(&repo, &mut idx, 48184, &wrapped).unwrap();
        assert!(wrapped_draft.contains(&format!("\n{wrapped_signature} := by\n")));
        assert!(wrapped_draft.contains(expected_exact));

        fs::write(&wrapped, wrapped_body.replace("Monotone2 C", "Monotone C")).unwrap();
        let error = draft(&repo, &mut idx, 48184, &wrapped).unwrap_err();
        assert!(error
            .to_string()
            .contains("unsupported table theorem signature"));

        let same_skel = tmp.0.join("same.lean");
        let same_body = format!("import PEqualNP.Defs\n{thm_src}\n  sorry\n");
        fs::write(&same_skel, same_body).unwrap();
        let err_same = draft(&repo, &mut idx, 48184, &same_skel).unwrap_err();
        assert!(err_same.to_string().contains("different unit"));

        let err_missing = draft(&repo, &mut idx, 99999, &skel).unwrap_err();
        assert!(err_missing.to_string().contains("not indexed"));

        let err_imp = draft(&repo, &mut idx, 10, &skel).unwrap_err();
        assert!(err_imp.to_string().contains("imports absent"));

        let err_big = draft(&repo, &mut idx, 11, &skel).unwrap_err();
        assert!(err_big.to_string().contains("512 KiB"));

        let no_defs_skel = tmp.0.join("no_defs.lean");
        let no_defs_body = format!("import Mathlib.Tactic\n{thm_tgt}\n  sorry\n");
        fs::write(&no_defs_skel, no_defs_body).unwrap();
        let err_defs = draft(&repo, &mut idx, 48184, &no_defs_skel).unwrap_err();
        assert!(err_defs.to_string().contains("PEqualNP.Defs"));

        let zero_skel = tmp.0.join("zero.lean");
        let thm_99 = theorem_line(99, zero_word);
        let zero_body = format!("import PEqualNP.Defs\n{thm_99}\n  sorry\n");
        fs::write(&zero_skel, zero_body).unwrap();
        let err_zero = draft(&repo, &mut idx, 12, &zero_skel).unwrap_err();
        assert!(err_zero.to_string().contains("true at all ones"));

        let stale_path = tmp.0.join("stale.cfi");
        let mut stale_recs = [Record::new(tgt_word, 48184)];
        index::write(&stale_path, &rev, &mut stale_recs).unwrap();
        let mut stale_idx = Index::open(&stale_path).unwrap();
        let err_stale = draft(&repo, &mut stale_idx, 48184, &skel).unwrap_err();
        assert!(err_stale.to_string().contains("differs from its committed"));

        let repeated_path = tmp.0.join("repeated.cfi");
        let mut repeated = [Record::new(src_word, 13), Record::new(tgt_word, 13)];
        index::write(&repeated_path, &rev, &mut repeated).unwrap();
        let mut repeated_idx = Index::open(&repeated_path).unwrap();
        let err_repeated = smallest_draft(&repo, &mut repeated_idx, &skel).unwrap_err();
        assert!(err_repeated
            .to_string()
            .contains("differs from its committed"));
    }

    #[test]
    fn shared_leanlex_corpus_accept_reject() {
        let corpus = Path::new(env!("CARGO_MANIFEST_DIR")).join("../testdata/leanlex-corpus");
        let read = |name: &str| fs::read_to_string(corpus.join(name)).unwrap();

        let c1 = read("01-nested-comments.lean.txt");
        let (imports1, body1) = imports_and_body(&c1).unwrap();
        assert_eq!(imports1, vec!["Mathlib.Data.Nat.Basic"]);
        assert!(body1.starts_with("theorem _root_.Foo.bar"));

        let c2 = read("02-char-literals.lean.txt");
        let (imports2, _) = imports_and_body(&c2).unwrap();
        assert_eq!(imports2, vec!["PEqualNP.Defs"]);
        let thm2 = c2.find(source::THEOREM).unwrap();
        assert_eq!(
            uncommented_declaration(&c2, std::iter::once(thm2), true),
            Some(thm2)
        );

        let c3 = read("03-raw-and-interp-strings.lean.txt");
        let (imports3, _) = imports_and_body(&c3).unwrap();
        assert_eq!(imports3, vec!["PEqualNP.Defs"]);
        let hits3: Vec<usize> = c3.match_indices(source::THEOREM).map(|(i, _)| i).collect();
        assert_eq!(hits3.len(), 2);
        assert_eq!(
            uncommented_declaration(&c3, hits3.iter().copied(), true),
            Some(hits3[1])
        );

        let c4 = read("04-escaped-ident-import.lean.txt");
        let err4 = imports_and_body(&c4).unwrap_err();
        assert!(err4.contains("invalid or missing module name"));

        let c5 = read("05-unclosed-block-comment.lean.txt");
        let err5 = imports_and_body(&c5).unwrap_err();
        assert!(err5.contains("unclosed block comment"));

        let c6 = read("06-unclosed-string.lean.txt");
        let (imports6, _) = imports_and_body(&c6).unwrap();
        assert_eq!(imports6, vec!["PEqualNP.Defs"]);
        let thm6 = c6.find(source::THEOREM).unwrap();
        assert_eq!(
            uncommented_declaration(&c6, std::iter::once(thm6), true),
            None
        );
    }
}

#[cfg(test)]
mod seven_text_tests {
    use super::prepare_seven_text;

    #[test]
    fn preserves_naturals_names_and_opaque_lexemes() {
        let decimal = "340282366920938463463374607431768211456";
        let input = format!("-- L_meta_12 {decimal}\n/- {decimal} /- L_meta_12 -/ -/\n\"{decimal}\" «L_meta_12» L_meta_123 L_meta_12_aux L_meta_12\n0x12345678901234567890123456789 abc{decimal} {decimal} 18446744073709551615");
        let output = prepare_seven_text(&input, Some((12, "Mono7Source1_12"))).unwrap();
        assert!(output.contains(&format!(
            "-- L_meta_12 {decimal}\n/- {decimal} /- L_meta_12 -/ -/"
        )));
        assert!(output.contains(&format!(
            "\"{decimal}\" «L_meta_12» L_meta_123 Mono7Source1_12_aux Mono7Source1_12"
        )));
        assert!(output.contains(&format!("0x12345678901234567890123456789 abc{decimal} 0x100000000000000000000000000000000 18446744073709551615")));
        assert!(prepare_seven_text(
            "namespace Mono7Source1_12_aux",
            Some((12, "Mono7Source1_12"))
        )
        .is_err());
        assert!(prepare_seven_text(
            "-- Mono7Source1_12_aux\nL_meta_12",
            Some((12, "Mono7Source1_12"))
        )
        .is_ok());
        assert!(prepare_seven_text(&format!("{decimal}.5"), None).is_err());
    }
}
