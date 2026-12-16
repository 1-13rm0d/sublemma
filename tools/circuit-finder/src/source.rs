use crate::index::{self, Record};
use std::collections::{hash_map::Entry, BTreeMap, HashMap, HashSet};
use std::io::{self, BufRead, BufReader, Read, Write};
use std::path::Path;
use std::process::{Child, ChildStdout, Command, Output, Stdio};

pub const THEOREM: &str = "theorem PEqualNP.Outside.L_meta_";
const SCOPE: &str = ":(glob)lean/PEqualNP/Outside/L_meta_*.lean";
pub(crate) const PATH_PREFIX: &str = "lean/PEqualNP/Outside/L_meta_";
const ROW: &str = "(∑i:Fin6,ifxithen2^(i:ℕ)else0)";
const PREMISE: &str = "∀s:ℕ,PEqualNP.MetaComplexity.HasCircuitSize6(funx:Fin6→Bool=>Nat.testBit";
const CONCLUSION: &str = "s→∃C:PEqualNP.CircuitLowerBounds.Circuit,PEqualNP.MetaComplexity.Monotone2C∧C.size≤s∧∀x:Fin6→Bool,C.eval(List.ofFnx)=Nat.testBit";

pub fn path(unit: u64) -> String {
    format!("{PATH_PREFIX}{unit}.lean")
}

// The index is deliberately conservative. A different statement requires Lean or
// a separate parser, even when it happens to contain the same table numeral.
pub fn extract(declaration: &str, expected_unit: u64) -> Option<u64> {
    extract_into(declaration, expected_unit, &mut String::new())
}

fn extract_into(declaration: &str, expected_unit: u64, normalized: &mut String) -> Option<u64> {
    let (name, statement) = declaration.strip_prefix(THEOREM)?.split_once(':')?;
    if name.trim().parse::<u64>().ok()? != expected_unit {
        return None;
    }
    normalized.clear();
    normalized.extend(statement.chars().filter(|c| !c.is_whitespace()));
    let (statement, _) = normalized.split_once(":=")?;
    let statement = if statement.starts_with('(') {
        statement.strip_prefix('(')?.strip_suffix(')')?
    } else {
        statement
    };
    let (premise, conclusion) = statement.strip_prefix(PREMISE)?.split_once(CONCLUSION)?;
    let literal = premise.strip_suffix(')')?.strip_suffix(ROW)?;
    if literal != conclusion.strip_suffix(ROW)? {
        return None;
    }
    let (high, low) = literal
        .strip_prefix('(')?
        .strip_suffix(')')?
        .split_once("*2^32+")?;
    Some((u64::from(high.parse::<u32>().ok()?) << 32) | u64::from(low.parse::<u32>().ok()?))
}

fn git(repo: &Path, args: &[&str]) -> io::Result<Output> {
    git_command(repo).args(args).output()
}

fn git_command(repo: &Path) -> Command {
    let mut command = Command::new("git");
    command.arg("-C").arg(repo);
    // Git hooks can export paths for their own repository. Let Git discover
    // the explicitly requested checkout while preserving configuration.
    // A pinned commit still needs to name its original objects.
    command.arg("--no-replace-objects");
    for name in [
        "GIT_DIR",
        "GIT_COMMON_DIR",
        "GIT_WORK_TREE",
        "GIT_IMPLICIT_WORK_TREE",
        "GIT_INDEX_FILE",
        "GIT_OBJECT_DIRECTORY",
        "GIT_ALTERNATE_OBJECT_DIRECTORIES",
        "GIT_GRAFT_FILE",
        "GIT_SHALLOW_FILE",
        // Index and refresh supply their own pathspecs, including explicit glob magic.
        "GIT_LITERAL_PATHSPECS",
        "GIT_GLOB_PATHSPECS",
        "GIT_NOGLOB_PATHSPECS",
        "GIT_ICASE_PATHSPECS",
    ] {
        command.env_remove(name);
    }
    command
}

fn git_error(operation: &str, output: &Output) -> io::Error {
    io::Error::other(format!(
        "git {operation}: {}",
        String::from_utf8_lossy(&output.stderr).trim()
    ))
}

pub fn resolve(repo: &Path, reference: &str) -> io::Result<String> {
    let commit = format!("{reference}^{{commit}}");
    let resolved = git(
        repo,
        &["rev-parse", "--verify", "--end-of-options", &commit],
    )?;
    if !resolved.status.success() {
        return Err(git_error("rev-parse", &resolved));
    }
    let revision = String::from_utf8_lossy(&resolved.stdout).trim().to_owned();
    if !index::valid_revision(&revision) {
        return Err(io::Error::other("git returned an invalid revision"));
    }

    Ok(revision)
}

fn unit_from_path(file: &str) -> Option<u64> {
    file.strip_prefix(PATH_PREFIX)?
        .strip_suffix(".lean")?
        .parse()
        .ok()
}

fn grep_field<'a>(output: &mut &'a [u8], delimiter: u8) -> io::Result<&'a [u8]> {
    let end = output
        .iter()
        .position(|&byte| byte == delimiter)
        .ok_or_else(|| io::Error::other("git grep returned an incomplete match"))?;
    let (field, rest) = output.split_at(end);
    *output = &rest[1..];
    Ok(field)
}

fn wrapped_header(proof: &str, statement_line: usize, unit: u64) -> bool {
    let Some(header_index) = statement_line.checked_sub(2) else {
        return false;
    };
    let mut lines = proof.lines();
    let mut comment_depth = 0usize;
    for line in lines.by_ref().take(header_index) {
        let mut chars = line.chars().peekable();
        while let Some(first) = chars.next() {
            match (first, chars.peek(), comment_depth) {
                ('/', Some('-'), _) => {
                    chars.next();
                    comment_depth += 1;
                }
                ('-', Some('/'), 1..) => {
                    chars.next();
                    comment_depth -= 1;
                }
                ('-', Some('-'), 0) => break,
                // These forms can quote declaration-shaped text. Avoid
                // interpreting Lean quotation syntax in the wrapped fallback.
                ('"' | '«' | '`', _, 0) => return false,
                _ => {}
            }
        }
    }
    let expected = format!("{THEOREM}{unit}");
    comment_depth == 0
        && lines
            .next()
            .and_then(|header| header.strip_prefix(&expected))
            .is_some_and(|rest| rest.trim() == ":")
}

struct BlobBatch {
    child: Child,
    output: BufReader<ChildStdout>,
    data: Vec<u8>,
}

impl BlobBatch {
    fn start(repo: &Path) -> io::Result<Self> {
        let mut child = git_command(repo)
            .args(["cat-file", "--batch"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let output = BufReader::new(child.stdout.take().expect("piped Git stdout"));
        Ok(Self {
            child,
            output,
            data: Vec::new(),
        })
    }

    fn read(&mut self, location: &str) -> io::Result<&[u8]> {
        let input = self.child.stdin.as_mut().expect("piped Git stdin");
        writeln!(input, "{location}")?;
        let mut header = String::new();
        self.output.read_line(&mut header)?;
        let mut fields = header.split_ascii_whitespace();
        let size = match (fields.next(), fields.next(), fields.next(), fields.next()) {
            (Some(_), Some("blob"), Some(size), None) => size.parse::<usize>().ok(),
            _ => None,
        }
        .ok_or_else(|| io::Error::other(format!("invalid Git blob header for {location}")))?;
        self.data.resize(size, 0);
        self.output.read_exact(&mut self.data)?;
        let mut separator = [0];
        self.output.read_exact(&mut separator)?;
        if separator != *b"\n" {
            return Err(io::Error::other("invalid Git blob separator"));
        }
        Ok(&self.data)
    }

    fn finish(mut self) -> io::Result<()> {
        drop(self.child.stdin.take());
        let status = self.child.wait()?;
        if status.success() {
            Ok(())
        } else {
            Err(io::Error::other(format!("git cat-file failed: {status}")))
        }
    }
}

impl Drop for BlobBatch {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

fn inline_signature(line: &str) -> bool {
    line.strip_prefix(THEOREM)
        .and_then(|rest| rest.split_once(' '))
        .is_some_and(|(digits, _)| {
            !digits.is_empty() && digits.bytes().all(|byte| byte.is_ascii_digit())
        })
}

fn wrapped_signature(line: &str) -> bool {
    let text = line.trim_start_matches([' ', '\t']);
    text.len() != line.len()
        && text
            .strip_prefix('(')
            .map_or(text, |rest| rest.trim_start_matches([' ', '\t']))
            .starts_with('∀')
}

fn tail_after_signature_tokens(line: &str) -> Option<&str> {
    let (_, text) = line.split_once("HasCircuitSize")?;
    let (_, mut text) = text.split_once("Monotone2")?;
    // The old POSIX selector used an unescaped dot here under LC_ALL=C.
    // The exact Lean parser still checks the actual table expression.
    while let Some((_, rest)) = text.split_once("Nat") {
        if let Some(tail) = rest
            .get(1..)
            .and_then(|suffix| suffix.strip_prefix("testBit"))
        {
            return Some(tail);
        }
        text = rest;
    }
    None
}

fn invalid_grep_line() -> io::Error {
    io::Error::other("git grep returned an invalid line number")
}

fn grep_line_number(line: &[u8]) -> io::Result<usize> {
    std::str::from_utf8(line)
        .ok()
        .and_then(|line| line.parse().ok())
        .ok_or_else(invalid_grep_line)
}

#[derive(Clone, Copy)]
struct SignatureHit<'a> {
    unit: u64,
    word: u64,
    line: &'a [u8],
    inline: bool,
}

fn ambiguous_theorem(unit: u64) -> io::Error {
    io::Error::other(format!("ambiguous theorem for unit {unit}"))
}

fn active_word(repo: &Path, revision: &str, hits: &[SignatureHit<'_>]) -> io::Result<u64> {
    let unit = hits[0].unit;
    let proof = read_proof(repo, revision, unit)?;
    let line_offsets: Vec<_> = std::iter::once(0)
        .chain(proof.match_indices('\n').map(|(offset, _)| offset + 1))
        .collect();
    // Use only the header offsets that the index selector already admitted.
    let mut candidates = Vec::with_capacity(hits.len());
    for hit in hits {
        let header_line = grep_line_number(hit.line)?
            .checked_sub(if hit.inline { 1 } else { 2 })
            .and_then(|line| line_offsets.get(line))
            .ok_or_else(invalid_grep_line)?;
        candidates.push((*header_line, hit.word));
    }
    candidates.sort_unstable_by_key(|&(offset, _)| offset);
    let active = crate::emit::uncommented_declaration(
        &proof,
        candidates.iter().map(|&(offset, _)| offset),
        false,
    )
    .ok_or_else(|| ambiguous_theorem(unit))?;
    Ok(candidates
        .into_iter()
        .find(|&(offset, _)| offset == active)
        .expect("active header is an admitted Git grep hit")
        .1)
}

fn scan_paths(repo: &Path, revision: &str, paths: &[&str]) -> io::Result<Vec<Record>> {
    let mut args = vec![
        "grep",
        "--color=never",
        "--no-column",
        "--no-heading",
        "--no-break",
        "-n",
        "-z",
        "--text", // Ignore diff attributes when scanning Lean source.
        "-F",
        "-e",
        "Monotone2",
        revision,
        "--",
    ];
    args.extend_from_slice(paths);
    // Every supported signature contains this literal. Check exact layout
    // and parse the statement only on the matching lines.
    let results = git_command(repo).env("LC_ALL", "C").args(&args).output()?;
    if !matches!(results.status.code(), Some(0 | 1)) {
        return Err(git_error("grep", &results));
    }
    let mut entries = Vec::new();
    let mut seen = HashMap::new();
    let mut duplicates = BTreeMap::new();
    let mut batch = None;
    let mut normalized = String::new();
    let mut output = results.stdout.as_slice();
    while !output.is_empty() {
        // Git emits revision:path, line number, and matching text. NUL
        // separates the metadata fields even when the path includes a newline.
        let location = grep_field(&mut output, 0)?;
        let line = grep_field(&mut output, 0)?;
        let declaration = grep_field(&mut output, b'\n')?;
        // Text mode can return NUL bytes inside a newline-framed match.
        if declaration.contains(&0) {
            continue;
        }
        let Some((location, file)) = std::str::from_utf8(location)
            .ok()
            .and_then(|location| location.split_once(':').map(|(_, file)| (location, file)))
        else {
            continue;
        };
        let Some(unit) = unit_from_path(file) else {
            continue;
        };
        // Byte matching can also find malformed source text which would have
        // been skipped by Git under a UTF-8 locale.
        let Ok(declaration) = std::str::from_utf8(declaration) else {
            continue;
        };
        let Some(tail) = tail_after_signature_tokens(declaration) else {
            continue;
        };
        let inline = inline_signature(declaration);
        let word = if inline {
            extract_into(declaration, unit, &mut normalized)
        } else if let Some(word) = (wrapped_signature(declaration) && tail.contains(":="))
            .then(|| {
                extract_into(
                    &format!("{THEOREM}{unit} :{declaration}"),
                    unit,
                    &mut normalized,
                )
            })
            .flatten()
        {
            let line = grep_line_number(line)?;
            if batch.is_none() {
                batch = Some(BlobBatch::start(repo)?);
            }
            // Parsed units restrict locations to a numeric path, so a newline
            // is always an unambiguous separator for the batch requests.
            let proof = batch
                .as_mut()
                .expect("initialized Git batch")
                .read(location)?;
            std::str::from_utf8(proof)
                .is_ok_and(|proof| wrapped_header(proof, line, unit))
                .then_some(word)
        } else {
            None
        };
        if let Some(word) = word {
            if file != path(unit) {
                return Err(ambiguous_theorem(unit));
            }
            let hit = SignatureHit {
                unit,
                word,
                line,
                inline,
            };
            match seen.entry(unit) {
                Entry::Vacant(entry) => {
                    entry.insert(entries.len());
                    entries.push(hit);
                }
                Entry::Occupied(entry) => {
                    let primary = *entry.get();
                    duplicates
                        .entry(primary)
                        .or_insert_with(|| vec![entries[primary]])
                        .push(hit);
                }
            }
        }
    }
    if let Some(batch) = batch {
        batch.finish()?;
    }
    for (primary, hits) in duplicates {
        entries[primary].word = active_word(repo, revision, &hits)?;
    }
    Ok(entries
        .into_iter()
        .map(|hit| Record::new(hit.word, hit.unit))
        .collect())
}

pub fn scan_revision(repo: &Path, revision: &str) -> io::Result<Vec<Record>> {
    let entries = scan_paths(repo, revision, &[SCOPE])?;
    if entries.is_empty() {
        return Err(io::Error::other(
            "no supported six-input monotone proof statements found; check the repository and ref",
        ));
    }
    Ok(entries)
}

fn refresh_chunks<'a>(repo: &Path, files: &'a [&'a str]) -> Option<Vec<&'a [&'a str]>> {
    const MAX_PATHS_PER_CALL: usize = 512;
    const MAX_CALLS: usize = 4;
    const COMMAND_LINE_LIMIT: usize = 32_767;
    const FIXED_ARGUMENT_RESERVE: usize = 4096;
    if files.len() > MAX_PATHS_PER_CALL * MAX_CALLS {
        return None;
    }
    #[cfg(windows)]
    let repo_units = {
        use std::os::windows::ffi::OsStrExt;
        repo.as_os_str().encode_wide().count()
    };
    #[cfg(not(windows))]
    let repo_units = repo.as_os_str().len();
    // Allow for quoting the repository and reserve space for the executable,
    // Git options, ref, separators, and the terminating null on Windows.
    let budget = COMMAND_LINE_LIMIT
        .saturating_sub(FIXED_ARGUMENT_RESERVE)
        .saturating_sub(repo_units.saturating_mul(2));
    let mut remaining = files;
    let mut chunks = Vec::new();
    while !remaining.is_empty() {
        let mut unused = budget;
        let count = remaining
            .iter()
            .take(MAX_PATHS_PER_CALL)
            .take_while(|file| {
                // Numeric proof paths are ASCII and need no argument quoting.
                let Some(left) = unused.checked_sub(file.len() + 1) else {
                    return false;
                };
                unused = left;
                true
            })
            .count();
        if count == 0 || chunks.len() == MAX_CALLS {
            return None;
        }
        let (chunk, rest) = remaining.split_at(count);
        chunks.push(chunk);
        remaining = rest;
    }
    Some(chunks)
}

/// Diff two committed trees. Removed and replaced files must both evict their old records.
pub fn refresh(
    repo: &Path,
    revision: &str,
    previous: &mut index::Index,
) -> io::Result<(Vec<Record>, Option<usize>)> {
    let old_commit = format!("{}^{{commit}}", previous.revision);
    if !git(repo, &["cat-file", "-e", &old_commit])?
        .status
        .success()
    {
        return Ok((scan_revision(repo, revision)?, None));
    }
    let diff = git(
        repo,
        &[
            "diff",
            "--name-only",
            "--no-renames",
            "-z",
            &previous.revision,
            revision,
            "--",
            SCOPE,
        ],
    )?;
    if !diff.status.success() {
        return Err(git_error("diff", &diff));
    }
    let files: Vec<&str> = diff
        .stdout
        .split(|&byte| byte == 0)
        .filter_map(|file| std::str::from_utf8(file).ok())
        .filter(|file| unit_from_path(file).is_some())
        .collect();
    let Some(chunks) = refresh_chunks(repo, &files) else {
        return Ok((scan_revision(repo, revision)?, None));
    };
    // Noncanonical paths can contain ambiguous declarations, but only the
    // canonical path owns the record that refresh may evict.
    let affected: HashSet<u64> = files
        .iter()
        .filter_map(|&file| unit_from_path(file).filter(|&unit| file == path(unit)))
        .collect();
    let mut records = previous.records()?;
    records.retain(|record| !affected.contains(&record.unit));
    for chunk in chunks {
        records.extend(scan_paths(repo, revision, chunk)?);
    }
    if records.is_empty() {
        return Err(io::Error::other(
            "no supported six-input monotone proof statements found at the new revision",
        ));
    }
    Ok((records, Some(files.len())))
}

pub fn read_proof(repo: &Path, revision: &str, unit: u64) -> io::Result<String> {
    if !index::valid_revision(revision) {
        return Err(io::Error::other("invalid source revision"));
    }
    let object = format!("{revision}:{}", path(unit));
    let output = git(repo, &["show", &object])?;
    if !output.status.success() {
        return Err(git_error("show", &output));
    }
    String::from_utf8(output.stdout).map_err(|_| io::Error::other("source proof is not UTF-8"))
}

/// Visit committed Outside proofs matching a Git grep pattern, one blob at a
/// time. The callback still verifies the active theorem and its full signature.
pub(crate) fn visit_candidates(
    repo: &Path,
    revision: &str,
    marker: &str,
    mut visit: impl FnMut(u64, &str) -> io::Result<()>,
) -> io::Result<()> {
    if !index::valid_revision(revision) {
        return Err(io::Error::other("invalid source revision"));
    }
    let hits = git(
        repo,
        &[
            "grep",
            "--full-name",
            "--no-color",
            "--no-textconv",
            "--threads=2",
            "-a",
            "-l",
            "-z",
            "-E",
            "-e",
            marker,
            revision,
            "--",
            SCOPE,
        ],
    )?;
    if !matches!(hits.status.code(), Some(0 | 1)) {
        return Err(git_error("grep", &hits));
    }
    let mut batch = BlobBatch::start(repo)?;
    let mut output = hits.stdout.as_slice();
    while !output.is_empty() {
        let field = grep_field(&mut output, 0)?;
        let Some(location) = std::str::from_utf8(field).ok() else {
            continue;
        };
        let Some((rev, file)) = location.split_once(':') else {
            continue;
        };
        let Some(unit) = unit_from_path(file) else {
            continue;
        };
        if revision == rev && path(unit) == file {
            if let Ok(text) = std::str::from_utf8(batch.read(location)?) {
                visit(unit, text)?;
            }
        }
    }
    batch.finish()
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use std::path::PathBuf;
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
            let name = format!("cfi-src-{pid}-{nanos}-{seq}");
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

    fn run_git(repo: &Path, args: &[&str]) {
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

    fn theorem_file(unit: u64, high: u32, low: u32) -> String {
        let lit = format!("({high} * 2 ^ 32 + {low})");
        let row = "(∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)";
        format!(
            "{THEOREM}{unit} : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit {lit} {row}) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit {lit} {row} := by\n  trivial\n"
        )
    }

    #[test]
    fn refresh_chunks_bound_file_count_and_argument_units() {
        let repo = Path::new("repo with spaces");
        let short = "lean/PEqualNP/Outside/L_meta_12345.lean";
        let paths = vec![short; 2048];
        let chunks = refresh_chunks(repo, &paths).unwrap();
        assert_eq!(chunks.len(), 4);
        assert!(chunks.iter().all(|chunk| chunk.len() == 512));

        let excess = vec![short; 2049];
        assert!(refresh_chunks(repo, &excess).is_none());

        let long = format!("{PATH_PREFIX}{}.lean", "0".repeat(20_000));
        let paths = [long.as_str(), long.as_str()];
        let chunks = refresh_chunks(repo, &paths).unwrap();
        assert_eq!(chunks, [&paths[..1], &paths[1..]]);

        let too_large = format!("{PATH_PREFIX}{}.lean", "0".repeat(30_000));
        assert!(refresh_chunks(repo, &[too_large.as_str()]).is_none());
        let long_repo = "r".repeat(14_336);
        assert!(refresh_chunks(Path::new(&long_repo), &[short]).is_none());
    }

    #[test]
    fn indexes_only_the_exact_monotone_table_statement() {
        let literal = "(4276808928*2^32+4007717056)";
        let text =
            format!("{THEOREM}44406 : {PREMISE}{literal}{ROW}){CONCLUSION}{literal}{ROW} := by");
        let mut normalized = String::new();
        assert_eq!(
            extract_into(&text, 44406, &mut normalized),
            Some(0xfeeaece0eee0e8c0)
        );
        assert_eq!(extract(&text, 1), None);
        assert_eq!(
            extract_into(
                &text.replace("C.size≤s", "C.size<s"),
                44406,
                &mut normalized
            ),
            None
        );
        let alt_row = text.replace(ROW, "(∑i:Fin6,ifxithen2^(i:ℕ)else1)");
        assert_eq!(extract(&alt_row, 44406), None);
        let alt_n = text.replace("HasCircuitSize6", "HasCircuitSize5");
        assert_eq!(extract(&alt_n, 44406), None);
    }

    #[test]
    fn wrapped_headers_skip_quoted_preambles_and_require_canonical_names() {
        let header = format!("{THEOREM}7 :\n  ∀ x, True := by");
        let commented = format!(
            r#"/- /- " « ` -/ -/
{header}"#
        );
        assert!(wrapped_header(&commented, 3, 7));

        let raw = format!("def decoy : String := r#\"\"\n{header}\"#");
        assert!(!wrapped_header(&raw, 3, 7));
        let escaped = format!("def «decoy\n{header}\n» := true");
        assert!(!wrapped_header(&escaped, 3, 7));
        let quoted = format!("def decoy := `(command|\n{header})");
        assert!(!wrapped_header(&quoted, 3, 7));
        let char_literal = format!("def marker : Char := '\"'\n{header}");
        assert!(!wrapped_header(&char_literal, 3, 7));

        let malformed = header.replacen("L_meta_7", "L_meta_+7", 1);
        assert!(!wrapped_header(&malformed, 2, 7));
    }

    #[test]
    fn scans_committed_proofs_and_reads_exact_revision() {
        let tmp = TempDir::new();
        let repo = tmp.0.join("repo");
        let outside = repo.join("lean/PEqualNP/Outside");
        fs::create_dir_all(&outside).unwrap();
        run_git(&repo, &["init", "-b", "main"]);
        run_git(&repo, &["config", "user.name", "Fixture"]);
        run_git(&repo, &["config", "user.email", "fixture@example.invalid"]);

        let empty_err = resolve(&repo, "HEAD").unwrap_err();
        assert!(!empty_err.to_string().is_empty());

        fs::write(outside.join("L_meta_5.lean"), "-- no theorem\n").unwrap();
        fs::write(
            outside.join("L_meta_4.lean"),
            b"theorem PEqualNP.Outside.L_meta_4 : HasCircuitSize\xffMonotone2 Nat.testBit := by\n",
        )
        .unwrap();
        run_git(&repo, &["add", "."]);
        run_git(&repo, &["commit", "-m", "Unsupported only"]);
        let none_err = scan_revision(&repo, &resolve(&repo, "HEAD").unwrap())
            .unwrap_err()
            .to_string();
        assert!(none_err.contains("no supported"));

        let body7 = theorem_file(7, 4_276_808_928, 4_007_717_056);
        fs::write(outside.join("L_meta_7.lean"), &body7).unwrap();
        run_git(&repo, &["add", "."]);
        run_git(&repo, &["commit", "-m", "Add unit 7"]);

        let dirty = theorem_file(7, 4_276_808_928, 1);
        fs::write(outside.join("L_meta_7.lean"), dirty).unwrap();

        run_git(&repo, &["config", "grep.column", "true"]);
        let rev = resolve(&repo, "HEAD").unwrap();
        let records = scan_revision(&repo, &rev).unwrap();
        assert_eq!(records, vec![Record::new(0xfeea_ece0_eee0_e8c0, 7)]);
        let committed = read_proof(&repo, &rev, 7).unwrap();
        assert_eq!(committed, body7);
        assert!(read_proof(&repo, "bad-rev", 7).is_err());
        assert!(read_proof(&repo, &rev, 999).is_err());

        let wrapped = body7.replacen(" : ∀", " :\n  ∀", 1);
        let with_commented_decoy = format!("/- /- nested -/\n{wrapped}-/\n{wrapped}");
        fs::write(outside.join("L_meta_7.lean"), with_commented_decoy).unwrap();
        let decoy = theorem_file(6, 1, 0).replacen(" : ∀", " :\n  ∀", 1);
        let raw = format!("def decoy : String := r#\"\"\n{decoy}\"#\n");
        fs::write(outside.join("L_meta_6.lean"), raw).unwrap();
        let invalid = theorem_file(9, 1, 0).replacen(" : ∀", " :\n  ∀", 1);
        fs::write(
            outside.join("L_meta_9.lean"),
            [b"-- \xff\n".as_slice(), invalid.as_bytes()].concat(),
        )
        .unwrap();
        run_git(&repo, &["add", "."]);
        run_git(&repo, &["commit", "-m", "Wrap unit 7 statement"]);
        fs::write(outside.join("L_meta_7.lean"), "-- dirty working tree\n").unwrap();
        assert_eq!(
            scan_revision(&repo, &resolve(&repo, "HEAD").unwrap()).unwrap(),
            records
        );

        let dup = format!("{body7}{wrapped}");
        fs::write(outside.join("L_meta_7.lean"), dup).unwrap();
        run_git(&repo, &["add", "."]);
        run_git(&repo, &["commit", "-m", "Duplicate theorem"]);
        let dup_err = scan_revision(&repo, &resolve(&repo, "HEAD").unwrap())
            .unwrap_err()
            .to_string();
        assert!(dup_err.contains("ambiguous"));
    }
}
