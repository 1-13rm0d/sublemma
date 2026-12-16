mod emit;
mod index;
mod orbit;
mod polarize;
mod seven;
mod source;

use std::collections::HashSet;
use std::env;
use std::error::Error;
use std::ffi::{OsStr, OsString};
use std::io::{self, Write};
use std::path::Path;
use std::process::ExitCode;

const HELP: &str = "Usage:
  circuit-finder mono7 index <proof-repo> <index-file> [git-ref]
  circuit-finder mono7 find <index-file> <u128-table>
  circuit-finder mono7 emit-lean <proof-repo> <index-file> <source-unit|smallest> <target-skeleton>
  circuit-finder index <proof-repo> <index-file> [git-ref]
  circuit-finder refresh <proof-repo> <index-file> [git-ref]
  circuit-finder find <index-file> <u64-table>
  circuit-finder find <index-file> <high-u32> <low-u32>
  circuit-finder find-batch <index-file>
  circuit-finder verify <index-file>
  circuit-finder emit-lean <proof-repo> <index-file> <source-unit|smallest> <target-skeleton>
  circuit-finder polarize [--exhaustive-limit N] [--expect-table U64] <signed-dag-file|->

Index committed, supported P vs NP proof statements from git-ref (default: upstream/main).
Tables take decimal or 0x-prefixed hexadecimal integers. The two-word form is high/low.
find prints TSV, including the verified target-to-source permutation and dual flag.
find-batch reads query IDs and table words as TSV from stdin and reports each result.
verify checks all index records for order, unique units, and canonical truth tables.
emit-lean writes a draft to stdout. Check the output with Lean in the target project.
Exit codes: 0 success, 1 no match from find or --expect-table mismatch, 2 error.";

fn text_arg<'a>(arg: &'a OsStr, name: &str) -> Result<&'a str, Box<dyn Error>> {
    arg.to_str()
        .ok_or_else(|| format!("{name} must be valid UTF-8").into())
}

fn git_reference(reference: Option<&OsString>) -> Result<&str, Box<dyn Error>> {
    reference.map_or(Ok("upstream/main"), |arg| text_arg(arg, "Git ref"))
}

fn number(arg: &OsStr) -> Result<u64, Box<dyn Error>> {
    let s = text_arg(arg, "table word")?;
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
        Ok(u64::from_str_radix(hex, 16)?)
    } else {
        Ok(s.parse()?)
    }
}

fn table<'a>(mut words: impl Iterator<Item = &'a OsStr>) -> Result<u64, Box<dyn Error>> {
    match (words.next(), words.next(), words.next()) {
        (Some(word), None, None) => number(word),
        (Some(high), Some(low), None) => {
            let high = u32::try_from(number(high)?)?;
            let low = u32::try_from(number(low)?)?;
            Ok((u64::from(high) << 32) | u64::from(low))
        }
        _ => Err("expected one table or two 32-bit words".into()),
    }
}

fn run(args: &[OsString], mut out: impl Write) -> Result<bool, Box<dyn Error>> {
    match args {
        [command, rest @ ..] if command == "mono7" => return seven::run(rest, out),
        [command, rest @ ..] if command == "polarize" => return polarize::run(rest, out),
        [flag] if flag == "-h" || flag == "--help" => writeln!(out, "{HELP}")?,
        [command, repo, file, refs @ ..] if command == "index" && refs.len() <= 1 => {
            let reference = git_reference(refs.first())?;
            let repo = Path::new(repo);
            let revision = source::resolve(repo, reference)?;
            let mut records = source::scan_revision(repo, &revision)?;
            index::write(Path::new(file), &revision, &mut records)?;
            writeln!(out, "Indexed {} proofs at {revision}", records.len())?;
        }
        [command, repo, file, refs @ ..] if command == "refresh" && refs.len() <= 1 => {
            let reference = git_reference(refs.first())?;
            let repo = Path::new(repo);
            let file = Path::new(file);
            let revision = source::resolve(repo, reference)?;
            let mut previous = index::Index::open(file)?;
            if revision == previous.revision {
                writeln!(out, "Index already at {revision}")?;
                return Ok(true);
            }
            let (mut records, changed) = source::refresh(repo, &revision, &mut previous)?;
            drop(previous);
            index::write(file, &revision, &mut records)?;
            if let Some(count) = changed {
                writeln!(
                    out,
                    "Refreshed {} proofs at {revision} ({count} changed files)",
                    records.len()
                )?;
            } else {
                writeln!(out, "Rebuilt {} proofs at {revision}", records.len())?;
            }
        }
        [command, file, words @ ..] if command == "find" => {
            let target = table(words.iter().map(OsString::as_os_str))?;
            let mut index = index::Index::open(Path::new(file))?;
            return write_matches(&mut index, target, "", out);
        }
        [command, file] if command == "find-batch" => {
            let mut index = index::Index::open(Path::new(file))?;
            find_batch(&mut index, io::stdin().lock(), &mut out)?;
        }
        [command, file] if command == "verify" => {
            let mut index = index::Index::open(Path::new(file))?;
            let count = index.verify()?;
            writeln!(out, "Verified {count} records at {}", index.revision)?;
        }
        [command, repo, file, source, skeleton] if command == "emit-lean" => {
            let repo = Path::new(repo);
            let skeleton = Path::new(skeleton);
            let mut index = index::Index::open(Path::new(file))?;
            let source = text_arg(source, "source unit")?;
            let draft = if source == "smallest" {
                emit::smallest_draft(repo, &mut index, skeleton)?
            } else {
                let unit = source.strip_prefix("L-meta-").unwrap_or(source).parse()?;
                emit::draft(repo, &mut index, unit, skeleton)?
            };
            write!(out, "{draft}")?;
        }
        _ => return Err(HELP.into()),
    }
    Ok(true)
}

fn main() -> ExitCode {
    let args: Vec<_> = env::args_os().skip(1).collect();
    match run(&args, io::stdout().lock()) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(error) => {
            eprintln!("circuit-finder: {error}");
            ExitCode::from(2)
        }
    }
}

fn write_matches(
    index: &mut index::Index,
    target: u64,
    prefix: &str,
    mut out: impl Write,
) -> Result<bool, Box<dyn Error>> {
    let canonical = orbit::canonical(target);
    let mut records = index.matches(canonical.word)?;
    if records.is_empty() {
        return Ok(false);
    }
    // Prefer the earliest numbered equivalent when displaying multiple sources.
    records.sort_unstable_by_key(|r| r.unit);
    let verified = records
        .into_iter()
        .map(|record| {
            let source = if record.word == target {
                canonical
            } else {
                orbit::canonical(record.word)
            };
            orbit::mapping(source, canonical)
                .filter(|mapping| mapping.apply(record.word) == target)
                .map(|mapping| (record, mapping))
                .ok_or("index match failed verification across all 64 inputs; rebuild it")
        })
        .collect::<Result<Vec<_>, _>>()?;
    for (record, mapping) in verified {
        let unit = record.unit;
        let [axis0, axis1, axis2, axis3, axis4, axis5] = mapping.target_to_source;
        writeln!(
            out,
            "{prefix}L-meta-{unit}\t{}\t{}{unit}.lean\t0x{:016x}\t{axis0},{axis1},{axis2},{axis3},{axis4},{axis5}\t{}",
            index.revision,
            source::PATH_PREFIX,
            record.word,
            mapping.dual
        )?;
    }
    Ok(true)
}

const CACHE_AFTER_QUERIES: usize = 256;

fn find_batch(
    index: &mut index::Index,
    mut input: impl io::BufRead,
    mut out: impl Write,
) -> Result<(), Box<dyn Error>> {
    let mut query_ids = HashSet::new();
    let mut line = String::new();
    for line_number in 1usize.. {
        line.clear();
        let with_line = |error: &dyn Error| format!("query line {line_number}: {error}");
        let read = input
            .read_line(&mut line)
            .map_err(|error| with_line(&error))?;
        if read == 0 {
            break;
        }
        let line = match line.strip_suffix('\n') {
            Some(text) => text.strip_suffix('\r').unwrap_or(text),
            None => line.as_str(),
        };
        let (id, words) = line.split_once('\t').ok_or_else(|| {
            format!(
                "query line {line_number}: expected a query ID and table words separated by tabs"
            )
        })?;
        if id.is_empty() || id.chars().any(char::is_control) || !query_ids.insert(id.to_owned()) {
            return Err(format!(
                "query line {line_number}: expected a unique, nonempty query ID without control characters"
            )
            .into());
        }
        let target =
            table(words.split('\t').map(OsStr::new)).map_err(|error| with_line(error.as_ref()))?;
        if query_ids.len() == CACHE_AFTER_QUERIES {
            index.cache_records_for_batch();
        }
        let found = write_matches(index, target, &format!("{id}\tmatch\t"), &mut out)
            .map_err(|error| with_line(error.as_ref()))?;
        if !found {
            writeln!(out, "{id}\tmiss").map_err(|error| with_line(&error))?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fmt::Write as _;
    use std::fs;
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
            let name = format!("cfi-cli-{pid}-{nanos}-{seq}");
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

    fn args(items: &[&str]) -> Vec<OsString> {
        items.iter().map(OsString::from).collect()
    }

    fn run_git(repo: &Path, git_args: &[&str]) {
        let out = Command::new("git")
            .arg("-C")
            .arg(repo)
            .args(["-c", "commit.gpgsign=false"])
            .args(git_args)
            .env("GIT_CONFIG_NOSYSTEM", "1")
            .env("GIT_CONFIG_GLOBAL", "/dev/null")
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{stderr}");
    }

    fn proof_text(unit: u64, word: u64) -> String {
        let high = word >> 32;
        let low = word as u32;
        let row = "(∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)";
        let lit = format!("({high} * 2 ^ 32 + {low})");
        format!(
            "import PEqualNP.Defs\ntheorem PEqualNP.Outside.L_meta_{unit} : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit {lit} {row}) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit {lit} {row} := by\n  trivial\n"
        )
    }

    #[test]
    fn batch_preserves_line_ending_and_partial_output_rules() {
        let tmp = TempDir::new();
        let path = tmp.0.join("index.cfi");
        let mut records = [index::Record::new(0xeee8_eaa0_eaa0_a080, 1)];
        index::write(&path, &"a".repeat(40), &mut records).unwrap();
        let mut index = index::Index::open(&path).unwrap();
        let mut output = Vec::new();

        find_batch(&mut index, &b"first\t0\r\nlast\t0"[..], &mut output).unwrap();
        assert_eq!(output, b"first\tmiss\nlast\tmiss\n");

        output.clear();
        let error = find_batch(&mut index, &b"first\t0\r\nlast\t0\r"[..], &mut output).unwrap_err();
        assert!(error.to_string().starts_with("query line 2:"));
        assert_eq!(output, b"first\tmiss\n");
    }

    #[test]
    fn batch_preserves_matches_and_misses_across_cache_activation() {
        let tmp = TempDir::new();
        let path = tmp.0.join("index.cfi");
        let revision = "a".repeat(40);
        let source = 0xeee8_eaa0_eaa0_a080;
        let transformed = (4_276_808_426_u64 << 32) | 4_008_241_280;
        let miss = 0;
        let mut records = [
            index::Record::new(source, 7),
            index::Record::new(transformed, 3),
        ];
        assert_eq!(records[0].key, records[1].key);
        index::write(&path, &revision, &mut records).unwrap();

        let words = [source, transformed, miss];
        let uncached_rows = words.map(|word| {
            let mut rows = Vec::new();
            let found = run(
                &args(&["find", path.to_str().unwrap(), &word.to_string()]),
                &mut rows,
            )
            .unwrap();
            assert_eq!(found, word != miss);
            let rows = String::from_utf8(rows).unwrap();
            if found {
                let mut lines = rows.lines();
                assert!(lines.next().unwrap().starts_with("L-meta-3\t"));
                assert!(lines.next().unwrap().starts_with("L-meta-7\t"));
                assert!(lines.next().is_none());
            }
            rows
        });

        for rotation in 0..words.len() {
            let mut input = String::new();
            let mut expected = String::new();
            for position in 1..=257 {
                let slot = if position < 255 {
                    2
                } else {
                    (position - 255 + rotation) % words.len()
                };
                let word = words[slot];
                writeln!(&mut input, "q-{position}\t{word}").unwrap();
                if word == miss {
                    writeln!(&mut expected, "q-{position}\tmiss").unwrap();
                } else {
                    for row in uncached_rows[slot].lines() {
                        writeln!(&mut expected, "q-{position}\tmatch\t{row}").unwrap();
                    }
                }
                if position >= 255 {
                    let mut index = index::Index::open(&path).unwrap();
                    let mut output = Vec::new();
                    find_batch(&mut index, input.as_bytes(), &mut output).unwrap();
                    assert_eq!(
                        output,
                        expected.as_bytes(),
                        "rotation {rotation}, query {position}"
                    );
                    assert_eq!(
                        index.has_cached_records(),
                        position >= 256,
                        "query {position}"
                    );
                }
            }
        }
    }

    #[test]
    fn dispatches_verify_and_reports_corrupt_records() {
        let tmp = TempDir::new();
        let index_file = tmp.0.join("proofs.cfi");
        let revision = "0123456789abcdef0123456789abcdef01234567";
        let record = index::Record::new(0, 11);
        index::write(&index_file, revision, &mut [record]).unwrap();

        let verify = args(&["verify", index_file.to_str().unwrap()]);
        let mut out = Vec::new();
        assert!(run(&verify, &mut out).unwrap());
        assert_eq!(
            String::from_utf8(out).unwrap(),
            format!("Verified 1 records at {revision}\n")
        );

        let corrupt = index::Record {
            key: record.key ^ 1,
            ..record
        };
        index::write(&index_file, revision, &mut [corrupt]).unwrap();
        let mut out = Vec::new();
        let error = run(&verify, &mut out).unwrap_err();
        assert!(error.to_string().contains("stored key differs"));
        assert!(out.is_empty());
    }

    #[test]
    fn parses_table_words_and_rejects_invalid_shapes() {
        assert_eq!(number(OsStr::new("42")).unwrap(), 42);
        assert_eq!(number(OsStr::new("0x2a")).unwrap(), 42);
        assert_eq!(number(OsStr::new("0X2A")).unwrap(), 42);
        assert!(number(OsStr::new("nope")).is_err());

        let pair = args(&["0xeee8eaa0", "0xeaa0a080"]);
        assert_eq!(
            table(pair.iter().map(OsString::as_os_str)).unwrap(),
            0xeee8_eaa0_eaa0_a080
        );
        let single = args(&["0xeee8eaa0eaa0a080"]);
        assert_eq!(
            table(single.iter().map(OsString::as_os_str)).unwrap(),
            0xeee8_eaa0_eaa0_a080
        );
        let overflow = args(&["0x100000000", "0"]);
        assert!(table(overflow.iter().map(OsString::as_os_str)).is_err());
        assert!(table(std::iter::empty()).is_err());
        let three = args(&["1", "2", "3"]);
        assert!(table(three.iter().map(OsString::as_os_str)).is_err());
    }

    #[test]
    fn rejects_corrupt_match_before_reporting_any_candidates() {
        let tmp = TempDir::new();
        let path = tmp.0.join("pnp.cfi");
        let table_word = 0xaaaa_aaaa_aaaa_aaaa;
        let valid = index::Record::new(table_word, 1);
        let corrupt = index::Record {
            key: valid.key,
            word: u64::MAX,
            unit: 2,
        };
        index::write(&path, &"a".repeat(40), &mut [valid, corrupt]).unwrap();
        let mut output = Vec::new();
        let result = run(
            &args(&["find", path.to_str().unwrap(), &table_word.to_string()]),
            &mut output,
        );
        assert!(result.unwrap_err().to_string().contains("rebuild it"));
        assert!(output.is_empty(), "partial match output: {output:?}");

        for prior_count in [1, CACHE_AFTER_QUERIES - 1] {
            let prior: String = (0..prior_count)
                .map(|i| format!("prior-{i}\t0\n"))
                .collect();
            let expected: String = (0..prior_count)
                .map(|i| format!("prior-{i}\tmiss\n"))
                .collect();
            let input = format!("{prior}broken\t{table_word}\nlater\t0\n");
            let mut index = index::Index::open(&path).unwrap();
            output.clear();
            let error = find_batch(&mut index, input.as_bytes(), &mut output).unwrap_err();
            assert!(
                error
                    .to_string()
                    .contains(&format!("query line {}:", prior_count + 1)),
                "{error}"
            );
            assert!(error.to_string().contains("rebuild it"), "{error}");
            assert_eq!(output, expected.as_bytes());
        }
    }

    #[test]
    fn dispatches_index_find_emit_and_help_commands() {
        let mut help_out = Vec::new();
        assert!(run(&args(&["--help"]), &mut help_out).unwrap());
        assert!(String::from_utf8(help_out).unwrap().contains("Usage:"));
        assert!(run(&args(&["unknown"]), Vec::new()).is_err());

        let tmp = TempDir::new();
        let repo = tmp.0.join("repo");
        let outside = repo.join("lean/PEqualNP/Outside");
        fs::create_dir_all(&outside).unwrap();
        run_git(&repo, &["init", "-b", "main"]);
        run_git(&repo, &["config", "user.name", "Fixture"]);
        run_git(&repo, &["config", "user.email", "fixture@example.invalid"]);

        let src_word = 0xeee8_eaa0_eaa0_a080;
        let tgt_word = (4_276_808_426_u64 << 32) | 4_008_241_280;
        let src_path = outside.join("L_meta_48184.lean");
        fs::write(src_path, proof_text(48184, src_word)).unwrap();
        run_git(&repo, &["add", "."]);
        run_git(&repo, &["commit", "-m", "Fixture"]);

        let idx = tmp.0.join("pnp.cfi");
        let repo_s = repo.to_str().unwrap();
        let idx_s = idx.to_str().unwrap();

        let mut idx_out = Vec::new();
        let idx_cmd = args(&["index", repo_s, idx_s, "HEAD"]);
        assert!(run(&idx_cmd, &mut idx_out).unwrap());
        let idx_msg = String::from_utf8(idx_out).unwrap();
        assert!(idx_msg.contains("Indexed 1 proofs"));

        let mut hit_out = Vec::new();
        let find_cmd = args(&["find", idx_s, "4276808426", "4008241280"]);
        assert!(run(&find_cmd, &mut hit_out).unwrap());
        let tsv = String::from_utf8(hit_out).unwrap();
        let cols: Vec<&str> = tsv.trim().split('\t').collect();
        assert_eq!(cols.len(), 6);
        assert_eq!(cols[0], "L-meta-48184");
        assert_eq!(cols[5], "true");

        let mut exact_out = Vec::new();
        let exact_cmd = args(&["find", idx_s, &src_word.to_string()]);
        assert!(run(&exact_cmd, &mut exact_out).unwrap());
        assert!(String::from_utf8(exact_out)
            .unwrap()
            .ends_with("\t0,1,2,3,4,5\tfalse\n"));

        let mut miss_out = Vec::new();
        let miss_cmd = args(&["find", idx_s, "0"]);
        assert!(!run(&miss_cmd, &mut miss_out).unwrap());
        assert!(miss_out.is_empty());

        let skel = tmp.0.join("L_meta_92423.lean");
        fs::write(&skel, proof_text(92423, tgt_word)).unwrap();
        let skel_s = skel.to_str().unwrap();
        let mut emit_out = Vec::new();
        let emit_cmd = args(&["emit-lean", repo_s, idx_s, "L-meta-48184", skel_s]);
        assert!(run(&emit_cmd, &mut emit_out).unwrap());
        let draft_txt = String::from_utf8(emit_out).unwrap();
        assert!(draft_txt.contains("theorem PEqualNP.Outside.L_meta_92423"));
    }
}
