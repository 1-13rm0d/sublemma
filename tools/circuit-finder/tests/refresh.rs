use std::ffi::OsStr;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicUsize, Ordering};

static NEXT_FIXTURE_ID: AtomicUsize = AtomicUsize::new(0);

fn allocate_fixture_root(parent: &Path, next_id: &AtomicUsize) -> PathBuf {
    let pid = std::process::id();
    loop {
        let id = next_id.fetch_add(1, Ordering::Relaxed);
        let root = parent.join(format!("circuit-finder-{pid}-{id}"));
        match fs::create_dir(&root) {
            Ok(()) => return root,
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(error) => panic!("could not reserve fixture directory {root:?}: {error}"),
        }
    }
}

struct Fixture {
    root: PathBuf,
    repo: PathBuf,
    outside: PathBuf,
    index: PathBuf,
}

impl Fixture {
    fn new() -> Self {
        Self::with_repo_name(OsStr::new("repo"))
    }

    fn with_repo_name(repo_name: &OsStr) -> Self {
        let root = allocate_fixture_root(&std::env::temp_dir(), &NEXT_FIXTURE_ID);
        let repo = root.join(repo_name);
        let outside = repo.join("lean/PEqualNP/Outside");
        fs::create_dir_all(&outside).unwrap();
        let index = root.join("incremental.cfi");
        let fixture = Self {
            root,
            repo,
            outside,
            index,
        };
        fixture.git(&["init", "-q", "-b", "main"]);
        fixture.git(&["config", "user.name", "Fixture"]);
        fixture.git(&["config", "user.email", "fixture@example.invalid"]);
        fixture
    }

    fn git(&self, args: &[&str]) {
        success(
            Command::new("git")
                .arg("-C")
                .arg(&self.repo)
                .args(["-c", "commit.gpgsign=false"])
                .args(args)
                .env("GIT_CONFIG_NOSYSTEM", "1")
                .env("GIT_CONFIG_GLOBAL", "/dev/null")
                .output()
                .unwrap(),
        );
    }

    fn commit(&self, message: &str) {
        self.git(&["add", "-A"]);
        self.git(&["commit", "-m", message]);
    }

    fn path(&self, unit: u32) -> PathBuf {
        self.outside.join(format!("L_meta_{unit}.lean"))
    }

    fn command(&self, command: &str, index: &Path, args: &[impl AsRef<OsStr>]) -> Command {
        let mut child = Command::new(env!("CARGO_BIN_EXE_circuit-finder"));
        child
            .arg(command)
            .arg(&self.repo)
            .arg(index)
            .args(args)
            .env("GIT_CONFIG_NOSYSTEM", "1")
            .env("GIT_CONFIG_GLOBAL", "/dev/null");
        child
    }

    fn run(&self, command: &str, index: &Path, args: &[impl AsRef<OsStr>]) -> Output {
        self.command(command, index, args).output().unwrap()
    }

    fn build_index(&self, revision: &str) {
        success(self.run("index", &self.index, &[revision]));
    }

    fn refresh_matches_rebuild(&self, revision: &str) -> String {
        let rebuilt = self.root.join("rebuilt.cfi");
        success(self.run("index", &rebuilt, &[revision]));
        let status = success(self.run("refresh", &self.index, &[revision]));
        assert_eq!(fs::read(&self.index).unwrap(), fs::read(&rebuilt).unwrap());
        status
    }
}

impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

#[test]
fn fixture_root_preserves_an_already_reserved_directory() {
    let parent = Fixture::new();
    let occupied = allocate_fixture_root(&parent.root, &AtomicUsize::new(0));
    let marker = occupied.join("owner");
    fs::write(&marker, "first fixture").unwrap();

    let allocated = allocate_fixture_root(&parent.root, &AtomicUsize::new(0));

    assert_ne!(allocated, occupied);
    assert!(allocated.is_dir());
    assert_eq!(fs::read_to_string(marker).unwrap(), "first fixture");
}

fn success(output: Output) -> String {
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap()
}

fn failure(output: Output, expected: &str) {
    assert_eq!(output.status.code(), Some(2));
    assert!(output.stdout.is_empty());
    let error = String::from_utf8(output.stderr).unwrap();
    assert!(error.contains(expected), "{error}");
}

fn proof(unit: u32, low: u32) -> String {
    proof_word(unit, (4_276_808_928_u64 << 32) | u64::from(low))
}

fn proof_word(unit: u32, word: u64) -> String {
    let high = word >> 32;
    let low = word as u32;
    let table = format!(
        "Nat.testBit ({high} * 2 ^ 32 + {low}) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)"
    );
    format!("theorem PEqualNP.Outside.L_meta_{unit} : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => {table}) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = {table} := by\n  trivial\n")
}

#[test]
fn index_and_refresh_ignore_diff_attributes_on_proofs() {
    let fixture = Fixture::new();
    fs::write(fixture.path(1), proof(1, 1)).unwrap();
    fs::write(fixture.path(2), proof(2, 2)).unwrap();
    fixture.commit("Baseline");
    fixture.build_index("HEAD");
    let baseline = fs::read(&fixture.index).unwrap();

    let rule = "lean/PEqualNP/Outside/L_meta_1.lean -diff\n";
    let info = fixture.repo.join(".git/info");
    fs::create_dir_all(&info).unwrap();
    let info_attributes = info.join("attributes");
    fs::write(&info_attributes, rule).unwrap();
    let local = fixture.root.join("local.cfi");
    success(fixture.run("index", &local, &["HEAD"]));
    assert_eq!(fs::read(local).unwrap(), baseline);
    fs::remove_file(info_attributes).unwrap();

    fs::write(fixture.repo.join(".gitattributes"), rule).unwrap();
    fixture.commit("Change diff display only");
    assert!(fixture
        .refresh_matches_rebuild("HEAD")
        .contains("(0 changed files)"));
}

#[test]
fn index_skips_nul_inside_a_match_and_keeps_following_records() {
    let fixture = Fixture::new();
    let malformed = proof(1, 1).replacen(" := by", " := by\0", 1);
    fs::write(fixture.path(1), malformed).unwrap();
    let clean = format!("-- unrelated \0\n{}", proof(2, 2));
    fs::write(fixture.path(2), clean).unwrap();
    fixture.commit("Malformed declaration and unrelated NUL");

    let result = success(fixture.run("index", &fixture.index, &["HEAD"]));
    assert!(result.starts_with("Indexed 1 proofs at "));
    let matches = success(
        Command::new(env!("CARGO_BIN_EXE_circuit-finder"))
            .arg("find")
            .arg(&fixture.index)
            .args(["4276808928", "2"])
            .output()
            .unwrap(),
    );
    assert!(matches.starts_with("L-meta-2\t"));
}

#[test]
fn replacement_refs_do_not_change_index_refresh_or_emitted_proof() {
    let fixture = Fixture::new();
    let header = "import PEqualNP.Defs\n";
    fs::write(fixture.path(1), format!("{header}{}", proof(1, 1))).unwrap();
    fixture.commit("Original commit");
    fixture.git(&["tag", "original"]);
    fixture.build_index("original");
    let original_index = fs::read(&fixture.index).unwrap();

    let target = fixture.root.join("target.lean");
    fs::write(&target, format!("{header}{}", proof(3, 1))).unwrap();
    let emit = || {
        fixture.run(
            "emit-lean",
            &fixture.index,
            &["1", target.to_str().unwrap()],
        )
    };
    let original_draft = success(emit());

    fs::write(fixture.path(1), format!("{header}{}", proof(1, 2))).unwrap();
    fs::write(fixture.path(2), format!("{header}{}", proof(2, 3))).unwrap();
    fixture.commit("Different commit");
    let latest = fixture.root.join("latest.cfi");
    success(fixture.run("index", &latest, &["HEAD"]));
    fixture.git(&["replace", "original", "HEAD"]);

    let rebuilt = fixture.root.join("rebuilt.cfi");
    success(fixture.run("index", &rebuilt, &["original"]));
    assert_eq!(fs::read(&rebuilt).unwrap(), original_index);
    assert_eq!(success(emit()), original_draft);

    success(fixture.run("refresh", &fixture.index, &["HEAD"]));
    assert_eq!(
        fs::read(&fixture.index).unwrap(),
        fs::read(&latest).unwrap()
    );
}

#[test]
fn index_preserves_raw_signature_token_boundaries() {
    let fixture = Fixture::new();
    for (unit, proof) in [
        (1, proof(1, 1)),
        (
            2,
            proof(2, 1)
                .replacen(" : ∀", " :\n\t( ∀", 1)
                .replacen(" := by", ") := by", 1),
        ),
        (3, proof(3, 1).replace("HasCircuitSize", "HasCir cuitSize")),
        (4, proof(4, 1).replace("Nat.testBit", "Nat. testBit")),
        (
            5,
            proof(5, 1)
                .replacen(" : ∀", " :\n  ∀", 1)
                .replace(" := by", " : = by"),
        ),
        (6, proof(6, 1).replacen(" : ∀", ": ∀", 1)),
        (
            7,
            proof(7, 1)
                .replace("Nat.testBit", "Nat. testBit")
                .replace(" := by", " := by -- NatXtestBit"),
        ),
    ] {
        fs::write(fixture.path(unit), proof).unwrap();
    }
    fixture.commit("Add exact and nonmatching signature layouts");
    let status = success(fixture.run("index", &fixture.index, &["HEAD"]));
    assert!(status.starts_with("Indexed 3 proofs"), "{status}");
}

#[test]
fn index_uses_the_requested_worktree_under_inherited_git_context() {
    let selected = Fixture::new();
    fs::write(selected.path(111), proof(111, 1)).unwrap();
    selected.commit("Selected proof");
    selected.build_index("HEAD");
    let linked = selected.root.join("linked");
    selected.git(&[
        "worktree",
        "add",
        "--detach",
        linked.to_str().unwrap(),
        "HEAD",
    ]);

    let foreign = Fixture::new();
    fs::write(foreign.path(222), proof(222, 1)).unwrap();
    foreign.commit("Foreign proof");
    let linked_index = selected.root.join("linked.cfi");
    let linked_command = || {
        let mut command = Command::new(env!("CARGO_BIN_EXE_circuit-finder"));
        command
            .arg("index")
            .arg(&linked)
            .arg(&linked_index)
            .arg("HEAD");
        command.env("GIT_CONFIG_NOSYSTEM", "1");
        command.env("GIT_CONFIG_GLOBAL", "/dev/null");
        command
    };

    let clean = success(linked_command().output().unwrap());
    let expected = fs::read(&selected.index).unwrap();
    assert_eq!(fs::read(&linked_index).unwrap(), expected);

    let foreign_git = foreign.repo.join(".git");
    for (name, path) in [
        ("GIT_DIR", foreign_git.clone()),
        ("GIT_COMMON_DIR", foreign_git.clone()),
        ("GIT_OBJECT_DIRECTORY", foreign_git.join("objects")),
    ] {
        fs::remove_file(&linked_index).unwrap();
        let output = linked_command().env(name, path).output().unwrap();
        assert!(
            output.status.success(),
            "{name}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(output.stdout, clean.as_bytes(), "{name}");
        assert_eq!(fs::read(&linked_index).unwrap(), expected, "{name}");
    }

    let output = linked_command()
        .env("GIT_CONFIG_COUNT", "1")
        .env("GIT_CONFIG_KEY_0", "grep.threads")
        .env("GIT_CONFIG_VALUE_0", "invalid")
        .output()
        .unwrap();
    failure(output, "grep.threads");
}

#[test]
fn refresh_selects_the_active_word_among_comment_decoys() {
    let fixture = Fixture::new();
    let active_word = 0xeee8_eaa0_eaa0_a080;
    let decoy_word = 0xfeea_ece0_eee0_e8c0;
    let proof = proof_word(1, active_word);
    fs::write(fixture.path(1), &proof).unwrap();
    fixture.commit("Active theorem");
    fixture.build_index("HEAD");

    let decoy = proof_word(1, decoy_word);
    fs::write(
        fixture.path(1),
        format!("/- nested /-\n{decoy}-/\n-/\n{proof}"),
    )
    .unwrap();
    fixture.commit("Add a commented theorem for another table");
    let status = fixture.refresh_matches_rebuild("HEAD");
    assert!(status.starts_with("Refreshed 1 proofs"), "{status}");

    let find = |word| {
        Command::new(env!("CARGO_BIN_EXE_circuit-finder"))
            .arg("find")
            .arg(&fixture.index)
            .arg(format!("{word:#x}"))
            .output()
            .unwrap()
    };
    assert!(success(find(active_word)).starts_with("L-meta-1\t"));
    let miss = find(decoy_word);
    assert_eq!(miss.status.code(), Some(1));
    assert!(miss.stdout.is_empty());
}

#[test]
fn refresh_evicts_removed_and_replaced_proofs_and_matches_full_rebuild() {
    let fixture = Fixture::new();
    for unit in 1..=3 {
        fs::write(fixture.path(unit), proof(unit, unit)).unwrap();
    }
    fixture.commit("Baseline");
    fixture.git(&["tag", "before"]);

    fs::remove_file(fixture.path(1)).unwrap();
    fs::write(fixture.path(2), proof(2, 123)).unwrap();
    fixture.git(&[
        "mv",
        "lean/PEqualNP/Outside/L_meta_3.lean",
        "lean/PEqualNP/Outside/L_meta_4.lean",
    ]);
    fs::write(fixture.path(4), proof(4, 234)).unwrap();
    fixture.commit("Remove, replace, and move proofs");
    fs::write(fixture.path(2), proof(2, 345)).unwrap(); // Ignore the dirty checkout.

    fixture.build_index("before");
    fixture.refresh_matches_rebuild("HEAD");
    fixture.refresh_matches_rebuild("before");
}

#[test]
fn index_and_refresh_use_their_own_git_pathspec_modes() {
    let fixture = Fixture::new();
    fs::write(fixture.path(1), proof(1, 1)).unwrap();
    fixture.commit("Baseline");
    fixture.build_index("HEAD");
    let old_index = fs::read(&fixture.index).unwrap();

    fs::remove_file(fixture.path(1)).unwrap();
    fs::write(fixture.path(2), proof(2, 2)).unwrap();
    fixture.commit("Replace proof");
    let rebuilt = fixture.root.join("rebuilt.cfi");
    success(fixture.run("index", &rebuilt, &["HEAD"]));
    let expected = fs::read(&rebuilt).unwrap();

    let pathspec_modes: &[&[(&str, &str)]] = &[
        &[("GIT_LITERAL_PATHSPECS", "1")],
        &[
            ("GIT_GLOB_PATHSPECS", "1"),
            ("GIT_NOGLOB_PATHSPECS", "1"),
            ("GIT_ICASE_PATHSPECS", "1"),
        ],
    ];
    for &env in pathspec_modes {
        fs::write(&fixture.index, &old_index).unwrap();
        let output = fixture
            .command("refresh", &fixture.index, &["HEAD"])
            .envs(env.iter().copied())
            .output()
            .unwrap();
        assert!(success(output).contains("(2 changed files)"), "{env:?}");
        assert_eq!(fs::read(&fixture.index).unwrap(), expected, "{env:?}");

        let output = fixture
            .command("index", &fixture.index, &["HEAD"])
            .envs(env.iter().copied())
            .output()
            .unwrap();
        success(output);
        assert_eq!(fs::read(&fixture.index).unwrap(), expected, "{env:?}");
    }
}

#[cfg(unix)]
#[test]
fn refresh_and_rebuild_ignore_unrelated_paths_with_non_utf8_names() {
    use std::os::unix::ffi::OsStrExt;

    let fixture = Fixture::new();
    fs::write(fixture.path(1), proof(1, 1)).unwrap();
    fixture.commit("Baseline");
    fixture.git(&["tag", "before"]);
    fixture.build_index("before");

    let unrelated = fixture
        .outside
        .join(OsStr::from_bytes(b"L_meta_note\xff.lean"));
    fs::write(&unrelated, "-- unrelated note").unwrap();
    fs::write(fixture.path(1), proof(1, 2)).unwrap();
    fixture.commit("Replace the proof and add an unrelated note");
    assert!(fixture
        .refresh_matches_rebuild("HEAD")
        .contains("(1 changed files)"));

    let unrelated = fixture
        .outside
        .join(OsStr::from_bytes(b"L_meta_1.lean\xff:\nnote.lean"));
    fs::write(&unrelated, proof(1, 99)).unwrap();
    fixture.commit("Add theorem text to an unrelated path");
    assert!(fixture
        .refresh_matches_rebuild("HEAD")
        .contains("(0 changed files)"));
    fixture.refresh_matches_rebuild("before");
}

#[cfg(unix)]
#[test]
fn commands_accept_non_utf8_paths_and_reject_non_utf8_text() {
    use std::os::unix::ffi::OsStrExt;

    let fixture = Fixture::with_repo_name(OsStr::from_bytes(b"repo-\xff"));
    let header = "import PEqualNP.Defs\n";
    fs::write(fixture.path(1), format!("{header}{}", proof(1, 1))).unwrap();
    fixture.commit("Baseline");
    let index = fixture.root.join(OsStr::from_bytes(b"index-\xff.cfi"));
    let target = fixture.root.join(OsStr::from_bytes(b"target-\xff.lean"));
    fs::write(&target, format!("{header}{}", proof(2, 1))).unwrap();

    assert!(success(fixture.run("index", &index, &["HEAD"])).starts_with("Indexed 1 proofs"));
    assert!(success(fixture.run("refresh", &index, &["HEAD"])).starts_with("Index already at "));
    let emit = |unit| fixture.run("emit-lean", &index, &[unit, target.as_os_str()]);
    assert!(success(emit(OsStr::new("1"))).contains("theorem PEqualNP.Outside.L_meta_2"));

    let find = |word: &OsStr| {
        Command::new(env!("CARGO_BIN_EXE_circuit-finder"))
            .arg("find")
            .arg(&index)
            .arg(word)
            .output()
            .unwrap()
    };
    assert!(success(find(OsStr::new("0xfeeaece000000001"))).starts_with("L-meta-1\t"));
    let miss = find(OsStr::new("0"));
    assert_eq!(miss.status.code(), Some(1));
    assert!(miss.stdout.is_empty() && miss.stderr.is_empty());

    let invalid = OsStr::from_bytes(b"\xff");
    failure(find(invalid), "table word must be valid UTF-8");
    failure(emit(invalid), "source unit must be valid UTF-8");
    failure(
        fixture.run("index", &index, &[invalid]),
        "Git ref must be valid UTF-8",
    );
}

#[test]
fn refresh_preserves_unit_when_leading_zero_path_changes() {
    check_noncanonical_path("01");
}

#[test]
fn refresh_preserves_unit_when_leading_plus_path_changes() {
    check_noncanonical_path("+1");
}

fn check_noncanonical_path(spelling: &str) {
    let fixture = Fixture::new();
    fs::write(fixture.path(1), proof(1, 1)).unwrap();
    fs::write(fixture.path(2), proof(2, 2)).unwrap();
    fixture.commit("Baseline");
    fixture.git(&["tag", "before"]);
    fixture.build_index("before");

    let alias = fixture.outside.join(format!("L_meta_{spelling}.lean"));
    fs::write(&alias, "-- unrelated text\n").unwrap();
    fixture.commit("Add noncanonical path");
    fixture.refresh_matches_rebuild("HEAD");

    fs::write(&alias, "-- different unrelated text\n").unwrap();
    fixture.commit("Edit noncanonical path");
    fixture.refresh_matches_rebuild("HEAD");
    fixture.refresh_matches_rebuild("before");

    fs::write(alias, proof(1, 1)).unwrap();
    fixture.commit("Add ambiguous theorem to noncanonical path");
    let before = fs::read(&fixture.index).unwrap();
    failure(
        fixture.run("refresh", &fixture.index, &["HEAD"]),
        "ambiguous theorem for unit 1",
    );
    failure(
        fixture.run("index", &fixture.root.join("bad.cfi"), &["HEAD"]),
        "ambiguous theorem for unit 1",
    );
    assert_eq!(fs::read(&fixture.index).unwrap(), before);
}

#[test]
fn refresh_batches_changed_proofs_and_keeps_the_index_on_late_ambiguity() {
    let fixture = Fixture::new();
    fs::write(fixture.path(1), proof(1, 1)).unwrap();
    fixture.commit("Baseline");
    fixture.build_index("HEAD");

    for unit in 2..=513 {
        fs::write(fixture.path(unit), "-- no supported theorem").unwrap();
    }
    fs::write(fixture.path(2), proof(2, 2)).unwrap();
    let last = proof(9999, 3);
    fs::write(fixture.path(9999), &last).unwrap();
    fixture.commit("Add proofs across two batches");
    let status = fixture.refresh_matches_rebuild("HEAD");
    assert!(status.contains("Refreshed 3 proofs"), "{status}");
    assert!(status.contains("(513 changed files)"), "{status}");

    for unit in 2..=513 {
        fs::write(fixture.path(unit), "-- updated unsupported file").unwrap();
    }
    fs::write(fixture.path(9999), format!("{last}{last}")).unwrap();
    fixture.commit("Add a real duplicate in the final batch");
    let before = fs::read(&fixture.index).unwrap();
    failure(
        fixture.run("refresh", &fixture.index, &["HEAD"]),
        "ambiguous theorem for unit 9999",
    );
    assert_eq!(fs::read(&fixture.index).unwrap(), before);
}

#[test]
fn refresh_handles_unchanged_missing_large_and_empty_revisions() {
    let fixture = Fixture::new();
    fs::write(fixture.path(1), proof(1, 1)).unwrap();
    fixture.commit("Baseline");
    fixture.build_index("HEAD");
    assert!(fixture
        .refresh_matches_rebuild("HEAD")
        .starts_with("Index already at "));

    fs::write(fixture.repo.join("README.md"), "unrelated").unwrap();
    fixture.commit("Unrelated changes");
    assert!(fixture
        .refresh_matches_rebuild("HEAD")
        .contains("(0 changed files)"));

    let other = Fixture::new();
    fs::write(other.path(1), proof(1, 2)).unwrap();
    other.commit("Independent history");
    other.build_index("HEAD");
    fs::copy(&other.index, &fixture.index).unwrap();
    assert!(fixture
        .refresh_matches_rebuild("HEAD")
        .starts_with("Rebuilt 1 proofs at "));

    for unit in 2..=2050 {
        fs::write(fixture.path(unit), "-- no supported theorem").unwrap();
    }
    fixture.commit("Change more paths than the incremental limit");
    assert!(fixture
        .refresh_matches_rebuild("HEAD")
        .starts_with("Rebuilt 1 proofs at "));

    fs::remove_file(fixture.path(1)).unwrap();
    fixture.commit("Remove last record");
    let before = fs::read(&fixture.index).unwrap();
    failure(
        fixture.run("refresh", &fixture.index, &["HEAD"]),
        "no supported six-input monotone proof statements",
    );
    assert_eq!(fs::read(&fixture.index).unwrap(), before);
}

#[test]
fn batch_lookup_orders_matches_and_preserves_completed_queries_on_errors() {
    let fixture = Fixture::new();
    let pair_word = 0xffff_fffe_fffe_feee;
    fs::write(fixture.path(3), proof_word(3, pair_word)).unwrap();
    fs::write(fixture.path(99), proof_word(99, 0xe800_0000_8000_0000)).unwrap();
    fixture.commit("Two circuit equivalents");
    fixture.build_index("HEAD");

    let finder = env!("CARGO_BIN_EXE_circuit-finder");
    let single = success(
        Command::new(finder)
            .arg("find")
            .arg(&fixture.index)
            .arg(pair_word.to_string())
            .output()
            .unwrap(),
    );
    let mut expected = "zero\tmiss\n".to_owned();
    for (row, unit) in single.lines().zip([3, 99]) {
        assert!(row.starts_with(&format!("L-meta-{unit}\t")));
        expected.push_str(&format!("pair\tmatch\t{row}\n"));
    }
    assert_eq!(single.lines().count(), 2);

    let batch = |input: &str| {
        let mut command = Command::new(finder)
            .arg("find-batch")
            .arg(&fixture.index)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        command
            .stdin
            .take()
            .unwrap()
            .write_all(input.as_bytes())
            .unwrap();
        command.wait_with_output().unwrap()
    };
    let input = "zero\t0\npair\t0XFFFFFFFE\t0xfffefeee";
    assert_eq!(success(batch(input)), expected);
    assert_eq!(success(batch("zero\t0\n")), "zero\tmiss\n");

    for (bad, diagnostic) in [
        ("bad\tnope", "query line 3: invalid digit"),
        ("pair\t0", "query line 3: expected a unique"),
    ] {
        let output = batch(&format!("{input}\n{bad}\nlate\t0\n"));
        assert_eq!(output.status.code(), Some(2));
        assert_eq!(output.stdout, expected.as_bytes());
        let error = String::from_utf8(output.stderr).unwrap();
        assert!(error.contains(diagnostic), "{error}");
    }
}

#[test]
fn smallest_ranks_drafts_and_skips_incompatible_candidates() {
    let fixture = Fixture::new();
    let target = fixture.root.join("target.lean");
    let target_path = target.to_str().unwrap();
    let header = "import PEqualNP.Defs\n";
    fs::write(&target, format!("{header}{}", proof(1, 1))).unwrap();
    fs::write(fixture.path(1), format!("{header}{}", proof(1, 1))).unwrap();
    fixture.commit("Only the target");
    fixture.build_index("HEAD");
    let emit = |source| fixture.run("emit-lean", &fixture.index, &[source, target_path]);
    failure(
        emit("smallest"),
        "no different indexed source matches the target",
    );

    fs::write(
        fixture.path(2),
        format!("{header}import Disallowed\n{}", proof(2, 1)),
    )
    .unwrap();
    fs::write(
        fixture.path(3),
        format!("{header}{}-- {}\n", proof(3, 1), "x".repeat(512 * 1024)),
    )
    .unwrap();
    fixture.commit("Incompatible alternatives");
    fixture.build_index("HEAD");
    let failed = emit("smallest");
    let error = String::from_utf8_lossy(&failed.stderr);
    assert!(
        error.contains("L-meta-2: source proof needs imports"),
        "{error}"
    );
    assert!(error.contains("L-meta-3: draft exceeds"), "{error}");
    failure(failed, "no equivalent source could emit a draft");

    for unit in [4, 5, 6] {
        let mut text = format!("{header}{}", proof(unit, 1));
        if unit == 4 {
            text.push_str("-- larger accepted source\n");
        }
        fs::write(fixture.path(unit), text).unwrap();
    }
    fixture.commit("Three compatible alternatives");
    fixture.build_index("HEAD");
    let (larger, first, second) = (success(emit("4")), success(emit("5")), success(emit("6")));
    assert!(larger.len() > first.len());
    assert_eq!(first.len(), second.len());
    assert_eq!(success(emit("smallest")), first);

    #[cfg(target_os = "linux")]
    {
        use std::io::Write;
        use std::process::Stdio;

        // The target is supplied once. Reopening it for a candidate reads EOF.
        let mut child = fixture
            .command(
                "emit-lean",
                &fixture.index,
                &["smallest", "/proc/self/fd/0"],
            )
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        let mut input = child.stdin.take().unwrap();
        input.write_all(&fs::read(&target).unwrap()).unwrap();
        drop(input);
        assert_eq!(success(child.wait_with_output().unwrap()), first);
    }
}

#[test]
fn mono7_indexes_exact_committed_statements_and_verifies_drafts() {
    const TABLE: &str = "312248720816390135721697938143453956232";
    const TARGET: &str = "340204474939200438428758136060601497728";
    fn theorem(unit: u32, word: &str) -> String {
        let row = "(∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)";
        format!("import PEqualNP.Defs\n\ntheorem PEqualNP.Outside.L_meta_{unit} :\n (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize\n 7 (fun x : Fin 7 → Bool => Nat.testBit {word} {row}) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit {word} {row}) := by\n  trivial\n")
    }
    let f = Fixture::new();
    let direct = theorem(121, TABLE);
    fs::write(f.path(121), &direct).unwrap();
    fs::write(
        f.path(4),
        format!("-- {}\n{}", "padding".repeat(80), theorem(4, TABLE)),
    )
    .unwrap();
    let oversize = theorem(5, TABLE).replace(
        "\n  trivial",
        &format!("\n  -- {}\n  trivial", "z".repeat(524288)),
    );
    fs::write(f.path(5), oversize).unwrap();
    fs::write(f.path(6), theorem(6, TABLE).replacen(TABLE, TARGET, 1)).unwrap();
    fs::write(
        f.path(7),
        theorem(7, TABLE).replace("Monotone2 C", "Monotone C"),
    )
    .unwrap();
    fs::write(f.path(8), theorem(8, TABLE).replace("Fin 7", "Fin7")).unwrap();
    fs::write(f.path(9), format!("/-\n{}\n-/\n", theorem(9, TABLE))).unwrap();
    let symmetric = theorem(10, "0xfefefee8fee8e880fee8e880e8808800").replace(
        "  trivial",
        &format!("  -- {}\n  trivial", "x".repeat(515000)),
    );
    fs::write(f.path(10), symmetric).unwrap();
    f.commit("Seven-input fixture");
    let pinned = Command::new("git")
        .arg("-C")
        .arg(&f.repo)
        .args(["rev-parse", "HEAD"])
        .output()
        .unwrap();
    let revision = success(pinned);
    fs::write(f.path(121), "uncommitted changes").unwrap();
    let run = |args: &[&OsStr]| {
        Command::new(env!("CARGO_BIN_EXE_circuit-finder"))
            .arg("mono7")
            .args(args)
            .env("GIT_DIR", f.root.join("wrong"))
            .env("GIT_LITERAL_PATHSPECS", "1")
            .output()
            .unwrap()
    };
    let repo = f.repo.as_os_str();
    let index = f.index.as_os_str();
    let indexed = success(run(&["index".as_ref(), repo, index, "HEAD".as_ref()]));
    assert!(indexed.contains("Indexed 4 "), "{indexed}");
    let listing = success(run(&["find".as_ref(), index, TARGET.as_ref()]));
    let hits: Vec<_> = listing
        .lines()
        .map(|line| line.split('\t').collect::<Vec<_>>())
        .collect();
    assert_eq!(
        hits.iter().map(|r| r[0]).collect::<Vec<_>>(),
        ["L-meta-121", "L-meta-4", "L-meta-5"]
    );
    assert_eq!(hits[0][1], revision.trim());
    assert_eq!(hits[0][4], "3,4,1,0,6,2,5");
    assert_eq!(hits[0][5], "true");
    assert_eq!(hits[0][6], direct.len().to_string());
    assert_eq!(hits[2][7], "source-over-limit");
    assert_eq!(
        run(&["find".as_ref(), index, "123".as_ref()]).status.code(),
        Some(1)
    );
    assert_eq!(
        run(&["find".as_ref(), index, "0x+1".as_ref()])
            .status
            .code(),
        Some(2)
    );
    let skel = f.root.join("target.lean");
    // A target unit that is a prefix of the pinned source name.
    fs::write(&skel, theorem(12, TARGET)).unwrap();
    let emit = |choice: &str| {
        run(&[
            "emit-lean".as_ref(),
            repo,
            index,
            choice.as_ref(),
            skel.as_os_str(),
        ])
    };
    let draft = success(emit("smallest"));
    // Imports remove the leading padding from source 4. Its shorter source
    // name then gives it the smallest complete certificate.
    assert_eq!(draft, success(emit("4")));
    assert!(success(emit("L-meta-121")).contains("-- Source L-meta-121 at "));
    assert!(draft.contains("def useDual : Bool := true"));
    assert!(draft.contains("![3, 4, 1, 0, 6, 2, 5]"));
    assert!(draft.contains("Nat.testBit 0xfff0ffa0f8f0f8a0ffa0ffa0f880f880 "));
    assert!(!draft.contains(TABLE) && !draft.contains(TARGET));
    assert!(!draft.contains("@INPUTS@") && !draft.contains("@LIMB_BITS@"));
    for invalid in ["+12", "0012"] {
        fs::write(
            &skel,
            theorem(12, TARGET).replace("L_meta_12", &format!("L_meta_{invalid}")),
        )
        .unwrap();
        assert_eq!(emit("121").status.code(), Some(2));
    }
    fs::write(&skel, theorem(12, TARGET)).unwrap();
    let large = emit("5");
    assert_eq!(large.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&large.stderr).contains("512 KiB"));
    fs::write(&skel, theorem(12, "0xffeefee8fee8e880fee8e880e8808080")).unwrap();
    let near_limit = success(emit("smallest"));
    assert!(near_limit.len() <= 512 * 1024);
    assert!(near_limit.contains("theorem swap_size"));
    assert!(!near_limit.contains("def useDual"));
    fs::write(
        &f.index,
        fs::read_to_string(&f.index)
            .unwrap()
            .lines()
            .take(3)
            .collect::<Vec<_>>()
            .join("\n"),
    )
    .unwrap();
    assert_eq!(
        run(&["find".as_ref(), index, TARGET.as_ref()])
            .status
            .code(),
        Some(2)
    );
}
