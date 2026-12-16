use crate::orbit;
use std::collections::HashSet;
use std::fs::{self, File, OpenOptions};
use std::io::{self, BufReader, BufWriter, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

const MAGIC_V1: &[u8; 8] = b"CFIND001";
const MAGIC: &[u8; 8] = b"CFIND002";
const REV_BYTES: usize = 64;
const V1_HEADER_BYTES: u64 = (MAGIC_V1.len() + REV_BYTES) as u64;
const HEADER_BYTES: u64 = V1_HEADER_BYTES + 8;
const RECORD_BYTES: u64 = 24;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Record {
    pub key: u64,
    pub word: u64,
    pub unit: u64,
}

impl Record {
    pub fn new(word: u64, unit: u64) -> Self {
        Self {
            key: orbit::canonical(word).word,
            word,
            unit,
        }
    }
}

fn invalid(message: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message)
}

fn read_record(mut input: impl Read) -> io::Result<Record> {
    let mut bytes = [0; RECORD_BYTES as usize];
    input.read_exact(&mut bytes)?;
    Ok(decode_record(bytes))
}

fn decode_record(bytes: [u8; RECORD_BYTES as usize]) -> Record {
    let field = |offset| u64::from_le_bytes(bytes[offset..offset + 8].try_into().unwrap());
    Record {
        key: field(0),
        word: field(8),
        unit: field(16),
    }
}

pub fn valid_revision(revision: &str) -> bool {
    matches!(revision.len(), 40 | 64) && revision.bytes().all(|b| b.is_ascii_hexdigit())
}

fn create_staging_file(path: &Path, next_id: &AtomicU64) -> io::Result<(PathBuf, File)> {
    let name = path.file_name().ok_or_else(|| {
        io::Error::new(io::ErrorKind::InvalidInput, "index path needs a file name")
    })?;
    // A Windows filename can alias another name after trimming these characters.
    let destination = name
        .to_str()
        .map(|name| name.trim_start_matches(' ').trim_end_matches([' ', '.']));
    let pid = std::process::id();
    loop {
        let id = next_id.fetch_add(1, Ordering::Relaxed);
        let staging_name = format!(".circuit-finder-{pid}-{id}.tmp");
        if destination.is_some_and(|name| name.eq_ignore_ascii_case(&staging_name)) {
            continue;
        }
        let staging = path.with_file_name(staging_name);
        match OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&staging)
        {
            Ok(file) => return Ok((staging, file)),
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(error) => return Err(error),
        }
    }
}

pub(crate) fn write_atomically(
    path: &Path,
    write_data: impl FnOnce(&mut BufWriter<File>) -> io::Result<()>,
) -> io::Result<()> {
    static NEXT_ID: AtomicU64 = AtomicU64::new(0);
    let (staging, file) = create_staging_file(path, &NEXT_ID)?;
    let result = (|| {
        let mut output = BufWriter::new(file);
        write_data(&mut output)?;
        output.into_inner()?.sync_all()?;
        fs::rename(&staging, path)
    })();
    if result.is_err() {
        let _ = fs::remove_file(staging);
    }
    result
}

pub fn write(path: &Path, revision: &str, records: &mut [Record]) -> io::Result<()> {
    if !valid_revision(revision) {
        return Err(invalid("invalid Git revision"));
    }
    if records.is_empty() {
        return Err(invalid("cannot write an empty circuit index"));
    }
    records.sort_unstable();
    write_atomically(path, |out| {
        let mut rev = [0; REV_BYTES];
        rev[..revision.len()].copy_from_slice(revision.as_bytes());
        out.write_all(MAGIC)?;
        out.write_all(&rev)?;
        out.write_all(&(records.len() as u64).to_le_bytes())?;
        for record in records {
            for field in [record.key, record.word, record.unit] {
                out.write_all(&field.to_le_bytes())?;
            }
        }
        Ok(())
    })
}

pub struct Index {
    file: File,
    header_bytes: u64,
    count: u64,
    cached_records: Option<Vec<Record>>,
    pub revision: String,
}

impl Index {
    pub fn open(path: &Path) -> io::Result<Self> {
        let mut file = File::open(path)?;
        let mut magic = [0; MAGIC.len()];
        let mut rev = [0; REV_BYTES];
        file.read_exact(&mut magic)?;
        file.read_exact(&mut rev)?;
        let (header_bytes, expected_count) = match &magic {
            MAGIC_V1 => (V1_HEADER_BYTES, None),
            MAGIC => {
                let mut count = [0; 8];
                file.read_exact(&mut count)?;
                (HEADER_BYTES, Some(u64::from_le_bytes(count)))
            }
            _ => return Err(invalid("unknown circuit index format; rebuild it")),
        };
        let revision = std::str::from_utf8(&rev)
            .map_err(|_| invalid("invalid Git revision in index"))?
            .trim_end_matches('\0');
        if !valid_revision(revision) {
            return Err(invalid("invalid Git revision in index"));
        }
        let bad_header = "incomplete circuit index header; rebuild it";
        let size = file
            .metadata()?
            .len()
            .checked_sub(header_bytes)
            .ok_or_else(|| invalid(bad_header))?;
        if size == 0 {
            return Err(invalid("circuit index has no records. Rebuild it."));
        }
        if size % RECORD_BYTES != 0 {
            return Err(invalid("incomplete circuit index record; rebuild it"));
        }
        let count = size / RECORD_BYTES;
        if expected_count.is_some_and(|expected| expected != count) {
            return Err(invalid(
                "circuit index record count differs from the header; rebuild it",
            ));
        }
        Ok(Self {
            file,
            header_bytes,
            count,
            revision: revision.to_owned(),
            cached_records: None,
        })
    }

    fn record_at(&mut self, position: u64) -> io::Result<Record> {
        let offset = self.header_bytes + position * RECORD_BYTES;
        #[cfg(unix)]
        {
            use std::os::unix::fs::FileExt;

            // The binary search can read each probe without a separate seek.
            let mut bytes = [0; RECORD_BYTES as usize];
            self.file.read_exact_at(&mut bytes, offset)?;
            Ok(decode_record(bytes))
        }
        #[cfg(not(unix))]
        {
            self.file.seek(SeekFrom::Start(offset))?;
            read_record(&mut self.file)
        }
    }

    fn records_reader(&mut self) -> io::Result<BufReader<&mut File>> {
        self.file.seek(SeekFrom::Start(self.header_bytes))?;
        Ok(BufReader::new(&mut self.file))
    }

    pub fn records(&mut self) -> io::Result<Vec<Record>> {
        let count = self.count;
        let mut input = self.records_reader()?;
        (0..count).map(|_| read_record(&mut input)).collect()
    }

    pub fn cache_records_for_batch(&mut self) {
        const CACHE_BYTE_LIMIT: u64 = 1024 * 1024;
        if self.count <= CACHE_BYTE_LIMIT / RECORD_BYTES {
            // Only requested probes determine the lookup result if preloading fails.
            self.cached_records = self.records().ok();
        }
    }

    #[cfg(test)]
    pub(super) fn has_cached_records(&self) -> bool {
        self.cached_records.is_some()
    }

    fn probe(&mut self, position: u64) -> io::Result<Record> {
        if let Some(records) = &self.cached_records {
            return Ok(records[position as usize]);
        }
        self.record_at(position)
    }

    pub fn matches(&mut self, key: u64) -> io::Result<Vec<Record>> {
        let (mut lo, mut hi) = (0, self.count);
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if self.probe(mid)?.key < key {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        let mut matches = Vec::new();
        while lo < self.count {
            let record = self.probe(lo)?;
            if record.key != key {
                break;
            }
            matches.push(record);
            lo += 1;
        }
        Ok(matches)
    }

    pub fn verify(&mut self) -> io::Result<usize> {
        let count =
            usize::try_from(self.count).map_err(|_| invalid("circuit index is too large"))?;
        let mut records = self.records_reader()?;
        let mut seen_units = HashSet::with_capacity(count);
        let mut previous = None;
        let mut previous_key = None;
        for position in 0..count {
            let record = read_record(&mut records)?;
            let corrupt = |reason| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!(
                        "index record {} (L-meta-{}): {reason}; rebuild it",
                        position + 1,
                        record.unit
                    ),
                )
            };
            if previous.is_some_and(|prior| prior > record) {
                return Err(corrupt("records out of order"));
            }
            if !seen_units.insert(record.unit) {
                return Err(corrupt("duplicate unit"));
            }
            let canonical = orbit::canonical(record.word);
            if canonical.word != record.key {
                return Err(corrupt("stored key differs from canonical truth table"));
            }
            // Sorted records with the same key share its canonicalization.
            // When the input word is itself the key, that work is already done.
            let key_canonical = match previous_key {
                Some((key, result)) if key == record.key => result,
                _ if record.word == record.key => canonical,
                _ => orbit::canonical(record.key),
            };
            if !orbit::mapping(canonical, key_canonical)
                .is_some_and(|mapping| mapping.apply(record.word) == record.key)
            {
                return Err(corrupt("canonical mapping failed verification"));
            }
            previous = Some(record);
            previous_key = Some((record.key, key_canonical));
        }
        Ok(count)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::ErrorKind;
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
            let name = format!("cfi-index-{pid}-{nanos}-{seq}");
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

    #[test]
    fn validates_sha1_and_sha256_revisions() {
        let sha1 = "0123456789abcdef0123456789ABCDEF01234567";
        let sha256 = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
        assert!(valid_revision(sha1));
        assert!(valid_revision(sha256));
        assert!(!valid_revision("short"));
        assert!(!valid_revision(&"a".repeat(39)));
        assert!(!valid_revision(&"a".repeat(41)));
        let non_hex = format!("{}g", "a".repeat(39));
        assert!(!valid_revision(&non_hex));
    }

    #[test]
    fn stale_staging_file_does_not_block_indexes_sharing_a_stem() {
        let tmp = TempDir::new();
        let first = tmp.0.join("proofs.cfi");
        let second = tmp.0.join("proofs.preview");
        let stale = first.with_extension(format!("{}.tmp", std::process::id()));
        assert_eq!(
            stale,
            second.with_extension(format!("{}.tmp", std::process::id()))
        );
        fs::write(&stale, b"interrupted write").unwrap();

        let rev = "0123456789abcdef0123456789ABCDEF01234567";
        let old = Record::new(0, 1);
        let new = Record::new(0xaaaa_aaaa_aaaa_aaaa, 2);
        fs::write(&first, b"old index").unwrap();
        let first_result = write(&first, rev, &mut [new]);
        let second_result = write(&second, rev, &mut [old]);
        assert!(
            first_result.is_ok() && second_result.is_ok(),
            "{first_result:?}, {second_result:?}"
        );
        assert_eq!(fs::read(&stale).unwrap(), b"interrupted write");
        assert_eq!(Index::open(&first).unwrap().records().unwrap(), vec![new]);
        assert_eq!(Index::open(&second).unwrap().records().unwrap(), vec![old]);
    }

    #[test]
    fn staging_skips_destination_and_another_writers_file() {
        let tmp = TempDir::new();
        let pid = std::process::id();
        let output = tmp.0.join(format!(".CIRCUIT-FINDER-{pid}-0.TMP"));
        let occupied = tmp.0.join(format!(".circuit-finder-{pid}-1.tmp"));
        fs::write(&occupied, b"another writer").unwrap();

        let (staging, mut file) = create_staging_file(&output, &AtomicU64::new(0)).unwrap();
        assert_eq!(staging, tmp.0.join(format!(".circuit-finder-{pid}-2.tmp")));
        file.write_all(b"new index").unwrap();
        assert!(!output.exists());
        assert_eq!(fs::read(&occupied).unwrap(), b"another writer");
    }

    #[test]
    fn staging_skips_space_and_period_aliases() {
        let tmp = TempDir::new();
        let pid = std::process::id();
        let candidate = format!(".circuit-finder-{pid}-0.tmp");
        for (prefix, suffix, expected_id) in [
            ("", ".", 1),
            ("", " ", 1),
            (" ", ". ", 1),
            ("", "\u{a0}", 0),
        ] {
            let output = tmp.0.join(format!("{prefix}{candidate}{suffix}"));
            let (staging, file) = create_staging_file(&output, &AtomicU64::new(0)).unwrap();
            assert_eq!(
                staging,
                tmp.0
                    .join(format!(".circuit-finder-{pid}-{expected_id}.tmp")),
                "destination {output:?}"
            );
            assert!(!output.exists());
            drop(file);
            fs::remove_file(staging).unwrap();
        }
    }

    #[test]
    fn batch_cache_preserves_hits_when_an_unrelated_record_cannot_be_prefetched() {
        let tmp = TempDir::new();
        let path = tmp.0.join("sample.cfi");
        let rev = "0123456789abcdef0123456789abcdef01234567";
        let mut records = [
            Record::new(0, 1),
            Record::new(1, 2),
            Record::new(3, 3),
            Record::new(15, 4),
        ];
        write(&path, rev, &mut records).unwrap();
        let key = records[0].key;
        let mut cached = Index::open(&path).unwrap();
        let baseline = cached.matches(key).unwrap();
        cached.cache_records_for_batch();
        assert!(cached.cached_records.is_some());
        assert_eq!(cached.matches(key).unwrap(), baseline);
        drop(cached);

        let mut truncated = Index::open(&path).unwrap();
        let writer = OpenOptions::new().write(true).open(&path).unwrap();
        writer
            .set_len(writer.metadata().unwrap().len() - RECORD_BYTES)
            .unwrap();
        truncated.cache_records_for_batch();
        assert!(truncated.cached_records.is_none());
        assert_eq!(truncated.matches(key).unwrap(), baseline);
    }

    #[test]
    fn batch_cache_honors_the_record_payload_limit() {
        let tmp = TempDir::new();
        let path = tmp.0.join("sample.cfi");
        let rev = "0123456789abcdef0123456789abcdef01234567";
        let hit = Record::new(0, 1);
        let other = Record::new(1, 2);
        assert_ne!(hit.key, other.key);

        // At 24 bytes per record, 43,690 is the largest payload below 1 MiB.
        for (count, should_cache) in [(43_689, true), (43_690, true), (43_691, false)] {
            let mut records = vec![hit];
            records.extend((2..=count).map(|unit| Record { unit, ..other }));
            write(&path, rev, &mut records).unwrap();

            let mut index = Index::open(&path).unwrap();
            assert_eq!(index.count, count);
            index.cache_records_for_batch();
            assert_eq!(index.has_cached_records(), should_cache, "{count} records");
            assert_eq!(index.matches(hit.key).unwrap(), [hit]);
        }
    }

    #[test]
    fn failed_replacement_cleans_only_the_staging_file() {
        let tmp = TempDir::new();
        let output = tmp.0.join("index.cfi");
        fs::create_dir(&output).unwrap();
        let existing = output.join("existing");
        fs::write(&existing, b"keep").unwrap();

        let rev = "0123456789abcdef0123456789abcdef01234567";
        assert!(write(&output, rev, &mut []).is_err());
        assert_eq!(fs::read(&existing).unwrap(), b"keep");
        assert_eq!(fs::read_dir(&tmp.0).unwrap().count(), 1);
    }

    #[test]
    fn writes_and_searches_colliding_records() {
        let tmp = TempDir::new();
        let path = tmp.0.join("sample.cfi");
        let rev = "0123456789abcdef0123456789abcdef01234567";

        let w1 = 0xeee8_eaa0_eaa0_a080;
        let w2 = (4_276_808_426_u64 << 32) | 4_008_241_280;
        let other = 0xfeea_ece0_eee0_e8c0;
        let mut records = vec![
            Record::new(w2, 92423),
            Record::new(other, 44406),
            Record::new(w1, 48184),
        ];
        write(&path, rev, &mut records).unwrap();

        let mut index = Index::open(&path).unwrap();
        assert_eq!(index.revision, rev);
        let key = orbit::canonical(w1).word;
        assert_eq!(key, orbit::canonical(w2).word);
        let hits = index.matches(key).unwrap();
        let units: Vec<u64> = hits.iter().map(|r| r.unit).collect();
        assert_eq!(units.len(), 2);
        assert!(units.contains(&48184));
        assert!(units.contains(&92423));
        let other_key = orbit::canonical(other).word;
        let other_hits = index.matches(other_key).unwrap();
        assert_eq!(other_hits, vec![Record::new(other, 44406)]);
        assert!(index.matches(0).unwrap().is_empty());
        assert_eq!(index.records().unwrap(), records);
        assert_eq!(index.verify().unwrap(), records.len());
        assert_eq!(index.matches(other_key).unwrap(), other_hits);
    }

    #[test]
    fn rejects_header_only_index_and_preserves_destination_on_empty_write() {
        let tmp = TempDir::new();
        let path = tmp.0.join("index.cfi");
        let rev = "0123456789abcdef0123456789abcdef01234567";
        write(&path, rev, &mut [Record::new(0, 1)]).unwrap();
        let complete = fs::read(&path).unwrap();

        let write_error = write(&path, rev, &mut []).unwrap_err();
        assert_eq!(write_error.kind(), ErrorKind::InvalidData);
        assert_eq!(fs::read(&path).unwrap(), complete);

        fs::write(&path, &complete[..HEADER_BYTES as usize]).unwrap();
        let read_error = Index::open(&path).err().unwrap();
        assert_eq!(read_error.kind(), ErrorKind::InvalidData);
        assert!(read_error.to_string().contains("has no records"));
    }

    #[test]
    fn rejects_corrupt_or_truncated_index_files() {
        let tmp = TempDir::new();
        let path = tmp.0.join("bad.cfi");
        let rev = "0123456789abcdef0123456789abcdef01234567";

        let rev_err = write(&path, "not-a-rev", &mut []).unwrap_err();
        assert_eq!(rev_err.kind(), ErrorKind::InvalidData);

        fs::write(&path, b"CFIND001short").unwrap();
        let eof_err = Index::open(&path).err().unwrap();
        assert_eq!(eof_err.kind(), ErrorKind::UnexpectedEof);

        let mut bad_magic = vec![0u8; HEADER_BYTES as usize];
        bad_magic[..8].copy_from_slice(b"CFIND999");
        bad_magic[8..48].copy_from_slice(rev.as_bytes());
        fs::write(&path, bad_magic).unwrap();
        let magic_err = Index::open(&path).err().unwrap();
        assert_eq!(magic_err.kind(), ErrorKind::InvalidData);

        let mut bad_rev = vec![0u8; HEADER_BYTES as usize];
        bad_rev[..8].copy_from_slice(MAGIC);
        bad_rev[8..13].copy_from_slice(b"xyz12");
        fs::write(&path, bad_rev).unwrap();
        let hdr_rev_err = Index::open(&path).err().unwrap();
        assert_eq!(hdr_rev_err.kind(), ErrorKind::InvalidData);

        let rec = Record::new(0xfeea_ece0_eee0_e8c0, 1);
        write(&path, rev, &mut [rec]).unwrap();
        let mut bytes = fs::read(&path).unwrap();
        bytes.truncate(bytes.len() - 5);
        fs::write(&path, bytes).unwrap();
        let rec_err = Index::open(&path).err().unwrap();
        assert_eq!(rec_err.kind(), ErrorKind::InvalidData);
        assert!(rec_err.to_string().contains("incomplete circuit index"));
    }

    #[test]
    fn reads_v1_and_counts_complete_records_in_v2() {
        let tmp = TempDir::new();
        let path = tmp.0.join("index.cfi");
        let rev = "0123456789abcdef0123456789abcdef01234567";
        let mut written = [Record::new(0, 1), Record::new(1, 2)];
        write(&path, rev, &mut written).unwrap();
        let complete = fs::read(&path).unwrap();
        assert_eq!(Index::open(&path).unwrap().verify().unwrap(), 2);

        fs::write(&path, &complete[..complete.len() - RECORD_BYTES as usize]).unwrap();
        let error = Index::open(&path).err().unwrap();
        assert!(error.to_string().contains("record count differs"));

        let mut legacy = complete.clone();
        legacy[..MAGIC.len()].copy_from_slice(MAGIC_V1);
        legacy.drain(V1_HEADER_BYTES as usize..HEADER_BYTES as usize);
        fs::write(&path, &legacy).unwrap();
        let mut index = Index::open(&path).unwrap();
        assert_eq!(index.revision, rev);
        assert_eq!(index.records().unwrap(), written);
        assert_eq!(index.verify().unwrap(), written.len());
        assert_eq!(index.matches(written[0].key).unwrap(), [written[0]]);

        fs::write(&path, &legacy[..V1_HEADER_BYTES as usize]).unwrap();
        let error = Index::open(&path).err().unwrap();
        assert!(error.to_string().contains("has no records"));
    }

    #[test]
    fn detects_corruption_that_open_and_binary_search_miss() {
        let tmp = TempDir::new();
        let path = tmp.0.join("bad.cfi");
        let rev = "0123456789abcdef0123456789ABCDEF01234567";
        let first = Record::new(0, 11);
        let second = Record::new(0xaaaa_aaaa_aaaa_aaaa, 22);
        write(&path, rev, &mut [first, second]).unwrap();
        assert_eq!(Index::open(&path).unwrap().verify().unwrap(), 2);

        let mut bytes = fs::read(&path).unwrap();
        bytes[HEADER_BYTES as usize..].rotate_left(RECORD_BYTES as usize);
        fs::write(&path, bytes).unwrap();
        let mut index = Index::open(&path).unwrap();
        assert!(index.matches(first.key).unwrap().is_empty());
        let error = index.verify().unwrap_err();
        assert!(error.to_string().contains("records out of order"));

        let wrong_key = Record { key: 1, ..first };
        write(&path, rev, &mut [wrong_key]).unwrap();
        let error = Index::open(&path).unwrap().verify().unwrap_err();
        assert!(error.to_string().contains("stored key differs"));

        let wrong_word = Record {
            key: first.key,
            ..second
        };
        write(&path, rev, &mut [first, wrong_word]).unwrap();
        let error = Index::open(&path).unwrap().verify().unwrap_err();
        assert!(error
            .to_string()
            .contains("index record 2 (L-meta-22): stored key differs"));

        let duplicate_unit = Record {
            unit: first.unit,
            ..second
        };
        write(&path, rev, &mut [first, duplicate_unit]).unwrap();
        let error = Index::open(&path).unwrap().verify().unwrap_err();
        assert!(error.to_string().contains("duplicate unit"));
    }
}
