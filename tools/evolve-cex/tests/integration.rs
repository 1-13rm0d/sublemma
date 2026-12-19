use std::fs;
use std::process::Command;

use evolve_cex::cap_set::{search_cap_set, third_point, CapSetConfig};
use evolve_cex::lean::{emit_lean, lint_lean_source};
use evolve_cex::ramsey::{search_ramsey, RamseyConfig};
use evolve_cex::sidon::{search_sidon, SidonConfig};
use evolve_cex::witness::{CapSetWitness, RamseyWitness, SidonWitness, Witness};

fn bin() -> &'static str {
    env!("CARGO_BIN_EXE_evolve-cex")
}

#[test]
fn cap_set_f3_4_20_benchmark_and_negative_controls() {
    let cfg = CapSetConfig {
        dim: 4,
        target: 20,
        seed: 42,
        max_steps: 500_000,
        shrink: true,
    };
    let out1 = search_cap_set(&cfg).expect("cap-set search failed");
    let out2 = search_cap_set(&cfg).expect("cap-set search failed on repeat");
    assert_eq!(out1, out2, "search must be deterministic for a fixed seed");
    assert_eq!(out1.conflicts, 0);
    assert_eq!(out1.points.len(), 20);
    assert_eq!(out1.maximal, Some(true));

    let witness = Witness::CapSet(CapSetWitness {
        dim: 4,
        target: 20,
        points: out1.points.clone(),
        maximal: out1.maximal,
        meta: None,
    });
    witness.verify().expect("valid 20-cap must verify");

    // JSON round-trip.
    let json = witness.to_json_string();
    let parsed = Witness::from_json_str(&json).expect("JSON round-trip failed");
    assert_eq!(parsed, witness);

    // Lean 4.36.0 emission and static lint.
    let lean = emit_lean(&witness, Some("cap_f3_4_20_proof")).expect("Lean emission failed");
    lint_lean_source(&lean).expect("Lean lint failed");
    assert!(lean.contains("namespace EvolveCex"));
    assert!(lean.contains("namespace Internal"));
    assert!(lean.contains("pointsChunk0"));
    assert!(lean.contains("pointsChunk1"));
    assert!(lean.contains("decide +kernel"));
    assert!(!lean.contains("native_decide"));
    assert!(!lean.contains("#eval"));
    assert!(!lean.contains("sorry"));

    // Negative control 1: adding collinear triple {0, 1, 2} in F_3^4.
    let mut bad_pts = out1.points.clone();
    for p in [0usize, 1, 2] {
        if !bad_pts.contains(&p) {
            bad_pts.push(p);
        }
    }
    bad_pts.sort_unstable();
    let bad_collinear = Witness::CapSet(CapSetWitness {
        dim: 4,
        target: bad_pts.len(),
        points: bad_pts,
        maximal: None,
        meta: None,
    });
    assert!(bad_collinear.verify().is_err());
    assert!(emit_lean(&bad_collinear, None).is_err());

    // Negative control 2: replace one point with third_point(p0, p1) to force a collinear triple.
    let z = third_point(4, out1.points[0], out1.points[1]);
    assert!(!out1.points.contains(&z));
    let mut replaced = out1.points.clone();
    replaced[19] = z;
    replaced.sort_unstable();
    let bad_replaced = Witness::CapSet(CapSetWitness {
        dim: 4,
        target: 20,
        points: replaced,
        maximal: None,
        meta: None,
    });
    assert!(bad_replaced.verify().is_err());

    // Negative control 3: false maximality claim on a 19-point subset.
    let mut sub19 = out1.points.clone();
    sub19.pop();
    let bad_max = Witness::CapSet(CapSetWitness {
        dim: 4,
        target: 19,
        points: sub19,
        maximal: Some(true),
        meta: None,
    });
    assert!(bad_max.verify().is_err());
}

#[test]
fn ramsey_24_4_5_benchmark_and_negative_controls() {
    let cfg = RamseyConfig {
        n: 24,
        s: 4,
        t: 5,
        seed: 42,
        max_steps: 500_000,
        shrink: true,
    };
    let out1 = search_ramsey(&cfg).expect("ramsey search failed");
    let out2 = search_ramsey(&cfg).expect("ramsey search failed on repeat");
    assert_eq!(
        out1, out2,
        "ramsey search must be deterministic for a fixed seed"
    );
    assert_eq!(out1.red_cliques, 0);
    assert_eq!(out1.blue_cliques, 0);
    assert_eq!(out1.red_masks.len(), 24);
    assert_eq!(out1.red_edge_minimal, Some(true));

    let witness = Witness::Ramsey(RamseyWitness {
        n: 24,
        s: 4,
        t: 5,
        red_masks: out1.red_masks.clone(),
        red_edge_minimal: out1.red_edge_minimal,
        meta: None,
    });
    witness
        .verify()
        .expect("valid 24-vertex (4,5)-Ramsey witness must verify");

    // JSON round-trip.
    let json = witness.to_json_string();
    let parsed = Witness::from_json_str(&json).expect("JSON round-trip failed");
    assert_eq!(parsed, witness);

    // Lean 4.36.0 emission and static lint.
    let lean = emit_lean(&witness, Some("ramsey_24_4_5_proof")).expect("Lean emission failed");
    lint_lean_source(&lean).expect("Lean lint failed");
    assert!(lean.contains("namespace EvolveCex"));
    assert!(lean.contains("namespace Internal"));
    assert!(lean.contains("masksChunk0"));
    assert!(lean.contains("masksChunk1"));
    assert!(lean.contains("decide +kernel"));
    assert!(!lean.contains("native_decide"));
    assert!(!lean.contains("#eval"));
    assert!(!lean.contains("sorry"));

    // Negative control 1: because `red_edge_minimal == Some(true)`, flipping ANY red edge
    // to blue MUST create a monochromatic blue K_5 and be rejected by verify + emit_lean.
    let mut flipped_blue = out1.red_masks.clone();
    let mut flipped_one = false;
    'outer: for u in 0..24 {
        for v in (u + 1)..24 {
            if (flipped_blue[u] & (1u64 << v)) != 0 {
                flipped_blue[u] ^= 1u64 << v;
                flipped_blue[v] ^= 1u64 << u;
                flipped_one = true;
                break 'outer;
            }
        }
    }
    assert!(flipped_one);
    let bad_blue_k5 = Witness::Ramsey(RamseyWitness {
        n: 24,
        s: 4,
        t: 5,
        red_masks: flipped_blue,
        red_edge_minimal: None,
        meta: None,
    });
    let err_blue = bad_blue_k5.verify().unwrap_err();
    assert!(
        err_blue.contains("blue K_5"),
        "expected blue K_5 rejection, got: {err_blue}"
    );
    assert!(emit_lean(&bad_blue_k5, None).is_err());

    // Negative control 2: force a monochromatic red K_4 on vertices {0, 1, 2, 3}.
    let mut forced_red_k4 = out1.red_masks.clone();
    for u in 0..4 {
        for v in (u + 1)..4 {
            forced_red_k4[u] |= 1u64 << v;
            forced_red_k4[v] |= 1u64 << u;
        }
    }
    let bad_red_k4 = Witness::Ramsey(RamseyWitness {
        n: 24,
        s: 4,
        t: 5,
        red_masks: forced_red_k4,
        red_edge_minimal: None,
        meta: None,
    });
    let err_red = bad_red_k4.verify().unwrap_err();
    assert!(
        err_red.contains("red K_4"),
        "expected red K_4 rejection, got: {err_red}"
    );
    assert!(emit_lean(&bad_red_k4, None).is_err());

    // Negative control 3: asymmetric adjacency matrix.
    let mut asym = out1.red_masks.clone();
    asym[0] ^= 1u64 << 1;
    let bad_asym = Witness::Ramsey(RamseyWitness {
        n: 24,
        s: 4,
        t: 5,
        red_masks: asym,
        red_edge_minimal: None,
        meta: None,
    });
    assert!(bad_asym.verify().unwrap_err().contains("asymmetric"));

    // Negative control 4: self-loop bit set.
    let mut self_loop = out1.red_masks.clone();
    self_loop[0] |= 1u64;
    let bad_loop = Witness::Ramsey(RamseyWitness {
        n: 24,
        s: 4,
        t: 5,
        red_masks: self_loop,
        red_edge_minimal: None,
        meta: None,
    });
    assert!(bad_loop.verify().unwrap_err().contains("self-loop"));
}

#[test]
fn sidon_benchmark_and_negative_controls() {
    let cfg = SidonConfig {
        universe: 100,
        target: 12,
        seed: 42,
        max_steps: 500_000,
        shrink: true,
    };
    let out1 = search_sidon(&cfg).expect("sidon search failed");
    let out2 = search_sidon(&cfg).expect("sidon search failed on repeat");
    assert_eq!(out1, out2);
    assert_eq!(out1.conflicts, 0);
    assert_eq!(out1.points.len(), 12);

    let witness = Witness::Sidon(SidonWitness {
        universe: 100,
        target: 12,
        points: out1.points.clone(),
        maximal: out1.maximal,
        meta: None,
    });
    witness.verify().expect("valid Sidon witness must verify");

    let lean = emit_lean(&witness, Some("sidon_100_12_proof")).expect("Lean emission failed");
    lint_lean_source(&lean).expect("Lean lint failed");
    assert!(lean.contains("decide +kernel"));

    // Negative control: 0 + 3 == 1 + 2.
    let bad = Witness::Sidon(SidonWitness {
        universe: 20,
        target: 4,
        points: vec![0, 1, 2, 3],
        maximal: None,
        meta: None,
    });
    assert!(bad.verify().unwrap_err().contains("duplicate pairwise sum"));
    assert!(emit_lean(&bad, None).is_err());
}

#[test]
fn cli_end_to_end_search_verify_emit_and_exit_codes() {
    let tmp = std::env::temp_dir().join(format!("evolve_cex_test_{}_{}", std::process::id(), 42));
    fs::create_dir_all(&tmp).expect("create temp dir");

    let witness_path = tmp.join("cap.json");
    let lean_path = tmp.join("cap.lean");
    let lean_reemitted = tmp.join("cap_reemit.lean");

    // 1. search + -out + -emit-lean
    let out = Command::new(bin())
        .args([
            "search",
            "-mode",
            "cap-set",
            "-dim",
            "4",
            "-target",
            "20",
            "-seed",
            "42",
            "-max-steps",
            "500000",
            "-shrink",
            "-out",
            witness_path.to_str().unwrap(),
            "-emit-lean",
            lean_path.to_str().unwrap(),
        ])
        .output()
        .expect("run evolve-cex search");
    assert_eq!(
        out.status.code(),
        Some(0),
        "stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );

    // 2. verify valid witness -> exit 0
    let ver = Command::new(bin())
        .args(["verify", witness_path.to_str().unwrap()])
        .output()
        .expect("run evolve-cex verify");
    assert_eq!(ver.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&ver.stdout).contains("\"ok\": true"));

    // 3. emit-lean from witness -> byte-for-byte identical to search -emit-lean
    let em = Command::new(bin())
        .args([
            "emit-lean",
            "-witness",
            witness_path.to_str().unwrap(),
            "-out",
            lean_reemitted.to_str().unwrap(),
        ])
        .output()
        .expect("run evolve-cex emit-lean");
    assert_eq!(em.status.code(), Some(0));
    assert_eq!(
        fs::read_to_string(&lean_path).unwrap(),
        fs::read_to_string(&lean_reemitted).unwrap()
    );

    // 4. verify invalid witness (collinear {0, 1, 2}) -> exit 1
    let bad_path = tmp.join("bad_cap.json");
    fs::write(
        &bad_path,
        r#"{"schema_version":1,"mode":"cap-set","dim":4,"target":3,"points":[0,1,2]}"#,
    )
    .unwrap();
    let bad_ver = Command::new(bin())
        .args(["verify", bad_path.to_str().unwrap()])
        .output()
        .expect("run evolve-cex verify on bad witness");
    assert_eq!(bad_ver.status.code(), Some(1));
    assert!(String::from_utf8_lossy(&bad_ver.stdout).contains("\"ok\": false"));

    // 5. emit-lean on invalid witness -> exit 1 (fail-closed)
    let bad_em = Command::new(bin())
        .args(["emit-lean", bad_path.to_str().unwrap()])
        .output()
        .expect("run evolve-cex emit-lean on bad witness");
    assert_eq!(bad_em.status.code(), Some(1));

    // 6. usage error on unknown mode -> exit 2
    let usage = Command::new(bin())
        .args(["search", "-mode", "bogus"])
        .output()
        .expect("run evolve-cex with bogus mode");
    assert_eq!(usage.status.code(), Some(2));

    let _ = fs::remove_dir_all(&tmp);
}
