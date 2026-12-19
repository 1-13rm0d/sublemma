use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::io::{self, Read};
use std::process::ExitCode;
use std::time::Instant;

use evolve_cex::cap_set::{search_cap_set, CapSetConfig};
use evolve_cex::json::JsonValue;
use evolve_cex::lean::emit_lean;
use evolve_cex::ramsey::{search_ramsey, RamseyConfig};
use evolve_cex::sidon::{search_sidon, SidonConfig};
use evolve_cex::witness::{CapSetWitness, RamseyWitness, SearchMeta, SidonWitness, Witness};

const EXIT_OK: u8 = 0;
const EXIT_INVALID: u8 = 1;
const EXIT_USAGE: u8 = 2;

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help" | "help") {
        print_usage();
        return ExitCode::from(EXIT_OK);
    }

    let code = match args[0].as_str() {
        "search" => run_search(&args[1..]),
        "verify" => run_verify(&args[1..]),
        "emit-lean" => run_emit_lean(&args[1..]),
        other => {
            eprintln!("error: unknown subcommand {other:?}");
            print_usage();
            EXIT_USAGE
        }
    };
    ExitCode::from(code)
}

fn print_usage() {
    eprintln!(
        "Usage: evolve-cex <search|verify|emit-lean> [options]\n\
         \n\
         Subcommands:\n\
           search     Run deterministic seeded tabu/local search\n\
                      -mode <cap-set|ramsey|sidon>  (required)\n\
                      -seed <u64>                   (default: 42)\n\
                      -max-steps <usize>            (default: 500000)\n\
                      -shrink                       (optional shrink/minimality pass)\n\
                      -dim <usize>                  (cap-set, default: 4)\n\
                      -target <usize>               (cap-set default: 20, sidon default: 12)\n\
                      -n <usize>                    (ramsey, default: 24)\n\
                      -s <usize>                    (ramsey, default: 4)\n\
                      -t <usize>                    (ramsey, default: 5)\n\
                      -universe <usize>             (sidon, default: 100)\n\
                      -out <path>                   (optional JSON witness path; default stdout)\n\
                      -emit-lean <path>             (optional Lean 4.36.0 proof path)\n\
                      -theorem <name>               (optional Lean theorem name)\n\
           verify     Independently verify a JSON witness\n\
                      -witness <path> | <path>      (use '-' for stdin)\n\
           emit-lean  Verify a JSON witness and emit standalone bare Init Lean 4.36.0 proof\n\
                      -witness <path> | <path>      (use '-' for stdin)\n\
                      -out <path>                   (optional output path; default stdout)\n\
                      -theorem <name>               (optional Lean theorem name)"
    );
}

fn normalize_flag(arg: &str) -> (&str, Option<&str>) {
    let trimmed = if let Some(s) = arg.strip_prefix("--") {
        s
    } else if let Some(s) = arg.strip_prefix('-') {
        s
    } else {
        return ("", None);
    };
    if let Some((k, v)) = trimmed.split_once('=') {
        (k, Some(v))
    } else {
        (trimmed, None)
    }
}

fn next_val<'a>(
    flag: &str,
    inline: Option<&'a str>,
    args: &'a [String],
    idx: &mut usize,
) -> Result<&'a str, String> {
    if let Some(v) = inline {
        return Ok(v);
    }
    if *idx + 1 >= args.len() {
        return Err(format!("missing value for flag -{flag}"));
    }
    *idx += 1;
    Ok(args[*idx].as_str())
}

fn parse_usize(flag: &str, val: &str) -> Result<usize, String> {
    val.parse::<usize>()
        .map_err(|_| format!("invalid integer for -{flag}: {val:?}"))
}

fn parse_u64(flag: &str, val: &str) -> Result<u64, String> {
    val.parse::<u64>()
        .map_err(|_| format!("invalid u64 for -{flag}: {val:?}"))
}

fn read_input(path: &str) -> Result<String, String> {
    if path == "-" {
        let mut buf = String::new();
        io::stdin()
            .read_to_string(&mut buf)
            .map_err(|e| format!("failed to read stdin: {e}"))?;
        Ok(buf)
    } else {
        fs::read_to_string(path).map_err(|e| format!("failed to read {path}: {e}"))
    }
}

fn run_search(args: &[String]) -> u8 {
    let mut mode: Option<String> = None;
    let mut seed: u64 = 42;
    let mut max_steps: usize = 500_000;
    let mut shrink = false;
    let mut dim: Option<usize> = None;
    let mut target: Option<usize> = None;
    let mut n: Option<usize> = None;
    let mut s: Option<usize> = None;
    let mut t: Option<usize> = None;
    let mut universe: Option<usize> = None;
    let mut out_path: Option<String> = None;
    let mut emit_lean_path: Option<String> = None;
    let mut theorem: Option<String> = None;

    let mut i = 0usize;
    while i < args.len() {
        let (flag, inline) = normalize_flag(&args[i]);
        if flag.is_empty() {
            eprintln!("error: unexpected positional argument {:?}", args[i]);
            return EXIT_USAGE;
        }
        let res: Result<(), String> = (|| {
            match flag {
                "h" | "help" => {
                    print_usage();
                    std::process::exit(0);
                }
                "mode" => mode = Some(next_val(flag, inline, args, &mut i)?.to_string()),
                "seed" => seed = parse_u64(flag, next_val(flag, inline, args, &mut i)?)?,
                "max-steps" => {
                    max_steps = parse_usize(flag, next_val(flag, inline, args, &mut i)?)?
                }
                "shrink" => {
                    if let Some(v) = inline {
                        shrink = v
                            .parse::<bool>()
                            .map_err(|_| format!("invalid bool for -shrink: {v:?}"))?;
                    } else {
                        shrink = true;
                    }
                }
                "dim" => dim = Some(parse_usize(flag, next_val(flag, inline, args, &mut i)?)?),
                "target" => {
                    target = Some(parse_usize(flag, next_val(flag, inline, args, &mut i)?)?)
                }
                "n" => n = Some(parse_usize(flag, next_val(flag, inline, args, &mut i)?)?),
                "s" => s = Some(parse_usize(flag, next_val(flag, inline, args, &mut i)?)?),
                "t" => t = Some(parse_usize(flag, next_val(flag, inline, args, &mut i)?)?),
                "universe" => {
                    universe = Some(parse_usize(flag, next_val(flag, inline, args, &mut i)?)?)
                }
                "out" => out_path = Some(next_val(flag, inline, args, &mut i)?.to_string()),
                "emit-lean" => {
                    emit_lean_path = Some(next_val(flag, inline, args, &mut i)?.to_string())
                }
                "theorem" => theorem = Some(next_val(flag, inline, args, &mut i)?.to_string()),
                other => return Err(format!("unknown flag -{other}")),
            }
            Ok(())
        })();
        if let Err(err) = res {
            eprintln!("error: {err}");
            return EXIT_USAGE;
        }
        i += 1;
    }

    let mode_str = match mode.as_deref() {
        Some(m) => m,
        None => {
            eprintln!("error: -mode <cap-set|ramsey|sidon> is required");
            return EXIT_USAGE;
        }
    };

    let start = Instant::now();
    let witness_res: Result<Witness, (u8, String)> = match mode_str {
        "cap-set" => {
            if n.is_some() || s.is_some() || t.is_some() || universe.is_some() {
                Err((
                    EXIT_USAGE,
                    "-n/-s/-t/-universe are not valid for mode cap-set".to_string(),
                ))
            } else {
                let cfg = CapSetConfig {
                    dim: dim.unwrap_or(4),
                    target: target.unwrap_or(20),
                    seed,
                    max_steps,
                    shrink,
                };
                match search_cap_set(&cfg) {
                    Err(e) => Err((EXIT_USAGE, e)),
                    Ok(out) if out.conflicts > 0 => Err((
                        EXIT_INVALID,
                        format!(
                            "cap-set search did not reach 0 conflicts within {} steps (best conflicts: {})",
                            cfg.max_steps, out.conflicts
                        ),
                    )),
                    Ok(out) => Ok(Witness::CapSet(CapSetWitness {
                        dim: cfg.dim,
                        target: cfg.target,
                        points: out.points,
                        maximal: out.maximal,
                        meta: Some(SearchMeta {
                            seed: cfg.seed,
                            max_steps: cfg.max_steps,
                            steps: out.steps,
                            restarts: out.restarts,
                            shrunk: out.shrunk,
                        }),
                    })),
                }
            }
        }
        "ramsey" => {
            if dim.is_some() || target.is_some() || universe.is_some() {
                Err((
                    EXIT_USAGE,
                    "-dim/-target/-universe are not valid for mode ramsey".to_string(),
                ))
            } else {
                let cfg = RamseyConfig {
                    n: n.unwrap_or(24),
                    s: s.unwrap_or(4),
                    t: t.unwrap_or(5),
                    seed,
                    max_steps,
                    shrink,
                };
                match search_ramsey(&cfg) {
                    Err(e) => Err((EXIT_USAGE, e)),
                    Ok(out) if out.red_cliques > 0 || out.blue_cliques > 0 => Err((
                        EXIT_INVALID,
                        format!(
                            "ramsey search did not reach 0 conflicts within {} steps (best red K_{}: {}, blue K_{}: {})",
                            cfg.max_steps, cfg.s, out.red_cliques, cfg.t, out.blue_cliques
                        ),
                    )),
                    Ok(out) => Ok(Witness::Ramsey(RamseyWitness {
                        n: cfg.n,
                        s: cfg.s,
                        t: cfg.t,
                        red_masks: out.red_masks,
                        red_edge_minimal: out.red_edge_minimal,
                        meta: Some(SearchMeta {
                            seed: cfg.seed,
                            max_steps: cfg.max_steps,
                            steps: out.steps,
                            restarts: out.restarts,
                            shrunk: out.shrunk_edges > 0,
                        }),
                    })),
                }
            }
        }
        "sidon" => {
            if dim.is_some() || n.is_some() || s.is_some() || t.is_some() {
                Err((
                    EXIT_USAGE,
                    "-dim/-n/-s/-t are not valid for mode sidon".to_string(),
                ))
            } else {
                let cfg = SidonConfig {
                    universe: universe.unwrap_or(100),
                    target: target.unwrap_or(12),
                    seed,
                    max_steps,
                    shrink,
                };
                match search_sidon(&cfg) {
                    Err(e) => Err((EXIT_USAGE, e)),
                    Ok(out) if out.conflicts > 0 => Err((
                        EXIT_INVALID,
                        format!(
                            "sidon search did not reach 0 conflicts within {} steps (best conflicts: {})",
                            cfg.max_steps, out.conflicts
                        ),
                    )),
                    Ok(out) => Ok(Witness::Sidon(SidonWitness {
                        universe: cfg.universe,
                        target: cfg.target,
                        points: out.points,
                        maximal: out.maximal,
                        meta: Some(SearchMeta {
                            seed: cfg.seed,
                            max_steps: cfg.max_steps,
                            steps: out.steps,
                            restarts: out.restarts,
                            shrunk: out.shrunk,
                        }),
                    })),
                }
            }
        }
        other => Err((
            EXIT_USAGE,
            format!("unknown mode {other:?} (expected cap-set, ramsey, or sidon)"),
        )),
    };

    let witness = match witness_res {
        Ok(w) => w,
        Err((code, msg)) => {
            eprintln!("error: {msg}");
            return code;
        }
    };

    // Independent fail-closed verification before emitting anything.
    if let Err(err) = witness.verify() {
        eprintln!("error: internal witness verification failed: {err}");
        return EXIT_INVALID;
    }

    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
    let json_text = witness.to_json_string();

    if let Some(lean_path) = emit_lean_path {
        let lean_src = match emit_lean(&witness, theorem.as_deref()) {
            Ok(src) => src,
            Err(err) => {
                eprintln!("error: Lean emission failed: {err}");
                return EXIT_USAGE;
            }
        };
        if let Err(err) = fs::write(&lean_path, &lean_src) {
            eprintln!("error: failed to write Lean file {lean_path}: {err}");
            return EXIT_USAGE;
        }
        eprintln!(
            "evolve-cex: mode={} seed={} elapsed_ms={:.2} witness_bytes={} lean_bytes={} lean_out={}",
            witness.mode_name(),
            seed,
            elapsed_ms,
            json_text.len(),
            lean_src.len(),
            lean_path
        );
    } else {
        eprintln!(
            "evolve-cex: mode={} seed={} elapsed_ms={:.2} witness_bytes={}",
            witness.mode_name(),
            seed,
            elapsed_ms,
            json_text.len()
        );
    }

    if let Some(path) = out_path {
        if let Err(err) = fs::write(&path, &json_text) {
            eprintln!("error: failed to write witness file {path}: {err}");
            return EXIT_USAGE;
        }
    } else {
        print!("{json_text}");
    }

    EXIT_OK
}

fn run_verify(args: &[String]) -> u8 {
    let mut witness_path: Option<String> = None;
    let mut i = 0usize;
    while i < args.len() {
        let arg = &args[i];
        if arg == "-" {
            if witness_path.is_some() {
                eprintln!("error: multiple witness paths specified");
                return EXIT_USAGE;
            }
            witness_path = Some("-".to_string());
        } else if arg.starts_with('-') {
            let (flag, inline) = normalize_flag(arg);
            match flag {
                "h" | "help" => {
                    print_usage();
                    return EXIT_OK;
                }
                "witness" => {
                    if witness_path.is_some() {
                        eprintln!("error: multiple witness paths specified");
                        return EXIT_USAGE;
                    }
                    match next_val(flag, inline, args, &mut i) {
                        Ok(v) => witness_path = Some(v.to_string()),
                        Err(e) => {
                            eprintln!("error: {e}");
                            return EXIT_USAGE;
                        }
                    }
                }
                other => {
                    eprintln!("error: unknown flag -{other}");
                    return EXIT_USAGE;
                }
            }
        } else {
            if witness_path.is_some() {
                eprintln!("error: multiple witness paths specified");
                return EXIT_USAGE;
            }
            witness_path = Some(arg.clone());
        }
        i += 1;
    }

    let path = match witness_path {
        Some(p) => p,
        None => {
            eprintln!("error: verify requires a witness path (or -witness <path>)");
            return EXIT_USAGE;
        }
    };

    let raw = match read_input(&path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error: {e}");
            return EXIT_USAGE;
        }
    };

    let witness = match Witness::from_json_str(&raw) {
        Ok(w) => w,
        Err(e) => {
            eprintln!("error: failed to parse witness JSON: {e}");
            return EXIT_USAGE;
        }
    };

    match witness.verify() {
        Ok(()) => {
            let mut report = BTreeMap::new();
            report.insert("ok".to_string(), JsonValue::Bool(true));
            report.insert(
                "mode".to_string(),
                JsonValue::String(witness.mode_name().to_string()),
            );
            print!("{}", JsonValue::Object(report).to_pretty_string());
            EXIT_OK
        }
        Err(err) => {
            let mut report = BTreeMap::new();
            report.insert("ok".to_string(), JsonValue::Bool(false));
            report.insert(
                "mode".to_string(),
                JsonValue::String(witness.mode_name().to_string()),
            );
            report.insert("error".to_string(), JsonValue::String(err));
            print!("{}", JsonValue::Object(report).to_pretty_string());
            EXIT_INVALID
        }
    }
}

fn run_emit_lean(args: &[String]) -> u8 {
    let mut witness_path: Option<String> = None;
    let mut out_path: Option<String> = None;
    let mut theorem: Option<String> = None;

    let mut i = 0usize;
    while i < args.len() {
        let arg = &args[i];
        if arg == "-" {
            if witness_path.is_some() {
                eprintln!("error: multiple witness paths specified");
                return EXIT_USAGE;
            }
            witness_path = Some("-".to_string());
        } else if arg.starts_with('-') {
            let (flag, inline) = normalize_flag(arg);
            let res: Result<(), String> = (|| {
                match flag {
                    "h" | "help" => {
                        print_usage();
                        std::process::exit(0);
                    }
                    "witness" => {
                        if witness_path.is_some() {
                            return Err("multiple witness paths specified".to_string());
                        }
                        witness_path = Some(next_val(flag, inline, args, &mut i)?.to_string());
                    }
                    "out" => out_path = Some(next_val(flag, inline, args, &mut i)?.to_string()),
                    "theorem" => theorem = Some(next_val(flag, inline, args, &mut i)?.to_string()),
                    other => return Err(format!("unknown flag -{other}")),
                }
                Ok(())
            })();
            if let Err(e) = res {
                eprintln!("error: {e}");
                return EXIT_USAGE;
            }
        } else {
            if witness_path.is_some() {
                eprintln!("error: multiple witness paths specified");
                return EXIT_USAGE;
            }
            witness_path = Some(arg.clone());
        }
        i += 1;
    }

    let path = match witness_path {
        Some(p) => p,
        None => {
            eprintln!("error: emit-lean requires a witness path (or -witness <path>)");
            return EXIT_USAGE;
        }
    };

    let raw = match read_input(&path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error: {e}");
            return EXIT_USAGE;
        }
    };

    let witness = match Witness::from_json_str(&raw) {
        Ok(w) => w,
        Err(e) => {
            eprintln!("error: failed to parse witness JSON: {e}");
            return EXIT_USAGE;
        }
    };

    if let Err(err) = witness.verify() {
        eprintln!("error: refusing to emit Lean for invalid witness: {err}");
        return EXIT_INVALID;
    }

    let lean_src = match emit_lean(&witness, theorem.as_deref()) {
        Ok(s) => s,
        Err(err) => {
            eprintln!("error: Lean emission failed: {err}");
            return EXIT_USAGE;
        }
    };

    if let Some(out) = out_path {
        if let Err(err) = fs::write(&out, &lean_src) {
            eprintln!("error: failed to write Lean file {out}: {err}");
            return EXIT_USAGE;
        }
    } else {
        print!("{lean_src}");
    }

    EXIT_OK
}
