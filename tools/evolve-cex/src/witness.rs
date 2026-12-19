//! Witness data structures, strict JSON serialization/deserialization, and independent verification.

use std::collections::BTreeMap;

use crate::cap_set::verify_cap_set;
use crate::json::{parse_json, JsonValue};
use crate::ramsey::verify_ramsey;
use crate::sidon::verify_sidon;

pub const WITNESS_SCHEMA_VERSION: u64 = 1;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SearchMeta {
    pub seed: u64,
    pub max_steps: usize,
    pub steps: usize,
    pub restarts: usize,
    pub shrunk: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CapSetWitness {
    pub dim: usize,
    pub target: usize,
    pub points: Vec<usize>,
    pub maximal: Option<bool>,
    pub meta: Option<SearchMeta>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RamseyWitness {
    pub n: usize,
    pub s: usize,
    pub t: usize,
    pub red_masks: Vec<u64>,
    pub red_edge_minimal: Option<bool>,
    pub meta: Option<SearchMeta>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SidonWitness {
    pub universe: usize,
    pub target: usize,
    pub points: Vec<usize>,
    pub maximal: Option<bool>,
    pub meta: Option<SearchMeta>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Witness {
    CapSet(CapSetWitness),
    Ramsey(RamseyWitness),
    Sidon(SidonWitness),
}

impl Witness {
    pub fn mode_name(&self) -> &'static str {
        match self {
            Witness::CapSet(_) => "cap-set",
            Witness::Ramsey(_) => "ramsey",
            Witness::Sidon(_) => "sidon",
        }
    }

    pub fn default_theorem_name(&self) -> &'static str {
        match self {
            Witness::CapSet(_) => "cap_set_witness",
            Witness::Ramsey(_) => "ramsey_witness",
            Witness::Sidon(_) => "sidon_witness",
        }
    }

    /// Runs independent exact verification of the witness.
    pub fn verify(&self) -> Result<(), String> {
        match self {
            Witness::CapSet(w) => verify_cap_set(w.dim, w.target, &w.points, w.maximal),
            Witness::Ramsey(w) => verify_ramsey(w.n, w.s, w.t, &w.red_masks, w.red_edge_minimal),
            Witness::Sidon(w) => verify_sidon(w.universe, w.target, &w.points, w.maximal),
        }
    }

    pub fn to_json(&self) -> JsonValue {
        let mut obj = BTreeMap::new();
        obj.insert(
            "schema_version".to_string(),
            JsonValue::Int(WITNESS_SCHEMA_VERSION as i64),
        );
        obj.insert(
            "mode".to_string(),
            JsonValue::String(self.mode_name().to_string()),
        );
        match self {
            Witness::CapSet(w) => {
                obj.insert("dim".to_string(), JsonValue::Int(w.dim as i64));
                obj.insert("target".to_string(), JsonValue::Int(w.target as i64));
                obj.insert(
                    "points".to_string(),
                    JsonValue::Array(w.points.iter().map(|&p| JsonValue::Int(p as i64)).collect()),
                );
                if let Some(m) = w.maximal {
                    obj.insert("maximal".to_string(), JsonValue::Bool(m));
                }
                if let Some(meta) = &w.meta {
                    obj.insert("search".to_string(), meta.to_json());
                }
            }
            Witness::Ramsey(w) => {
                obj.insert("n".to_string(), JsonValue::Int(w.n as i64));
                obj.insert("s".to_string(), JsonValue::Int(w.s as i64));
                obj.insert("t".to_string(), JsonValue::Int(w.t as i64));
                // Encode 64-bit masks as decimal strings if any value exceeds i64::MAX,
                // otherwise integers (for n <= 63 all masks fit in non-negative i64).
                let all_fit_i64 = w.red_masks.iter().all(|&m| m <= i64::MAX as u64);
                let arr = if all_fit_i64 {
                    w.red_masks
                        .iter()
                        .map(|&m| JsonValue::Int(m as i64))
                        .collect()
                } else {
                    w.red_masks
                        .iter()
                        .map(|&m| JsonValue::String(m.to_string()))
                        .collect()
                };
                obj.insert("red_masks".to_string(), JsonValue::Array(arr));
                if let Some(m) = w.red_edge_minimal {
                    obj.insert("red_edge_minimal".to_string(), JsonValue::Bool(m));
                }
                if let Some(meta) = &w.meta {
                    obj.insert("search".to_string(), meta.to_json());
                }
            }
            Witness::Sidon(w) => {
                obj.insert("universe".to_string(), JsonValue::Int(w.universe as i64));
                obj.insert("target".to_string(), JsonValue::Int(w.target as i64));
                obj.insert(
                    "points".to_string(),
                    JsonValue::Array(w.points.iter().map(|&p| JsonValue::Int(p as i64)).collect()),
                );
                if let Some(m) = w.maximal {
                    obj.insert("maximal".to_string(), JsonValue::Bool(m));
                }
                if let Some(meta) = &w.meta {
                    obj.insert("search".to_string(), meta.to_json());
                }
            }
        }
        JsonValue::Object(obj)
    }

    pub fn to_json_string(&self) -> String {
        self.to_json().to_pretty_string()
    }

    pub fn from_json_str(input: &str) -> Result<Self, String> {
        let val = parse_json(input).map_err(|e| e.to_string())?;
        Self::from_json(&val)
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        let obj = val.as_object()?;
        let version = req_field(obj, "schema_version")?.as_u64()?;
        if version != WITNESS_SCHEMA_VERSION {
            return Err(format!(
                "unsupported schema_version {version} (expected {WITNESS_SCHEMA_VERSION})"
            ));
        }
        let mode = req_field(obj, "mode")?.as_str()?;
        let meta = match obj.get("search") {
            Some(v) => Some(SearchMeta::from_json(v)?),
            None => None,
        };

        match mode {
            "cap-set" => {
                check_allowed_keys(
                    obj,
                    &[
                        "schema_version",
                        "mode",
                        "dim",
                        "target",
                        "points",
                        "maximal",
                        "search",
                    ],
                )?;
                let dim = req_field(obj, "dim")?.as_usize()?;
                let target = req_field(obj, "target")?.as_usize()?;
                let points = parse_usize_array(req_field(obj, "points")?)?;
                let maximal = match obj.get("maximal") {
                    Some(v) => Some(v.as_bool()?),
                    None => None,
                };
                Ok(Witness::CapSet(CapSetWitness {
                    dim,
                    target,
                    points,
                    maximal,
                    meta,
                }))
            }
            "ramsey" => {
                check_allowed_keys(
                    obj,
                    &[
                        "schema_version",
                        "mode",
                        "n",
                        "s",
                        "t",
                        "red_masks",
                        "red_edge_minimal",
                        "search",
                    ],
                )?;
                let n = req_field(obj, "n")?.as_usize()?;
                let s = req_field(obj, "s")?.as_usize()?;
                let t = req_field(obj, "t")?.as_usize()?;
                let red_masks = parse_u64_array(req_field(obj, "red_masks")?)?;
                let red_edge_minimal = match obj.get("red_edge_minimal") {
                    Some(v) => Some(v.as_bool()?),
                    None => None,
                };
                Ok(Witness::Ramsey(RamseyWitness {
                    n,
                    s,
                    t,
                    red_masks,
                    red_edge_minimal,
                    meta,
                }))
            }
            "sidon" => {
                check_allowed_keys(
                    obj,
                    &[
                        "schema_version",
                        "mode",
                        "universe",
                        "target",
                        "points",
                        "maximal",
                        "search",
                    ],
                )?;
                let universe = req_field(obj, "universe")?.as_usize()?;
                let target = req_field(obj, "target")?.as_usize()?;
                let points = parse_usize_array(req_field(obj, "points")?)?;
                let maximal = match obj.get("maximal") {
                    Some(v) => Some(v.as_bool()?),
                    None => None,
                };
                Ok(Witness::Sidon(SidonWitness {
                    universe,
                    target,
                    points,
                    maximal,
                    meta,
                }))
            }
            other => Err(format!("unknown witness mode {other:?}")),
        }
    }
}

fn usize_to_json(v: usize) -> JsonValue {
    match i64::try_from(v) {
        Ok(n) => JsonValue::Int(n),
        Err(_) => JsonValue::String(v.to_string()),
    }
}

fn parse_usize_flex(val: &JsonValue) -> Result<usize, String> {
    let n = parse_u64_flex(val)?;
    usize::try_from(n).map_err(|_| format!("integer {n} overflows usize"))
}

impl SearchMeta {
    pub fn to_json(&self) -> JsonValue {
        let mut obj = BTreeMap::new();
        if self.seed <= i64::MAX as u64 {
            obj.insert("seed".to_string(), JsonValue::Int(self.seed as i64));
        } else {
            obj.insert("seed".to_string(), JsonValue::String(self.seed.to_string()));
        }
        obj.insert("max_steps".to_string(), usize_to_json(self.max_steps));
        obj.insert("steps".to_string(), usize_to_json(self.steps));
        obj.insert("restarts".to_string(), usize_to_json(self.restarts));
        obj.insert("shrunk".to_string(), JsonValue::Bool(self.shrunk));
        JsonValue::Object(obj)
    }

    pub fn from_json(val: &JsonValue) -> Result<Self, String> {
        let obj = val.as_object()?;
        check_allowed_keys(obj, &["seed", "max_steps", "steps", "restarts", "shrunk"])?;
        let seed = parse_u64_flex(req_field(obj, "seed")?)?;
        let max_steps = parse_usize_flex(req_field(obj, "max_steps")?)?;
        let steps = parse_usize_flex(req_field(obj, "steps")?)?;
        let restarts = parse_usize_flex(req_field(obj, "restarts")?)?;
        let shrunk = req_field(obj, "shrunk")?.as_bool()?;
        Ok(Self {
            seed,
            max_steps,
            steps,
            restarts,
            shrunk,
        })
    }
}

fn req_field<'a>(obj: &'a BTreeMap<String, JsonValue>, key: &str) -> Result<&'a JsonValue, String> {
    obj.get(key)
        .ok_or_else(|| format!("missing required field {key:?}"))
}

fn check_allowed_keys(obj: &BTreeMap<String, JsonValue>, allowed: &[&str]) -> Result<(), String> {
    for key in obj.keys() {
        if !allowed.contains(&key.as_str()) {
            return Err(format!("unknown field {key:?}"));
        }
    }
    Ok(())
}

fn parse_usize_array(val: &JsonValue) -> Result<Vec<usize>, String> {
    let arr = val.as_array()?;
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        out.push(item.as_usize()?);
    }
    Ok(out)
}

fn parse_u64_flex(val: &JsonValue) -> Result<u64, String> {
    match val {
        JsonValue::Int(i) if *i >= 0 => Ok(*i as u64),
        JsonValue::String(s) => s
            .parse::<u64>()
            .map_err(|_| format!("invalid u64 string {s:?}")),
        _ => Err("expected non-negative integer or decimal u64 string".to_string()),
    }
}

fn parse_u64_array(val: &JsonValue) -> Result<Vec<u64>, String> {
    let arr = val.as_array()?;
    let mut out = Vec::with_capacity(arr.len());
    for item in arr {
        out.push(parse_u64_flex(item)?);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn search_meta_large_usize_roundtrip() {
        let meta = SearchMeta {
            seed: u64::MAX,
            max_steps: usize::MAX,
            steps: 12,
            restarts: 3,
            shrunk: true,
        };
        let encoded = meta.to_json().to_pretty_string();
        let parsed = parse_json(&encoded).expect("parse SearchMeta JSON");
        let decoded = SearchMeta::from_json(&parsed).expect("decode SearchMeta");
        assert_eq!(decoded, meta);
    }
}
