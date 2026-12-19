//! Compiled Rust Evolutionary / Tabu Counterexample Synthesizer with incremental
//! conflict updates, minimal-witness shrinking, and standalone bare `Init`
//! Lean 4.36.0 `decide +kernel` proof emission.

pub mod cap_set;
pub mod json;
pub mod lean;
pub mod ramsey;
pub mod rng;
pub mod sidon;
pub mod witness;
