//! Incremental-conflict bitmask tabu search and exact verifier for (s, t)-Ramsey 2-colorings.
//!
//! Represents a symmetric 2-coloring of K_n using `u64` adjacency bitmasks (`n <= 64`).
//! Red edges are bit-set in `red_masks[u]`; blue edges are the complement off the diagonal.
//! Supports incremental clique-count deltas on single edge flips plus an optional
//! red-edge minimality shrink pass.

use crate::rng::Rng;

pub const MAX_RAMSEY_N: usize = 64;
pub const MAX_RAMSEY_SEARCH_CLIQUE: usize = 12;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RamseyConfig {
    pub n: usize,
    pub s: usize,
    pub t: usize,
    pub seed: u64,
    pub max_steps: usize,
    pub shrink: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RamseySearchOutcome {
    pub red_masks: Vec<u64>,
    pub steps: usize,
    pub restarts: usize,
    pub red_cliques: u64,
    pub blue_cliques: u64,
    pub shrunk_edges: usize,
    pub red_edge_minimal: Option<bool>,
}

/// Full vertex bitmask `(1 << n) - 1` safe for `n == 64`.
#[inline]
pub fn full_mask(n: usize) -> u64 {
    if n == 64 {
        u64::MAX
    } else {
        (1u64 << n) - 1
    }
}

/// Counts `k`-cliques inside vertex subset `cand` with respect to adjacency bitmasks `adj`.
#[inline]
pub fn count_cliques_in_mask(adj: &[u64], mut cand: u64, k: usize) -> u64 {
    match k {
        0 => 1,
        1 => cand.count_ones() as u64,
        2 => {
            let mut total = 0u64;
            while cand != 0 {
                let v = cand.trailing_zeros() as usize;
                cand &= cand - 1;
                total += (adj[v] & cand).count_ones() as u64;
            }
            total
        }
        3 => {
            let mut total = 0u64;
            while cand.count_ones() >= 3 {
                let v = cand.trailing_zeros() as usize;
                cand &= cand - 1;
                let mut c1 = adj[v] & cand;
                while c1.count_ones() >= 2 {
                    let w = c1.trailing_zeros() as usize;
                    c1 &= c1 - 1;
                    total += (adj[w] & c1).count_ones() as u64;
                }
            }
            total
        }
        _ => {
            let mut total = 0u64;
            while (cand.count_ones() as usize) >= k {
                let v = cand.trailing_zeros() as usize;
                cand &= cand - 1;
                let next = adj[v] & cand;
                if (next.count_ones() as usize) >= k - 1 {
                    total = total.saturating_add(count_cliques_in_mask(adj, next, k - 1));
                }
            }
            total
        }
    }
}

/// Counts total `k`-cliques in the entire `n`-vertex graph `adj`.
pub fn count_total_cliques(adj: &[u64], n: usize, k: usize) -> u64 {
    count_cliques_in_mask(adj, full_mask(n), k)
}

/// Returns `true` iff `adj` has at least one `k`-clique inside `cand` (early-exit).
pub fn has_clique_in_mask(adj: &[u64], mut cand: u64, k: usize) -> bool {
    match k {
        0 => true,
        1 => cand != 0,
        2 => {
            while cand != 0 {
                let v = cand.trailing_zeros() as usize;
                cand &= cand - 1;
                if (adj[v] & cand) != 0 {
                    return true;
                }
            }
            false
        }
        _ => {
            while (cand.count_ones() as usize) >= k {
                let v = cand.trailing_zeros() as usize;
                cand &= cand - 1;
                let next = adj[v] & cand;
                if (next.count_ones() as usize) >= k - 1 && has_clique_in_mask(adj, next, k - 1) {
                    return true;
                }
            }
            false
        }
    }
}

struct RamseyState {
    n: usize,
    s: usize,
    t: usize,
    red: Vec<u64>,
    blue: Vec<u64>,
    red_cliques: u64,
    blue_cliques: u64,
}

impl RamseyState {
    fn new_empty(n: usize, s: usize, t: usize) -> Self {
        Self {
            n,
            s,
            t,
            red: vec![0u64; n],
            blue: vec![0u64; n],
            red_cliques: 0,
            blue_cliques: 0,
        }
    }

    fn from_red_masks(n: usize, s: usize, t: usize, red: Vec<u64>) -> Self {
        let all = full_mask(n);
        let mut blue = vec![0u64; n];
        for u in 0..n {
            blue[u] = all ^ (1u64 << u) ^ red[u];
        }
        let red_cliques = count_total_cliques(&red, n, s);
        let blue_cliques = count_total_cliques(&blue, n, t);
        Self {
            n,
            s,
            t,
            red,
            blue,
            red_cliques,
            blue_cliques,
        }
    }

    #[inline]
    fn total_conflicts(&self) -> u64 {
        self.red_cliques + self.blue_cliques
    }

    /// Exact incremental `(delta_red, delta_blue)` for flipping edge `(u, v)`,
    /// pruning edges that cannot beat `best_delta` (and optionally requiring
    /// the edge to destroy at least one monochromatic clique).
    #[inline]
    fn flip_deltas_pruned(
        &self,
        u: usize,
        v: usize,
        best_delta: i64,
        conflict_only: bool,
    ) -> Option<(i64, i64)> {
        let is_red = (self.red[u] & (1u64 << v)) != 0;
        if is_red {
            let red_common = self.red[u] & self.red[v];
            let c_red = count_cliques_in_mask(&self.red, red_common, self.s - 2) as i64;
            if (conflict_only && c_red == 0) || -c_red > best_delta {
                return None;
            }
            let blue_common = self.blue[u] & self.blue[v];
            let c_blue = count_cliques_in_mask(&self.blue, blue_common, self.t - 2) as i64;
            Some((-c_red, c_blue))
        } else {
            let blue_common = self.blue[u] & self.blue[v];
            let c_blue = count_cliques_in_mask(&self.blue, blue_common, self.t - 2) as i64;
            if (conflict_only && c_blue == 0) || -c_blue > best_delta {
                return None;
            }
            let red_common = self.red[u] & self.red[v];
            let c_red = count_cliques_in_mask(&self.red, red_common, self.s - 2) as i64;
            Some((c_red, -c_blue))
        }
    }

    #[inline]
    fn flip_deltas(&self, u: usize, v: usize) -> (i64, i64) {
        self.flip_deltas_pruned(u, v, i64::MAX, false)
            .expect("unpruned bound i64::MAX always returns Some")
    }

    /// Flips edge `(u, v)` and updates `red`, `blue`, `red_cliques`, and `blue_cliques` incrementally.
    #[inline]
    fn apply_flip(&mut self, u: usize, v: usize, d_red: i64, d_blue: i64) {
        let bit_u = 1u64 << u;
        let bit_v = 1u64 << v;
        self.red[u] ^= bit_v;
        self.red[v] ^= bit_u;
        self.blue[u] ^= bit_v;
        self.blue[v] ^= bit_u;
        self.red_cliques = (self.red_cliques as i64 + d_red) as u64;
        self.blue_cliques = (self.blue_cliques as i64 + d_blue) as u64;
    }

    fn random_init(&mut self, rng: &mut Rng, use_circulant: bool) {
        let all = full_mask(self.n);
        self.red.fill(0);

        // Target red edge probability heuristic based on (s, t).
        let num = (self.s.saturating_sub(2) as u64).max(1);
        let den = (self.s.saturating_add(self.t).saturating_sub(4) as u64).max(2);

        if use_circulant && self.n >= 5 {
            let half = self.n / 2;
            let mut dists = vec![false; half + 1];
            for d in dists.iter_mut().take(half + 1).skip(1) {
                *d = rng.gen_ratio(num, den);
            }
            for u in 0..self.n {
                for v in (u + 1)..self.n {
                    let diff = v - u;
                    let d = diff.min(self.n - diff);
                    if dists[d] {
                        self.red[u] |= 1u64 << v;
                        self.red[v] |= 1u64 << u;
                    }
                }
            }
        } else {
            for u in 0..self.n {
                for v in (u + 1)..self.n {
                    if rng.gen_ratio(num, den) {
                        self.red[u] |= 1u64 << v;
                        self.red[v] |= 1u64 << u;
                    }
                }
            }
        }

        for u in 0..self.n {
            self.blue[u] = all ^ (1u64 << u) ^ self.red[u];
        }
        self.red_cliques = count_total_cliques(&self.red, self.n, self.s);
        self.blue_cliques = count_total_cliques(&self.blue, self.n, self.t);
    }
}

/// Runs deterministic seeded incremental-conflict tabu search for an `(s, t)`-Ramsey witness on `n` vertices.
pub fn search_ramsey(cfg: &RamseyConfig) -> Result<RamseySearchOutcome, String> {
    if !(2..=MAX_RAMSEY_N).contains(&cfg.n) {
        return Err(format!(
            "ramsey n must be in 2..={MAX_RAMSEY_N}, got {}",
            cfg.n
        ));
    }
    if !(2..=MAX_RAMSEY_SEARCH_CLIQUE).contains(&cfg.s)
        || !(2..=MAX_RAMSEY_SEARCH_CLIQUE).contains(&cfg.t)
    {
        return Err(format!(
            "ramsey search s and t must be in 2..={MAX_RAMSEY_SEARCH_CLIQUE}, got ({}, {})",
            cfg.s, cfg.t
        ));
    }

    let mut edges: Vec<(usize, usize)> = Vec::with_capacity(cfg.n * (cfg.n - 1) / 2);
    for u in 0..cfg.n {
        for v in (u + 1)..cfg.n {
            edges.push((u, v));
        }
    }
    let num_edges = edges.len();

    let mut rng = Rng::from_seed(cfg.seed);
    let mut state = RamseyState::new_empty(cfg.n, cfg.s, cfg.t);
    state.random_init(&mut rng, true);

    let mut best_red = state.red.clone();
    let mut best_red_cliques = state.red_cliques;
    let mut best_blue_cliques = state.blue_cliques;
    let mut best_conflicts = state.total_conflicts();

    let mut tabu_until = vec![0usize; num_edges];
    let mut steps_done = 0usize;
    let mut restarts = 0usize;
    let mut steps_since_best = 0usize;

    let stagnation_limit = (num_edges * 4).max(800);
    let tenure_base = (cfg.n / 4).max(3);
    let tenure_span = (cfg.n / 3).max(4);

    while best_conflicts > 0 && steps_done < cfg.max_steps {
        if steps_since_best >= stagnation_limit {
            restarts += 1;
            steps_since_best = 0;
            tabu_until.fill(0);
            state.random_init(&mut rng, restarts % 2 == 0);
            let conf = state.total_conflicts();
            if conf < best_conflicts {
                best_conflicts = conf;
                best_red = state.red.clone();
                best_red_cliques = state.red_cliques;
                best_blue_cliques = state.blue_cliques;
                if best_conflicts == 0 {
                    break;
                }
            }
        }

        steps_done += 1;
        let mut best_delta = i64::MAX;
        let mut best_idx = None;
        let mut best_d_red = 0i64;
        let mut best_d_blue = 0i64;
        let mut tie_count = 0usize;

        for (e_idx, &(u, v)) in edges.iter().enumerate() {
            let is_tabu = tabu_until[e_idx] > steps_done;
            let bound = if is_tabu {
                // Tabu moves can only be accepted via aspiration (`new_conf < best_conflicts`).
                let asp_delta = best_conflicts as i64 - state.total_conflicts() as i64 - 1;
                best_delta.min(asp_delta)
            } else {
                best_delta
            };
            let Some((d_red, d_blue)) = state.flip_deltas_pruned(u, v, bound, true) else {
                continue;
            };
            let delta = d_red + d_blue;
            if is_tabu && (state.total_conflicts() as i64 + delta) as u64 >= best_conflicts {
                continue;
            }
            if delta < best_delta {
                best_delta = delta;
                best_idx = Some(e_idx);
                best_d_red = d_red;
                best_d_blue = d_blue;
                tie_count = 1;
            } else if delta == best_delta {
                tie_count += 1;
                if rng.gen_range(tie_count) == 0 {
                    best_idx = Some(e_idx);
                    best_d_red = d_red;
                    best_d_blue = d_blue;
                }
            }
        }

        // Fallback if every edge is currently tabu.
        if best_idx.is_none() {
            for (e_idx, &(u, v)) in edges.iter().enumerate() {
                let (d_red, d_blue) = state.flip_deltas(u, v);
                let delta = d_red + d_blue;
                if delta < best_delta {
                    best_delta = delta;
                    best_idx = Some(e_idx);
                    best_d_red = d_red;
                    best_d_blue = d_blue;
                    tie_count = 1;
                } else if delta == best_delta {
                    tie_count += 1;
                    if rng.gen_range(tie_count) == 0 {
                        best_idx = Some(e_idx);
                        best_d_red = d_red;
                        best_d_blue = d_blue;
                    }
                }
            }
        }

        if let Some(e_idx) = best_idx {
            let (u, v) = edges[e_idx];
            state.apply_flip(u, v, best_d_red, best_d_blue);
            let tenure = tenure_base + rng.gen_range(tenure_span);
            tabu_until[e_idx] = steps_done + tenure;

            let conf = state.total_conflicts();
            if conf < best_conflicts {
                best_conflicts = conf;
                best_red = state.red.clone();
                best_red_cliques = state.red_cliques;
                best_blue_cliques = state.blue_cliques;
                steps_since_best = 0;
            } else {
                steps_since_best += 1;
            }
        } else {
            break;
        }
    }

    let mut shrunk_edges = 0usize;
    let mut red_edge_minimal = None;

    if best_conflicts == 0 && cfg.shrink {
        let mut s_state = RamseyState::from_red_masks(cfg.n, cfg.s, cfg.t, best_red);
        // Greedily flip red edges to blue if doing so introduces zero blue K_t cliques.
        // Flipping a red edge to blue can never create a red K_s clique.
        for &(u, v) in &edges {
            if (s_state.red[u] & (1u64 << v)) != 0 {
                let (d_red, d_blue) = s_state.flip_deltas(u, v);
                if d_red == 0 && d_blue == 0 {
                    s_state.apply_flip(u, v, d_red, d_blue);
                    shrunk_edges += 1;
                }
            }
        }
        best_red = s_state.red;
        red_edge_minimal = Some(is_red_edge_minimal(cfg.n, cfg.s, cfg.t, &best_red)?);
    }

    Ok(RamseySearchOutcome {
        red_masks: best_red,
        steps: steps_done,
        restarts,
        red_cliques: best_red_cliques,
        blue_cliques: best_blue_cliques,
        shrunk_edges,
        red_edge_minimal,
    })
}

/// Checks whether flipping any single red edge to blue creates a monochromatic blue `K_t`.
pub fn is_red_edge_minimal(
    n: usize,
    s: usize,
    t: usize,
    red_masks: &[u64],
) -> Result<bool, String> {
    verify_ramsey(n, s, t, red_masks, None)?;
    let all = full_mask(n);
    let mut blue = vec![0u64; n];
    for u in 0..n {
        blue[u] = all ^ (1u64 << u) ^ red_masks[u];
    }
    for u in 0..n {
        for v in (u + 1)..n {
            if (red_masks[u] & (1u64 << v)) != 0 {
                let common = blue[u] & blue[v];
                if !has_clique_in_mask(&blue, common, t - 2) {
                    return Ok(false);
                }
            }
        }
    }
    Ok(true)
}

/// Independent exact verifier for an `(s, t)`-Ramsey witness on `n` vertices.
pub fn verify_ramsey(
    n: usize,
    s: usize,
    t: usize,
    red_masks: &[u64],
    claim_red_edge_minimal: Option<bool>,
) -> Result<(), String> {
    if !(2..=MAX_RAMSEY_N).contains(&n) {
        return Err(format!(
            "invalid ramsey n={n} (expected 2..={MAX_RAMSEY_N})"
        ));
    }
    if s < 2 || t < 2 {
        return Err(format!(
            "invalid ramsey parameters s={s}, t={t} (expected >= 2)"
        ));
    }
    if red_masks.len() != n {
        return Err(format!(
            "ramsey red_masks length mismatch: expected {n}, got {}",
            red_masks.len()
        ));
    }
    let all = full_mask(n);
    for (u, &mask) in red_masks.iter().enumerate() {
        if (mask & !all) != 0 {
            return Err(format!("ramsey row {u} has bits outside 0..{n}"));
        }
        if (mask & (1u64 << u)) != 0 {
            return Err(format!("ramsey row {u} has self-loop bit set"));
        }
    }
    for u in 0..n {
        for v in (u + 1)..n {
            let uv = (red_masks[u] & (1u64 << v)) != 0;
            let vu = (red_masks[v] & (1u64 << u)) != 0;
            if uv != vu {
                return Err(format!("ramsey adjacency is asymmetric at edge ({u}, {v})"));
            }
        }
    }

    if has_clique_in_mask(red_masks, all, s) {
        return Err(format!("monochromatic red K_{s} found in {n}-vertex graph"));
    }
    let mut blue = vec![0u64; n];
    for u in 0..n {
        blue[u] = all ^ (1u64 << u) ^ red_masks[u];
    }
    if has_clique_in_mask(&blue, all, t) {
        return Err(format!(
            "monochromatic blue K_{t} found in {n}-vertex graph"
        ));
    }

    if let Some(expected_min) = claim_red_edge_minimal {
        let actual = is_red_edge_minimal(n, s, t, red_masks)?;
        if actual != expected_min {
            return Err(format!(
                "ramsey red_edge_minimal mismatch: claimed {expected_min}, actual {actual}"
            ));
        }
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finds_small_r33_and_r44_witnesses() {
        let cfg33 = RamseyConfig {
            n: 5,
            s: 3,
            t: 3,
            seed: 42,
            max_steps: 10_000,
            shrink: true,
        };
        let out33 = search_ramsey(&cfg33).unwrap();
        assert_eq!(out33.red_cliques, 0);
        assert_eq!(out33.blue_cliques, 0);
        verify_ramsey(5, 3, 3, &out33.red_masks, out33.red_edge_minimal).unwrap();

        let cfg44 = RamseyConfig {
            n: 17,
            s: 4,
            t: 4,
            seed: 42,
            max_steps: 200_000,
            shrink: false,
        };
        let out44 = search_ramsey(&cfg44).unwrap();
        assert_eq!(out44.red_cliques, 0);
        assert_eq!(out44.blue_cliques, 0);
        verify_ramsey(17, 4, 4, &out44.red_masks, None).unwrap();
    }

    #[test]
    fn rejects_oversized_clique_params() {
        let cfg = RamseyConfig {
            n: 24,
            s: usize::MAX,
            t: 5,
            seed: 42,
            max_steps: 10,
            shrink: false,
        };
        assert!(search_ramsey(&cfg).is_err());
    }

    #[test]
    fn large_n_t_zero_steps_does_not_enumerate_complete_kn() {
        let cfg = RamseyConfig {
            n: 40,
            s: 10,
            t: 10,
            seed: 42,
            max_steps: 0,
            shrink: false,
        };
        let out = search_ramsey(&cfg).expect("search_ramsey should return promptly");
        assert_eq!(out.steps, 0);
        assert_eq!(out.red_masks.len(), 40);
    }
}
