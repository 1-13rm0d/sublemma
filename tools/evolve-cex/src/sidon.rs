//! Incremental-conflict tabu search and exact verifier for Sidon (B_2) sets in `{0, ..., N-1}`.
//!
//! A subset `S` of `{0, ..., N-1}` is a Sidon set iff all unordered pairwise sums
//! `a + b` (`a <= b`, `a, b in S`) are distinct.

use crate::rng::Rng;

pub const MAX_SIDON_UNIVERSE: usize = 100_000;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SidonConfig {
    pub universe: usize,
    pub target: usize,
    pub seed: u64,
    pub max_steps: usize,
    pub shrink: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SidonSearchOutcome {
    pub points: Vec<usize>,
    pub steps: usize,
    pub restarts: usize,
    pub conflicts: usize,
    pub shrunk: bool,
    pub maximal: Option<bool>,
}

struct SidonState {
    universe: usize,
    in_set: Vec<bool>,
    set_elems: Vec<usize>,
    out_elems: Vec<usize>,
    /// `sum_count[s]` is the number of unordered pairs `{a, b}` (`a <= b`) in `S` with `a + b == s`.
    sum_count: Vec<u32>,
    conflicts: usize,
}

impl SidonState {
    fn new(universe: usize) -> Self {
        Self {
            universe,
            in_set: vec![false; universe],
            set_elems: Vec::new(),
            out_elems: (0..universe).collect(),
            sum_count: vec![0u32; 2 * universe],
            conflicts: 0,
        }
    }

    fn reset_from_subset(&mut self, subset: &[usize]) {
        self.in_set.fill(false);
        self.sum_count.fill(0);
        self.set_elems.clear();
        self.out_elems.clear();
        self.conflicts = 0;

        for &x in subset {
            self.add_point(x);
        }
        for u in 0..self.universe {
            if !self.in_set[u] {
                self.out_elems.push(u);
            }
        }
    }

    fn add_point(&mut self, a: usize) {
        debug_assert!(!self.in_set[a]);
        for &x in &self.set_elems {
            let s = a + x;
            self.conflicts += self.sum_count[s] as usize;
            self.sum_count[s] += 1;
        }
        let s2 = 2 * a;
        self.conflicts += self.sum_count[s2] as usize;
        self.sum_count[s2] += 1;
        self.in_set[a] = true;
        self.set_elems.push(a);
    }

    fn remove_point_at(&mut self, pos: usize) -> usize {
        let r = self.set_elems.swap_remove(pos);
        self.in_set[r] = false;
        let s2 = 2 * r;
        self.sum_count[s2] -= 1;
        self.conflicts -= self.sum_count[s2] as usize;
        for &x in &self.set_elems {
            let s = r + x;
            self.sum_count[s] -= 1;
            self.conflicts -= self.sum_count[s] as usize;
        }
        r
    }

    /// Number of pairwise-sum collisions involving `r` (currently in `S`).
    fn point_conflicts(&self, r: usize) -> usize {
        let mut c = 0usize;
        for &x in &self.set_elems {
            let s = r + x;
            if self.sum_count[s] > 1 {
                c += (self.sum_count[s] - 1) as usize;
            }
        }
        c
    }

    /// Exact conflict delta for adding `a` (not in `S`) to the current set, without mutating.
    fn add_delta(&self, a: usize) -> usize {
        let mut delta = self.sum_count[2 * a] as usize;
        for &x in &self.set_elems {
            // Note: all sums `a + x` for distinct `x in S` are distinct from each other
            // and distinct from `2 * a` because `a not in S`.
            delta += self.sum_count[a + x] as usize;
        }
        delta
    }
}

/// Runs deterministic seeded incremental-conflict tabu search for a Sidon set of size `target`
/// in `{0, ..., universe - 1}`.
pub fn search_sidon(cfg: &SidonConfig) -> Result<SidonSearchOutcome, String> {
    if cfg.universe < 2 || cfg.universe > MAX_SIDON_UNIVERSE {
        return Err(format!(
            "sidon universe must be in 2..={MAX_SIDON_UNIVERSE}, got {}",
            cfg.universe
        ));
    }
    if cfg.target == 0 || cfg.target > cfg.universe {
        return Err(format!(
            "sidon target must be in 1..={}, got {}",
            cfg.universe, cfg.target
        ));
    }

    let mut rng = Rng::from_seed(cfg.seed);
    let mut state = SidonState::new(cfg.universe);
    let mut tabu_until = vec![0usize; cfg.universe];
    let mut order: Vec<usize> = (0..cfg.universe).collect();

    let mut best_points = Vec::new();
    let mut best_conflicts = usize::MAX;
    let mut steps_done = 0usize;
    let mut restarts = 0usize;
    let mut steps_since_best = 0usize;

    let stagnation_limit = (cfg.target * 40).max(300);

    let init_greedy_padded = |rng: &mut Rng, order: &mut [usize], state: &mut SidonState| {
        rng.shuffle(order);
        let mut chosen = Vec::with_capacity(cfg.target);
        let mut remaining = Vec::with_capacity(cfg.universe);
        state.reset_from_subset(&[]);
        for &u in order.iter() {
            if chosen.len() < cfg.target && state.add_delta(u) == 0 {
                state.add_point(u);
                chosen.push(u);
            } else {
                remaining.push(u);
            }
        }
        let mut idx = 0usize;
        while chosen.len() < cfg.target && idx < remaining.len() {
            chosen.push(remaining[idx]);
            idx += 1;
        }
        state.reset_from_subset(&chosen);
    };

    init_greedy_padded(&mut rng, &mut order, &mut state);
    if state.conflicts < best_conflicts {
        best_conflicts = state.conflicts;
        best_points = state.set_elems.clone();
    }

    let tenure_base = (cfg.target / 2).max(4);
    let tenure_span = (cfg.target / 2).max(4);

    while best_conflicts > 0 && steps_done < cfg.max_steps {
        if steps_since_best >= stagnation_limit {
            restarts += 1;
            steps_since_best = 0;
            tabu_until.fill(0);
            init_greedy_padded(&mut rng, &mut order, &mut state);
            if state.conflicts < best_conflicts {
                best_conflicts = state.conflicts;
                best_points = state.set_elems.clone();
                if best_conflicts == 0 {
                    break;
                }
            }
        }

        steps_done += 1;

        // Collect conflicting elements in S.
        let mut conflicting_pos = Vec::new();
        for (pos, &r) in state.set_elems.iter().enumerate() {
            if state.point_conflicts(r) > 0 {
                conflicting_pos.push(pos);
            }
        }
        if conflicting_pos.is_empty() {
            break;
        }

        // Pick a conflicting element to remove (preferring highest conflict, randomized tie-break).
        let mut best_r_pos = conflicting_pos[0];
        let mut best_r_conf = 0usize;
        let mut r_ties = 0usize;
        for &pos in &conflicting_pos {
            let r = state.set_elems[pos];
            let c = state.point_conflicts(r);
            if c > best_r_conf {
                best_r_conf = c;
                best_r_pos = pos;
                r_ties = 1;
            } else if c == best_r_conf {
                r_ties += 1;
                if rng.gen_range(r_ties) == 0 {
                    best_r_pos = pos;
                }
            }
        }

        // Temporarily remove `r` to evaluate all candidate replacements `a` in O(k) each.
        let r = state.remove_point_at(best_r_pos);
        let conf_after_remove = state.conflicts;

        let mut best_a_pos = None;
        let mut best_new_conf = usize::MAX;
        let mut a_ties = 0usize;

        for (a_pos, &a) in state.out_elems.iter().enumerate() {
            let new_conf = conf_after_remove + state.add_delta(a);
            let is_tabu = tabu_until[a] > steps_done || tabu_until[r] > steps_done;
            let aspiration = new_conf < best_conflicts;
            if is_tabu && !aspiration {
                continue;
            }
            if new_conf < best_new_conf {
                best_new_conf = new_conf;
                best_a_pos = Some(a_pos);
                a_ties = 1;
            } else if new_conf == best_new_conf {
                a_ties += 1;
                if rng.gen_range(a_ties) == 0 {
                    best_a_pos = Some(a_pos);
                }
            }
        }

        if best_a_pos.is_none() {
            for (a_pos, &a) in state.out_elems.iter().enumerate() {
                let new_conf = conf_after_remove + state.add_delta(a);
                if new_conf < best_new_conf {
                    best_new_conf = new_conf;
                    best_a_pos = Some(a_pos);
                    a_ties = 1;
                } else if new_conf == best_new_conf {
                    a_ties += 1;
                    if rng.gen_range(a_ties) == 0 {
                        best_a_pos = Some(a_pos);
                    }
                }
            }
        }

        if let Some(a_pos) = best_a_pos {
            let a = state.out_elems.swap_remove(a_pos);
            state.add_point(a);
            state.out_elems.push(r);
            let tenure = tenure_base + rng.gen_range(tenure_span);
            tabu_until[r] = steps_done + tenure;
            tabu_until[a] = steps_done + tenure;

            if state.conflicts < best_conflicts {
                best_conflicts = state.conflicts;
                best_points = state.set_elems.clone();
                steps_since_best = 0;
            } else {
                steps_since_best += 1;
            }
        } else {
            // Put `r` back and stop.
            state.add_point(r);
            break;
        }
    }

    best_points.sort_unstable();
    let mut shrunk = false;
    let mut maximal = None;

    if best_conflicts == 0 && cfg.shrink {
        while best_points.len() > cfg.target {
            best_points.pop();
            shrunk = true;
        }
        maximal = Some(is_maximal_sidon(cfg.universe, &best_points)?);
    }

    Ok(SidonSearchOutcome {
        points: best_points,
        steps: steps_done,
        restarts,
        conflicts: best_conflicts,
        shrunk,
        maximal,
    })
}

/// Checks whether a valid Sidon set `points` is maximal in `{0, ..., universe - 1}`.
pub fn is_maximal_sidon(universe: usize, points: &[usize]) -> Result<bool, String> {
    let mut present = vec![false; universe];
    let mut sums = vec![false; 2 * universe];
    for &p in points {
        if p >= universe {
            return Err(format!("sidon point {p} out of range 0..{universe}"));
        }
        present[p] = true;
    }
    for i in 0..points.len() {
        for j in i..points.len() {
            sums[points[i] + points[j]] = true;
        }
    }
    for u in 0..universe {
        if present[u] {
            continue;
        }
        let mut collides = sums[2 * u];
        if !collides {
            for &x in points {
                if sums[u + x] {
                    collides = true;
                    break;
                }
            }
        }
        if !collides {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Independent exact verifier for a Sidon (`B_2`) witness.
pub fn verify_sidon(
    universe: usize,
    target: usize,
    points: &[usize],
    claim_maximal: Option<bool>,
) -> Result<(), String> {
    if !(2..=MAX_SIDON_UNIVERSE).contains(&universe) {
        return Err(format!(
            "invalid sidon universe {universe} (expected 2..={MAX_SIDON_UNIVERSE})"
        ));
    }
    if target == 0 || target > universe {
        return Err(format!(
            "invalid sidon target {target} for universe {universe}"
        ));
    }
    if points.len() != target {
        return Err(format!(
            "sidon size mismatch: expected {target}, got {}",
            points.len()
        ));
    }
    for (idx, &p) in points.iter().enumerate() {
        if p >= universe {
            return Err(format!("sidon point {p} out of range 0..{universe}"));
        }
        if idx > 0 && points[idx - 1] >= p {
            return Err(format!(
                "sidon points must be strictly increasing (found {} then {})",
                points[idx - 1],
                p
            ));
        }
    }

    let mut seen_sum: Vec<Option<(usize, usize)>> = vec![None; 2 * universe];
    for i in 0..points.len() {
        for j in i..points.len() {
            let s = points[i] + points[j];
            if let Some((a, b)) = seen_sum[s] {
                return Err(format!(
                    "duplicate pairwise sum {s}: ({a} + {b}) == ({} + {})",
                    points[i], points[j]
                ));
            }
            seen_sum[s] = Some((points[i], points[j]));
        }
    }

    if let Some(expected_max) = claim_maximal {
        let actual = is_maximal_sidon(universe, points)?;
        if actual != expected_max {
            return Err(format!(
                "sidon maximality mismatch: claimed {expected_max}, actual {actual}"
            ));
        }
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finds_sidon_set_and_rejects_duplicate_sum() {
        let cfg = SidonConfig {
            universe: 100,
            target: 11,
            seed: 42,
            max_steps: 50_000,
            shrink: true,
        };
        let out = search_sidon(&cfg).unwrap();
        assert_eq!(out.conflicts, 0);
        assert_eq!(out.points.len(), 11);
        verify_sidon(100, 11, &out.points, out.maximal).unwrap();

        // Negative control: 0 + 3 == 1 + 2.
        let bad = vec![0, 1, 2, 3];
        assert!(verify_sidon(10, 4, &bad, None).is_err());
    }
}
