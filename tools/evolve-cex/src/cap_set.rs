//! Incremental-conflict tabu search and exact verifier for 3-AP-free cap sets in F_3^d.
//!
//! Points in F_3^d are encoded in base 3 as integers `0 .. 3^d - 1`.
//! Three distinct points `x, y, z` are collinear (form an affine line / 3-AP in F_3^d)
//! iff `x + y + z = 0 (mod 3)` coordinatewise, equivalently `z = third_point(d, x, y)`.

use crate::rng::Rng;

pub const MAX_CAP_DIM: usize = 10;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CapSetConfig {
    pub dim: usize,
    pub target: usize,
    pub seed: u64,
    pub max_steps: usize,
    pub shrink: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CapSetSearchOutcome {
    pub points: Vec<usize>,
    pub steps: usize,
    pub restarts: usize,
    pub conflicts: usize,
    pub shrunk: bool,
    pub maximal: Option<bool>,
}

/// Computes `3^dim` with overflow checking.
pub fn pow3(dim: usize) -> Result<usize, String> {
    if dim == 0 || dim > MAX_CAP_DIM {
        return Err(format!(
            "cap-set dim must be in 1..={MAX_CAP_DIM}, got {dim}"
        ));
    }
    let mut n: usize = 1;
    for _ in 0..dim {
        n = n
            .checked_mul(3)
            .ok_or_else(|| "3^dim overflow".to_string())?;
    }
    Ok(n)
}

/// Computes the unique third point `z` in F_3^d such that `x + y + z = 0 (mod 3)`.
#[inline]
pub fn third_point(dim: usize, mut x: usize, mut y: usize) -> usize {
    let mut z = 0usize;
    let mut place = 1usize;
    for _ in 0..dim {
        let cx = x % 3;
        let cy = y % 3;
        let cz = (6 - cx - cy) % 3;
        z += cz * place;
        x /= 3;
        y /= 3;
        place *= 3;
    }
    z
}

struct ThirdTable {
    dim: usize,
    n: usize,
    flat: Vec<u16>,
}

impl ThirdTable {
    fn new(dim: usize, n: usize) -> Self {
        // Precompute full table when n <= 729 (dim <= 6; at most ~1 MB).
        let flat = if n <= 729 {
            let mut tbl = vec![0u16; n * n];
            for x in 0..n {
                let row = x * n;
                for y in 0..n {
                    tbl[row + y] = third_point(dim, x, y) as u16;
                }
            }
            tbl
        } else {
            Vec::new()
        };
        Self { dim, n, flat }
    }

    #[inline]
    fn get(&self, x: usize, y: usize) -> usize {
        if !self.flat.is_empty() {
            self.flat[x * self.n + y] as usize
        } else {
            third_point(self.dim, x, y)
        }
    }
}

struct CapState<'a> {
    table: &'a ThirdTable,
    in_set: Vec<bool>,
    set_elems: Vec<usize>,
    out_elems: Vec<usize>,
    /// `line_deg[u]` is the number of unordered pairs `{x, y} subset S \ {u}`
    /// such that `x + y + u = 0 (mod 3)`.
    line_deg: Vec<u32>,
    conflicts: usize,
}

impl<'a> CapState<'a> {
    fn new(table: &'a ThirdTable) -> Self {
        let n = table.n;
        Self {
            table,
            in_set: vec![false; n],
            set_elems: Vec::new(),
            out_elems: (0..n).collect(),
            line_deg: vec![0; n],
            conflicts: 0,
        }
    }

    fn reset_from_subset(&mut self, subset: &[usize]) {
        let n = self.table.n;
        self.in_set.fill(false);
        self.line_deg.fill(0);
        self.set_elems.clear();
        self.out_elems.clear();
        self.conflicts = 0;

        for &x in subset {
            self.add_point(x);
        }
        for u in 0..n {
            if !self.in_set[u] {
                self.out_elems.push(u);
            }
        }
    }

    /// Adds `a` (currently outside `S`) and updates `line_deg` and `conflicts` incrementally.
    fn add_point(&mut self, a: usize) {
        debug_assert!(!self.in_set[a]);
        self.conflicts += self.line_deg[a] as usize;
        for &x in &self.set_elems {
            let z = self.table.get(a, x);
            self.line_deg[z] += 1;
        }
        self.in_set[a] = true;
        self.set_elems.push(a);
    }

    /// Removes `r` at index `pos` in `set_elems` and updates `line_deg` and `conflicts` incrementally.
    fn remove_point_at(&mut self, pos: usize) -> usize {
        let r = self.set_elems.swap_remove(pos);
        self.in_set[r] = false;
        self.conflicts -= self.line_deg[r] as usize;
        for &x in &self.set_elems {
            let z = self.table.get(r, x);
            self.line_deg[z] -= 1;
        }
        r
    }

    /// Evaluates the exact conflict delta of swapping `r` (in `S`) out and `a` (outside `S`) in, in O(1).
    #[inline]
    fn swap_delta(&self, r: usize, a: usize) -> isize {
        let shared = usize::from(self.in_set[self.table.get(r, a)]);
        (self.line_deg[a] as isize - shared as isize) - (self.line_deg[r] as isize)
    }

    /// Performs swap of `set_elems[r_pos]` out and `out_elems[a_pos]` in.
    fn apply_swap(&mut self, r_pos: usize, a_pos: usize) {
        let a = self.out_elems.swap_remove(a_pos);
        let r = self.remove_point_at(r_pos);
        self.add_point(a);
        self.out_elems.push(r);
    }
}

/// Runs deterministic seeded tabu/local search for a `target`-point cap set in `F_3^dim`.
pub fn search_cap_set(cfg: &CapSetConfig) -> Result<CapSetSearchOutcome, String> {
    let n = pow3(cfg.dim)?;
    if cfg.target == 0 || cfg.target > n {
        return Err(format!(
            "cap-set target must be in 1..={n} for dim={}, got {}",
            cfg.dim, cfg.target
        ));
    }

    let table = ThirdTable::new(cfg.dim, n);
    let mut rng = Rng::from_seed(cfg.seed);
    let mut state = CapState::new(&table);
    let mut tabu_until = vec![0usize; n];

    let mut order: Vec<usize> = (0..n).collect();
    let mut best_points = Vec::new();
    let mut best_conflicts = usize::MAX;
    let mut steps_done = 0usize;
    let mut restarts = 0usize;

    let stagnation_limit = (cfg.target * 25).max(200);
    let mut steps_since_best = 0usize;

    let init_greedy_padded = |rng: &mut Rng, order: &mut [usize], state: &mut CapState| {
        rng.shuffle(order);
        let mut chosen = Vec::with_capacity(cfg.target);
        let mut remaining = Vec::with_capacity(n);
        // Greedy zero-conflict prefix first, then pad to target size.
        state.reset_from_subset(&[]);
        for &u in order.iter() {
            if chosen.len() < cfg.target && state.line_deg[u] == 0 {
                state.add_point(u);
                chosen.push(u);
            } else {
                remaining.push(u);
            }
        }
        let mut rem_idx = 0usize;
        while chosen.len() < cfg.target && rem_idx < remaining.len() {
            chosen.push(remaining[rem_idx]);
            rem_idx += 1;
        }
        state.reset_from_subset(&chosen);
    };

    init_greedy_padded(&mut rng, &mut order, &mut state);
    if state.conflicts < best_conflicts {
        best_conflicts = state.conflicts;
        best_points = state.set_elems.clone();
    }

    let tenure_base = (cfg.target / 3).max(4);
    let tenure_span = (cfg.target / 3).max(4);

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
        let mut best_delta = isize::MAX;
        let mut best_move: Option<(usize, usize)> = None;
        let mut tie_count = 0usize;

        for (r_pos, &r) in state.set_elems.iter().enumerate() {
            // Focus on points involved in conflicts unless we have no conflicting points
            // (which cannot happen while state.conflicts > 0).
            if state.line_deg[r] == 0 {
                continue;
            }
            for (a_pos, &a) in state.out_elems.iter().enumerate() {
                let delta = state.swap_delta(r, a);
                let new_conf = (state.conflicts as isize + delta) as usize;
                let is_tabu = tabu_until[r] > steps_done || tabu_until[a] > steps_done;
                let aspiration = new_conf < best_conflicts;
                if is_tabu && !aspiration {
                    continue;
                }
                if delta < best_delta {
                    best_delta = delta;
                    best_move = Some((r_pos, a_pos));
                    tie_count = 1;
                } else if delta == best_delta {
                    tie_count += 1;
                    if rng.gen_range(tie_count) == 0 {
                        best_move = Some((r_pos, a_pos));
                    }
                }
            }
        }

        // Fallback if all conflicting swaps were tabu: pick best swap ignoring tabu.
        if best_move.is_none() {
            for (r_pos, &r) in state.set_elems.iter().enumerate() {
                if state.line_deg[r] == 0 {
                    continue;
                }
                for (a_pos, &a) in state.out_elems.iter().enumerate() {
                    let delta = state.swap_delta(r, a);
                    if delta < best_delta {
                        best_delta = delta;
                        best_move = Some((r_pos, a_pos));
                        tie_count = 1;
                    } else if delta == best_delta {
                        tie_count += 1;
                        if rng.gen_range(tie_count) == 0 {
                            best_move = Some((r_pos, a_pos));
                        }
                    }
                }
            }
        }

        if let Some((r_pos, a_pos)) = best_move {
            let r = state.set_elems[r_pos];
            let a = state.out_elems[a_pos];
            state.apply_swap(r_pos, a_pos);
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
        maximal = Some(is_maximal_cap_set(cfg.dim, &best_points)?);
    }

    Ok(CapSetSearchOutcome {
        points: best_points,
        steps: steps_done,
        restarts,
        conflicts: best_conflicts,
        shrunk,
        maximal,
    })
}

/// Checks whether a valid cap set `points` is maximal in `F_3^dim` (every point outside
/// completes a collinear triple with two points in `points`).
pub fn is_maximal_cap_set(dim: usize, points: &[usize]) -> Result<bool, String> {
    let n = pow3(dim)?;
    let mut blocked = vec![false; n];
    for &p in points {
        if p >= n {
            return Err(format!("point {p} out of range 0..{n}"));
        }
        blocked[p] = true;
    }
    for i in 0..points.len() {
        for j in (i + 1)..points.len() {
            blocked[third_point(dim, points[i], points[j])] = true;
        }
    }
    Ok(blocked.into_iter().all(|b| b))
}

/// Independent exact verifier for a cap-set witness.
/// Checks:
/// 1. `dim` in bounds and `target > 0`.
/// 2. `points.len() == target`.
/// 3. Strictly sorted, distinct, and every point `< 3^dim`.
/// 4. No three distinct points `x, y, z` in `points` satisfy `x + y + z = 0 (mod 3)`.
/// 5. If `claim_maximal == Some(true)`, verifies maximality in `F_3^dim`.
pub fn verify_cap_set(
    dim: usize,
    target: usize,
    points: &[usize],
    claim_maximal: Option<bool>,
) -> Result<(), String> {
    let n = pow3(dim)?;
    if target == 0 || target > n {
        return Err(format!("invalid cap-set target {target} for dim={dim}"));
    }
    if points.len() != target {
        return Err(format!(
            "cap-set size mismatch: expected {target}, got {}",
            points.len()
        ));
    }
    let mut present = vec![false; n];
    for (idx, &p) in points.iter().enumerate() {
        if p >= n {
            return Err(format!("cap-set point {p} out of range 0..{n}"));
        }
        if idx > 0 && points[idx - 1] >= p {
            return Err(format!(
                "cap-set points must be strictly increasing (found {} then {})",
                points[idx - 1],
                p
            ));
        }
        present[p] = true;
    }
    for i in 0..points.len() {
        for j in (i + 1)..points.len() {
            let z = third_point(dim, points[i], points[j]);
            if present[z] {
                return Err(format!(
                    "collinear triple found in F_3^{dim}: ({}, {}, {})",
                    points[i], points[j], z
                ));
            }
        }
    }
    if let Some(expected_max) = claim_maximal {
        let actual = is_maximal_cap_set(dim, points)?;
        if actual != expected_max {
            return Err(format!(
                "cap-set maximality mismatch: claimed {expected_max}, actual {actual}"
            ));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn third_point_involution() {
        for x in 0..27 {
            for y in 0..27 {
                let z = third_point(3, x, y);
                assert_eq!(third_point(3, x, z), y);
                assert_eq!(third_point(3, y, z), x);
            }
        }
    }

    #[test]
    fn finds_20_cap_in_f3_4_and_rejects_collinear_triple() {
        let cfg = CapSetConfig {
            dim: 4,
            target: 20,
            seed: 42,
            max_steps: 500_000,
            shrink: true,
        };
        let out = search_cap_set(&cfg).unwrap();
        assert_eq!(out.conflicts, 0);
        assert_eq!(out.points.len(), 20);
        assert_eq!(out.maximal, Some(true));
        verify_cap_set(4, 20, &out.points, out.maximal).unwrap();

        // Negative control: collinear triple {0, 1, 2} in F_3^4.
        let mut bad = out.points.clone();
        for p in [0usize, 1, 2] {
            if !bad.contains(&p) {
                bad.push(p);
            }
        }
        bad.sort_unstable();
        assert!(verify_cap_set(4, bad.len(), &bad, None).is_err());
    }
}
