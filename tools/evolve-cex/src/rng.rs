//! Deterministic seeded PRNG (`SplitMix64` seeding `Xoshiro256**`).
//!
//! All sampling helpers use exact rejection sampling so results are
//! platform-independent and reproducible for a given `u64` seed.

#[derive(Clone, Debug)]
pub struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    pub fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    pub fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
}

#[derive(Clone, Debug)]
pub struct Rng {
    s: [u64; 4],
}

impl Rng {
    pub fn from_seed(seed: u64) -> Self {
        let mut sm = SplitMix64::new(seed);
        let mut s = [0u64; 4];
        for slot in &mut s {
            *slot = sm.next_u64();
        }
        // Xoshiro256** must not start in the all-zero state.
        if s == [0, 0, 0, 0] {
            s[0] = 0x9e37_79b9_7f4a_7c15;
        }
        Self { s }
    }

    #[inline]
    pub fn next_u64(&mut self) -> u64 {
        let result = self.s[1].wrapping_mul(5).rotate_left(7).wrapping_mul(9);
        let t = self.s[1] << 17;

        self.s[2] ^= self.s[0];
        self.s[3] ^= self.s[1];
        self.s[1] ^= self.s[2];
        self.s[0] ^= self.s[3];

        self.s[2] ^= t;
        self.s[3] = self.s[3].rotate_left(45);

        result
    }

    /// Uniform integer in `[0, bound)` using unbiased rejection sampling.
    #[inline]
    pub fn gen_range(&mut self, bound: usize) -> usize {
        assert!(bound > 0, "gen_range bound must be > 0");
        let bound_u64 = bound as u64;
        let zone = u64::MAX - (u64::MAX % bound_u64);
        loop {
            let v = self.next_u64();
            if v < zone {
                return (v % bound_u64) as usize;
            }
        }
    }

    /// Returns `true` with probability `num / den`.
    #[inline]
    pub fn gen_ratio(&mut self, num: u64, den: u64) -> bool {
        assert!(den > 0 && num <= den, "invalid ratio");
        if num == 0 {
            return false;
        }
        if num == den {
            return true;
        }
        let zone = u64::MAX - (u64::MAX % den);
        loop {
            let v = self.next_u64();
            if v < zone {
                return (v % den) < num;
            }
        }
    }

    /// Fisher-Yates shuffle.
    pub fn shuffle<T>(&mut self, slice: &mut [T]) {
        for i in (1..slice.len()).rev() {
            let j = self.gen_range(i + 1);
            slice.swap(i, j);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn deterministic_sequence() {
        let mut a = Rng::from_seed(42);
        let mut b = Rng::from_seed(42);
        for _ in 0..1000 {
            assert_eq!(a.next_u64(), b.next_u64());
        }
    }

    #[test]
    fn zero_seed_nonzero_output() {
        let mut rng = Rng::from_seed(0);
        let mut any_nonzero = false;
        for _ in 0..16 {
            if rng.next_u64() != 0 {
                any_nonzero = true;
            }
        }
        assert!(any_nonzero);
    }

    #[test]
    fn range_bounds_respected() {
        let mut rng = Rng::from_seed(7);
        for _ in 0..5000 {
            assert!(rng.gen_range(13) < 13);
        }
    }
}
