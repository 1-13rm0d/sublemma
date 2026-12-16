//! Six-input truth tables. Bit r is the function value on the input encoded by r.
pub const INPUTS: usize = 6;
pub type Permutation = [usize; INPUTS];
const IDENTITY: Permutation = [0, 1, 2, 3, 4, 5];

// Column i is 1 precisely on input rows where x[i] is 1.
const COLUMNS: [u64; INPUTS] = [
    0xaaaa_aaaa_aaaa_aaaa,
    0xcccc_cccc_cccc_cccc,
    0xf0f0_f0f0_f0f0_f0f0,
    0xff00_ff00_ff00_ff00,
    0xffff_0000_ffff_0000,
    0xffff_ffff_0000_0000,
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Mapping {
    /// Maps each output-table input index to its input index in the source table.
    pub target_to_source: Permutation,
    /// Take the Boolean dual: complement all inputs and the result.
    pub dual: bool,
}

impl Mapping {
    /// Evaluate each row independently of the orbit search.
    pub fn apply(self, source: u64) -> u64 {
        fn contributions(a: usize, b: usize, c: usize) -> [usize; 8] {
            [0, a, b, a | b, c, a | c, b | c, a | b | c]
        }

        let [a, b, c, d, e, f] = self.target_to_source.map(|input| 1usize << input);
        let low = contributions(a, b, c);
        let high = contributions(d, e, f);
        let (source, flip_inputs) = if self.dual {
            (!source, 63)
        } else {
            (source, 0)
        };
        let mut result = 0;
        for row in 0..64 {
            let source_row = (low[row & 7] | high[row >> 3]) ^ flip_inputs;
            let bit = (source >> source_row) & 1;
            result |= bit << row;
        }
        result
    }
}

#[derive(Clone, Copy)]
pub struct Canonical {
    pub word: u64,
    mapping: Mapping,
}

#[derive(Clone, Copy)]
struct SwapVisit {
    mask: u64,
    permutation: [u8; INPUTS],
    shift: u8,
    source_slot: u8,
}

const SWAP_VISITS: usize = 6 * 5 * 4 * 3 * 2 - 1;

const fn make_schedule() -> [SwapVisit; SWAP_VISITS] {
    let mut events = [SwapVisit {
        mask: 0,
        permutation: [0; INPUTS],
        shift: 0,
        source_slot: 0,
    }; SWAP_VISITS];
    let mut choices = [0; INPUTS - 1];
    let mut visit = 0;
    while visit < events.len() {
        // Advance the last available choice in the DFS order. Its next leaf
        // follows only identity choices after the pivot.
        let mut pivot = INPUTS - 2;
        while choices[pivot] == INPUTS - 1 - pivot {
            choices[pivot] = 0;
            pivot -= 1;
        }
        choices[pivot] += 1;

        let mut permutation = [0, 1, 2, 3, 4, 5];
        // The slots retain prefixes indexed by their number of actual swaps.
        let mut source_slot = 0;
        let mut level = 0;
        while level <= pivot {
            let other = level + choices[level];
            let previous = permutation[level];
            permutation[level] = permutation[other];
            permutation[other] = previous;
            if level < pivot && other != level {
                source_slot += 1;
            }
            level += 1;
        }
        let other = pivot + choices[pivot];
        events[visit] = SwapVisit {
            mask: COLUMNS[pivot] & !COLUMNS[other],
            permutation,
            shift: ((1usize << other) - (1usize << pivot)) as u8,
            source_slot,
        };
        visit += 1;
    }
    events
}

static SCHEDULE: [SwapVisit; SWAP_VISITS] = make_schedule();

pub fn canonical(original: u64) -> Canonical {
    struct Minimum {
        word: u64,
        dual_bound: u64,
        visit: usize,
        dual: bool,
    }

    fn consider(word: u64, visit: usize, best: &mut Minimum) {
        if word < best.word {
            best.word = word;
            best.visit = visit;
            best.dual = false;
            if cfg!(target_arch = "x86_64") {
                best.dual_bound = !word.reverse_bits();
            }
        }
        let dual = if cfg!(target_arch = "x86_64") {
            // The lowest differing bit in the untransformed words becomes the
            // highest differing bit after reversing. Complementing reverses order.
            let differing = word ^ best.dual_bound;
            (word & (differing & differing.wrapping_neg()) != 0).then(|| !word.reverse_bits())
        } else {
            let dual = !word.reverse_bits();
            (dual < best.word).then_some(dual)
        };
        if let Some(dual) = dual {
            best.word = dual;
            best.visit = visit;
            best.dual = true;
            if cfg!(target_arch = "x86_64") {
                best.dual_bound = word;
            }
        }
    }

    let mut best = Minimum {
        word: original,
        dual_bound: if cfg!(target_arch = "x86_64") {
            !original.reverse_bits()
        } else {
            0
        },
        visit: 0,
        dual: false,
    };
    let mut words = [original; INPUTS];
    consider(original, 0, &mut best);
    for (position, event) in SCHEDULE.iter().enumerate() {
        let source = event.source_slot as usize;
        let word = words[source];
        let differing = (word ^ (word >> event.shift)) & event.mask;
        let next = word ^ differing ^ (differing << event.shift);
        words[source + 1] = next;
        consider(next, position + 1, &mut best);
    }
    let target_to_source = if best.visit == 0 {
        IDENTITY
    } else {
        SCHEDULE[best.visit - 1].permutation.map(usize::from)
    };
    Canonical {
        word: best.word,
        mapping: Mapping {
            target_to_source,
            dual: best.dual,
        },
    }
}

pub fn mapping(source: Canonical, target: Canonical) -> Option<Mapping> {
    if source.word != target.word {
        return None;
    }
    let mut target_to_source = [0; INPUTS];
    for canonical_input in 0..INPUTS {
        let target_input = target.mapping.target_to_source[canonical_input];
        target_to_source[target_input] = source.mapping.target_to_source[canonical_input];
    }
    Some(Mapping {
        target_to_source,
        dual: source.mapping.dual ^ target.mapping.dual,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn each_permutation(
        at: usize,
        permutation: &mut Permutation,
        visit: &mut impl FnMut(Permutation),
    ) {
        if at == INPUTS {
            visit(*permutation);
            return;
        }
        for j in at..INPUTS {
            permutation.swap(at, j);
            each_permutation(at + 1, permutation, visit);
            permutation.swap(at, j);
        }
    }

    #[test]
    fn scheduled_visits_follow_the_original_depth_first_order() {
        let mut scheduled = std::iter::once(IDENTITY).chain(
            SCHEDULE
                .iter()
                .map(|event| event.permutation.map(usize::from)),
        );
        let mut permutation = IDENTITY;
        each_permutation(0, &mut permutation, &mut |permutation| {
            assert_eq!(scheduled.next(), Some(permutation));
        });
        assert_eq!(scheduled.next(), None);

        let original = 0x0573_ac33_77d8_b112;
        let mut words = [original; INPUTS];
        for event in &SCHEDULE {
            let source = event.source_slot as usize;
            let word = words[source];
            let differing = (word ^ (word >> event.shift)) & event.mask;
            words[source + 1] = word ^ differing ^ (differing << event.shift);
            let witness = Mapping {
                target_to_source: event.permutation.map(usize::from),
                dual: false,
            };
            assert_eq!(words[source + 1], witness.apply(original));
        }
    }

    #[test]
    fn row_evaluator_combines_repeated_source_inputs() {
        for dual in [false, true] {
            let mapping = Mapping {
                target_to_source: [0, 0, 1, 2, 3, 4],
                dual,
            };
            assert_eq!(mapping.apply(COLUMNS[0]), COLUMNS[0] | COLUMNS[1]);
        }
    }

    #[test]
    fn bitwise_canonicalization_agrees_with_row_evaluator() {
        for word in [
            0,
            u64::MAX,
            0xfeeaece0eee0e8c0,
            0xeee8eaa0eaa0a080,
            0x0573_ac33_77d8_b112,
            0x6996_9669_9669_6996,
        ] {
            let mut expected_word = word;
            let mut expected_mapping = Mapping {
                target_to_source: IDENTITY,
                dual: false,
            };
            let mut permutation = IDENTITY;
            each_permutation(0, &mut permutation, &mut |target_to_source| {
                for dual in [false, true] {
                    let witness = Mapping {
                        target_to_source,
                        dual,
                    };
                    let value = witness.apply(word);
                    if value < expected_word {
                        expected_word = value;
                        expected_mapping = witness;
                    }
                }
            });
            let got = canonical(word);
            assert_eq!(got.word, expected_word);
            assert_eq!(got.mapping, expected_mapping);
        }
    }

    #[test]
    fn canonicalization_keeps_the_first_witness_for_a_tied_minimum() {
        let got = canonical(0xcccc_cccc_cccc_cccc);
        assert_eq!(got.word, 0xaaaa_aaaa_aaaa_aaaa);
        assert_eq!(
            got.mapping,
            Mapping {
                target_to_source: [1, 0, 2, 3, 4, 5],
                dual: false,
            },
        );
    }

    #[test]
    fn composes_a_non_involutive_permutation_and_duality() {
        let source = 0xeee8eaa0eaa0a080;
        let target = (4276808426_u64 << 32) | 4008241280;
        let actual = mapping(canonical(source), canonical(target)).unwrap();
        assert!(actual.dual);
        assert_eq!(actual.apply(source), target);
        assert!(mapping(canonical(source), canonical(0)).is_none());
    }
}
