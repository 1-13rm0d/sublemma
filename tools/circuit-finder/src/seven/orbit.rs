//! A 128-bit table has one bit for each assignment to seven Boolean inputs.
const INPUTS: usize = 7;
pub type Permutation = [usize; INPUTS];
const IDENTITY: Permutation = [0, 1, 2, 3, 4, 5, 6];

const fn columns() -> [u128; INPUTS] {
    let mut masks = [0; INPUTS];
    let mut row = 0;
    while row < 128 {
        let mut input = 0;
        while input < INPUTS {
            if row & (1 << input) != 0 {
                masks[input] |= 1u128 << row;
            }
            input += 1;
        }
        row += 1;
    }
    masks
}
const COLUMNS: [u128; INPUTS] = columns();

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Mapping {
    pub perm: Permutation,
    pub dual: bool,
}

impl Mapping {
    /// Evaluate each input independently of the packed permutation search.
    pub fn apply(self, source: u128) -> u128 {
        let mut result = 0;
        for row in 0..128 {
            let mut source_row = 0usize;
            for (i, j) in self.perm.into_iter().enumerate() {
                source_row |= ((row >> i) & 1) << j;
            }
            let bit = if self.dual {
                (!source >> (127 ^ source_row)) & 1
            } else {
                (source >> source_row) & 1
            };
            result |= bit << row;
        }
        result
    }
}

#[derive(Clone, Copy)]
pub struct Canonical {
    pub key: u128,
    mapping: Mapping,
    pure_key: u128,
    pure_perm: Permutation,
}

fn visit(word: u128, first: usize, perm: &mut Permutation, best: &mut Canonical) {
    if first == INPUTS - 1 {
        if word < best.pure_key {
            best.pure_key = word;
            best.pure_perm = *perm;
        }
        for (key, dual) in [(word, false), (!word.reverse_bits(), true)] {
            if key < best.key {
                best.key = key;
                best.mapping = Mapping { perm: *perm, dual };
            }
        }
        return;
    }
    visit(word, first + 1, perm, best);
    for (other, &column) in COLUMNS.iter().enumerate().skip(first + 1) {
        let shift = (1 << other) - (1 << first);
        let different = ((word >> shift) ^ word) & COLUMNS[first] & !column;
        perm.swap(first, other);
        visit(
            word ^ different ^ (different << shift),
            first + 1,
            perm,
            best,
        );
        perm.swap(first, other);
    }
}

pub fn canonical(word: u128) -> Canonical {
    let mut best = Canonical {
        key: word,
        pure_key: word,
        pure_perm: IDENTITY,
        mapping: Mapping {
            perm: IDENTITY,
            dual: false,
        },
    };
    visit(word, 0, &mut IDENTITY.clone(), &mut best);
    best
}

pub fn between(source: Canonical, target: Canonical) -> Option<Mapping> {
    if source.key != target.key {
        return None;
    }
    // When a table is dual to a permutation of itself, both kinds of
    // witness can work. Prefer the smaller permutation-only certificate.
    let (from, to, dual) = if source.pure_key == target.pure_key {
        (source.pure_perm, target.pure_perm, false)
    } else {
        (
            source.mapping.perm,
            target.mapping.perm,
            source.mapping.dual ^ target.mapping.dual,
        )
    };
    let mut perm = IDENTITY;
    for i in 0..INPUTS {
        perm[to[i]] = from[i];
    }
    Some(Mapping { perm, dual })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn brute(word: u128, perm: &mut Permutation, i: usize) -> u128 {
        if i == INPUTS {
            return [false, true]
                .into_iter()
                .map(|dual| Mapping { perm: *perm, dual }.apply(word))
                .min()
                .unwrap();
        }
        let mut result = u128::MAX;
        for j in i..INPUTS {
            perm.swap(i, j);
            result = result.min(brute(word, perm, i + 1));
            perm.swap(i, j);
        }
        result
    }

    #[test]
    fn prefers_permutation_when_duality_gives_the_same_orbit() {
        let source: u128 = 0xfefefee8fee8e880fee8e880e8808800;
        let target = 0xffeefee8fee8e880fee8e880e8808080;
        assert_eq!(!source.reverse_bits(), target);
        let mapping = between(canonical(source), canonical(target)).unwrap();
        assert!(!mapping.dual);
        assert_eq!(mapping.apply(source), target);
    }

    #[test]
    fn packed_search_agrees_with_all_row_permutations() {
        for word in [0, u128::MAX, 1 << 105, 0xd329f0199cfc31afa2379d2fce556b11] {
            let c = canonical(word);
            assert_eq!(c.key, brute(word, &mut IDENTITY.clone(), 0));
            assert_eq!(c.mapping.apply(word), c.key);
            let target = Mapping {
                perm: [5, 3, 1, 0, 6, 4, 2],
                dual: true,
            }
            .apply(word);
            assert_eq!(between(c, canonical(target)).unwrap().apply(word), target);
        }
    }
}
