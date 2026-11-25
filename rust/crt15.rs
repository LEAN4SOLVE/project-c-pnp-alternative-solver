//! Fifteen independently recoverable Boolean assignments per residue word.
//! Reproduce with rustc --test -O crt15.rs and run the resulting test binary.
const PRIMES: [u64; 15] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47];
const MODULUS: u64 = 614_889_782_588_491_410;

#[derive(Clone, Copy)]
pub struct Packed15(u64);

impl Packed15 {
    pub fn from_bits(bits: u16) -> Self {
        let mut word = 0;
        for (i, &p) in PRIMES.iter().enumerate() {
            if bits & (1 << i) == 0 { continue; }
            let partial = MODULUS / p;
            let inv = (1..p).find(|t| (partial % p) * t % p == 1).unwrap();
            word = (word + partial * inv) % MODULUS;
        }
        Self(word)
    }

    pub fn lane(self, i: usize) -> bool {
        self.0 % PRIMES[i] == 1
    }

    pub fn complement(self) -> Self {
        Self((MODULUS + 1 - self.0) % MODULUS)
    }

    /// Every addition is below twice MODULUS, well within u64.
    pub fn and(self, other: Self) -> Self {
        let (mut a, mut b, mut out) = (self.0, other.0, 0);
        while b != 0 {
            if b & 1 == 1 { out = (out + a) % MODULUS; }
            a = (a + a) % MODULUS;
            b >>= 1;
        }
        Self(out)
    }

    /// Inputs are truth values of the three signed literals.
    pub fn clause(a: Self, b: Self, c: Self) -> Self {
        a.complement().and(b.complement()).and(c.complement()).complement()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn every_packed_word_and_all_fifteen_clause_lanes() {
        assert_eq!(PRIMES.iter().product::<u64>(), MODULUS);
        for a in 0u16..(1 << 15) {
            let b = (a.rotate_left(3) ^ 0x1357) & 0x7fff;
            let c = (a.rotate_left(7) ^ 0x5312) & 0x7fff;
            let word = Packed15::from_bits(a);
            let result = Packed15::clause(word, Packed15::from_bits(b), Packed15::from_bits(c));
            for i in 0..15 {
                assert_eq!(word.lane(i), a & (1 << i) != 0);
                assert_eq!(result.lane(i), (a | b | c) & (1 << i) != 0);
            }
        }
    }
}
