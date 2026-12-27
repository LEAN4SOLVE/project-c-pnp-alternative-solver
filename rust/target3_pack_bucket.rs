//! Exact 64-lane packing smoke test for the Target-3 Boolean bucket.
//! The Rust layout is the same index convention as ProjectC.CodexGroupBS:
//! flat index = 64 * word + bit.  This is a finite executable witness, not a
//! claim about a particular operating-system scheduler.

fn pack(bits: &[bool]) -> Vec<u64> {
    assert_eq!(bits.len() % 64, 0);
    let mut words = vec![0u64; bits.len() / 64];
    for (i, &b) in bits.iter().enumerate() {
        if b { words[i / 64] |= 1u64 << (i % 64); }
    }
    words
}

fn unpack(words: &[u64]) -> Vec<bool> {
    let mut bits = vec![false; words.len() * 64];
    for i in 0..bits.len() { bits[i] = ((words[i / 64] >> (i % 64)) & 1) != 0; }
    bits
}

fn main() {
    let mut cases = 0usize;
    for words in 0usize..=64 {
        let n = 64 * words;
        let a: Vec<bool> = (0..n).map(|i| (i * 17 + 3) % 11 < 5).collect();
        let b: Vec<bool> = (0..n).map(|i| (i * 31 + 7) % 13 < 6).collect();
        assert_eq!(unpack(&pack(&a)), a);
        assert_eq!(unpack(&pack(&b)), b);
        let or_bits: Vec<bool> = a.iter().zip(&b).map(|(&x, &y)| x || y).collect();
        let and_bits: Vec<bool> = a.iter().zip(&b).map(|(&x, &y)| x && y).collect();
        let or_words: Vec<u64> = pack(&a).iter().zip(pack(&b)).map(|(&x, y)| x | y).collect();
        let and_words: Vec<u64> = pack(&a).iter().zip(pack(&b)).map(|(&x, y)| x & y).collect();
        assert_eq!(unpack(&or_words), or_bits);
        assert_eq!(unpack(&and_words), and_bits);
        cases += 1;
    }
    println!("pack_unpack_cases={} exact_bijection=true exact_or=true exact_and=true", cases);
}
