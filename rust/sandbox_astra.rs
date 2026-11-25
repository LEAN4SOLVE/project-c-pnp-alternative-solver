// GPT Astra — Project C · 2026-11-25T03:40:10Z
// Compile from any directory with rustc -O rust/sandbox_astra.rs.
#[allow(dead_code)]
#[path = "../preserved/extracted/one_universe_poly_bitwave_engine.original.rs"]
mod engine;

fn main() {
    for row in 0..256u64 {
        for mask in 0..256u64 {
            let scalar = (0..8).filter(|i| ((row & mask) >> i) & 1 != 0).count();
            assert_eq!((row & mask).count_ones() & 1, (scalar & 1) as u32);
        }
    }
    let mut gf = engine::GF2BitMatrix::new(2);
    gf.add_xor_equation(&[0, 1], 0);
    let (rank, pins) = gf.eliminate_and_extract_backbone();
    assert_eq!(rank, 1);
    assert_eq!(pins, vec![None, None]);
    let mut max_pair_remainder = 0;
    for d in 0..=1024 {
        for e in 0..=1024 {
            let floored = (d * e) >> 10;
            max_pair_remainder = max_pair_remainder.max(d * e - 1024 * floored);
        }
    }
    assert_eq!(max_pair_remainder, 1023);
    let (a, b, c) = (1u64, 2u64, 4u64);
    assert_ne!(a, 0);
    assert_ne!(b, 0);
    assert_ne!(c, 0);
    assert_eq!((a & b) | (b & c) | (a & c), 0);
    println!("PASS: 65,536 masked parities, rank-one equality with zero pins, 1,050,625 Q10 pair products (max remainder 1023), and a majority that loses a clause.");
}
