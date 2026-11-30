// Exact replays for ledger/part-e/ParityChecks.lean. All stored moments are scaled by 3.
fn moment(support: usize) -> i32 {
    match support.count_ones() {
        0 => 3,
        2 => -1,
        _ => 0,
    }
}

fn deficit(term: usize, sign_bit: usize) -> i32 {
    let value = moment(term & (sign_bit - 1));
    3 - if term & sign_bit == 0 { value } else { -value }
}

fn check_triangles(n: usize) -> usize {
    let sign_bit = 1 << n;
    let states = 2 * sign_bit;
    for p in 0..states {
        for q in 0..states {
            assert!(deficit(p ^ q, sign_bit) <= deficit(p, sign_bit) + deficit(q, sign_bit));
        }
    }
    states * states
}

fn choose_three(n: usize) -> usize {
    n * n.saturating_sub(1) * n.saturating_sub(2) / 6
}

fn check_complete_nae(n: usize) -> usize {
    let triples: Vec<_> = (0..1usize << n).filter(|u| u.count_ones() == 3).collect();
    let pairs: Vec<_> = (0..1usize << n).filter(|u| u.count_ones() == 2).collect();
    let mut minimum = triples.len();
    for assignment in 0..1usize << n {
        let monochromatic = triples
            .iter()
            .filter(|&&s| {
                let intersection = s & assignment;
                intersection == 0 || intersection == s
            })
            .count();
        let pair_sum: i64 = pairs
            .iter()
            .map(|&s| {
                if (assignment & s).count_ones() == 1 {
                    -1
                } else {
                    1
                }
            })
            .sum();
        assert_eq!(
            4 * monochromatic as i64,
            triples.len() as i64 + (n as i64 - 2) * pair_sum
        );
        assert!(pair_sum >= -(n as i64 / 2));
        minimum = minimum.min(monochromatic);
    }
    assert_eq!(minimum, choose_three(n / 2) + choose_three(n - n / 2));
    minimum
}

fn check_block_atoms() -> usize {
    // Basis vectors suffice since the forbidden block sum is linear in all eight moments.
    let mut checks = 0;
    for target in [-1, 1] {
        for basis in 0u32..8 {
            let mut coefficient = 0i32;
            for pattern in 0u32..8 {
                let parity = |v: u32| if v.count_ones() % 2 == 0 { 1 } else { -1 };
                if parity(pattern) == -target {
                    coefficient += parity(pattern & basis);
                }
            }
            let expected = match basis {
                0 => 4,
                7 => -4 * target,
                _ => 0,
            };
            assert_eq!(coefficient, expected);
            checks += 1;
        }
    }
    checks
}

fn main() {
    println!("parity block coefficient checks: {}", check_block_atoms());
    for n in 3..=10 {
        println!("signed triangle inequalities n={n}: {}", check_triangles(n));
    }
    for n in 3..=13 {
        println!(
            "all {} assignments n={n}: minimum violated NAE triples = {}",
            1usize << n,
            check_complete_nae(n)
        );
    }
    // 3 times 1^T R 1 for the K5 local point. Negative disproves PSD.
    assert_eq!(3 * 5 + 2 * 10 * moment(3), -5);
}
