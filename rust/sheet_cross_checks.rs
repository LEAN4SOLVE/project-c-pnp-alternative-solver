//! Exact integer cross-checks for the Sheet 006 syndrome recurrence, Sheet 007
//! interval search, and the Layer 45 distinction between pair and joint information.
#[allow(dead_code)]
#[path = "sheet008_affine.rs"]
mod affine;
use affine::{extract, verified, xor_block, Flat};
use std::collections::BTreeMap;

fn cheapest(columns: &[(u8, u16)]) -> BTreeMap<u8, (u32, u64)> {
    let mut table = BTreeMap::from([(0, (0, 1))]);
    for &(col, w) in columns {
        let mut next = BTreeMap::<u8, (u32, u64)>::new();
        for (&key, &(cost, count)) in &table {
            for (dest, score) in [(key, cost), (key ^ col, cost + u32::from(w))] {
                let old = next.entry(dest).or_insert((u32::MAX, 0));
                if score < old.0 {
                    *old = (score, count)
                } else if score == old.0 {
                    old.1 += count;
                }
            }
        }
        table = next;
    }
    table
}
fn syndrome() -> (usize, usize) {
    let mut words = 0;
    for seed in 0usize..512 {
        let len = seed % 11;
        let columns = (0..len)
            .map(|i| {
                (
                    ((seed.rotate_left(i as u32) ^ (13 * i + seed / 3)) % 32) as u8,
                    ((11 * i + 7 * seed) % 9) as u16,
                )
            })
            .collect::<Vec<_>>();
        let mut reference = BTreeMap::<u8, Vec<u32>>::new();
        for word in 0..1usize << len {
            let (mut key, mut cost) = (0, 0);
            for (i, &(col, w)) in columns.iter().enumerate() {
                if word >> i & 1 != 0 {
                    key ^= col;
                    cost += u32::from(w);
                }
            }
            reference.entry(key).or_default().push(cost);
            words += 1;
        }
        let reference = reference
            .into_iter()
            .map(|(key, all)| {
                let best = *all.iter().min().unwrap();
                (
                    key,
                    (best, all.iter().filter(|c| **c == best).count() as u64),
                )
            })
            .collect();
        assert_eq!(cheapest(&columns), reference);
    }
    (512, words)
}

fn interval(a: u64, b: u64, g: u64, lo: u64, hi: u64) -> Option<(u64, u64)> {
    assert!(b > 0);
    if lo > hi {
        return None;
    }
    if a == 0 {
        return (g % b == 0).then_some((lo, g / b));
    }
    let end = hi.min((g / a).isqrt()).min(lo.saturating_add(b - 1));
    (lo..=end).find_map(|x| {
        let residue = g - a * x * x;
        (residue % b == 0).then_some((x, residue / b))
    })
}
fn intervals() -> usize {
    let mut total = 0;
    for a in 0..=5 {
        for b in 1..=10 {
            for g in 0..=70 {
                for lo in 0..=7 {
                    for hi in 0..=11 {
                        let brute = (lo..=hi).find_map(|x| {
                            (0..=g).find(|&y| a * x * x + b * y == g).map(|y| (x, y))
                        });
                        assert_eq!(interval(a, b, g, lo, hi), brute);
                        total += 1;
                    }
                }
            }
        }
    }
    assert_eq!(
        interval(0, 1, u64::MAX, u64::MAX, u64::MAX),
        Some((u64::MAX, u64::MAX))
    );
    assert_eq!(interval(u64::MAX, 1, u64::MAX, 1, 1), Some((1, 0)));
    assert!(interval(1, 1, u64::MAX, u64::MAX, u64::MAX).is_none());
    total + 3
}
fn walsh(s: u32, mask: u32) -> i32 {
    (0..16)
        .filter(|x| s >> x & 1 == 1)
        .map(|x| {
            if (x & mask).count_ones() % 2 == 0 {
                1
            } else {
                -1
            }
        })
        .sum()
}
fn correlations() -> (usize, usize) {
    let mut tests = 0;
    for support in 1u32..1 << 16 {
        let n = support.count_ones() as i32;
        for mask in 0..16 {
            let w = walsh(support, mask);
            let valid = (0..16)
                .filter(|x| support >> x & 1 == 1)
                .all(|x| (x & mask).count_ones() % 2 == 0);
            assert_eq!(n == w, valid);
            tests += 1;
        }
    }
    let odd = (0u32..8)
        .filter(|x| x.count_ones() % 2 == 1)
        .fold(0, |s, x| s | 1 << x);
    for each in [1, 2, 4, 3, 5, 6] {
        assert_eq!(walsh(odd, each), 0);
    }
    assert_eq!(walsh(odd, 7), -4);
    assert_eq!(odd & 1, 0);
    (65535, tests)
}
/// A cycle plus its antipodal matching is connected and cubic. Each edge bit
/// occurs at its two ends. We check both charge parities on the identical CNF encoding.
fn graph_charges() {
    let mut table =
        String::from("vertices\tedges\tclauses\tcharge\textracted_rows\tlinear_rank\tmodels\n");
    for v in [4, 6, 8, 12, 24, 64, 128, 256, 512, 1024] {
        let edges = v + v / 2;
        for odd in [false, true] {
            let charge = (0..v)
                .map(|j| j == 0 && odd || j == 1 || j == 2)
                .collect::<Vec<_>>();
            let supports = (0..v)
                .map(|j| [(j + v - 1) % v, j, v + j % (v / 2)])
                .collect::<Vec<_>>();
            let cnf = supports
                .iter()
                .zip(&charge)
                .flat_map(|(&s, &q)| xor_block(s, q))
                .collect::<Vec<_>>();
            let (rows, rest) = extract(&cnf);
            assert!(rest.is_empty());
            assert_eq!(rows.len(), v);
            let mut flat = Flat::new(edges);
            let mut consistent = true;
            for (s, q) in &rows {
                if !flat.insert(s, *q) {
                    consistent = false;
                }
            }
            assert_eq!(consistent, !odd);
            assert_eq!(flat.rank(), v - 1);
            if consistent {
                assert!(verified(&flat.model(), &cnf, &rows));
                // An independent spanning-tree witness. Set matching edges and the last cycle edge to zero.
                let mut tree = vec![false; edges];
                let mut carry = false;
                for j in 0..v - 1 {
                    carry ^= charge[j];
                    tree[j] = carry;
                }
                assert!(verified(&tree, &cnf, &rows));
            }
            let exponent = edges + 1 - v;
            if edges <= 12 {
                let actual = (0..1usize << edges)
                    .filter(|x| {
                        let a = (0..edges).map(|i| x >> i & 1 != 0).collect::<Vec<_>>();
                        verified(&a, &cnf, &[])
                    })
                    .count();
                assert_eq!(actual, if consistent { 1 << exponent } else { 0 });
            }
            use std::fmt::Write;
            let count = if odd {
                "0".to_string()
            } else {
                format!("2^{exponent}")
            };
            writeln!(
                table,
                "{v}\t{edges}\t{}\t{}\t{}\t{}\t{count}",
                cnf.len(),
                if odd { "odd" } else { "even" },
                rows.len(),
                flat.rank()
            )
            .unwrap();
        }
    }
    std::fs::write("tseitin-results.tsv", table).unwrap();
}
fn main() {
    graph_charges();
    println!("Tseitin: 20 pure-CNF charges on connected cubic graphs through 1,024 vertices; both extraction and the independent tree witness checked.");
    let (syndromes, words) = syndrome();
    println!("Sheet 006: {syndromes} weighted syndrome systems, {words} exhaustive error words; every minimum and the multiplicity of minimizers agreed.");
    println!(
        "Sheet 007: {} bounded or machine-boundary interval comparisons agreed.",
        intervals()
    );
    let (supports, checks) = correlations();
    println!("Parts B/C/D and Sheet 008: {supports} nonempty four-bit supports, {checks} exact signed-character comparisons. Odd three-bit parity has zero singleton and pair characters and cubic character -4.");
}
