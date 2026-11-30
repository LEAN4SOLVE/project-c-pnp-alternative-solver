// Compare Exact Cover by 3-Sets with separation of signed dependency cuts
// on precisely the triples produced by the reduction. Costs are scaled integers.
use std::cmp::Reverse;
use std::collections::BinaryHeap;

fn exact_cover(remaining: usize, triples: &[usize]) -> bool {
    if remaining == 0 {
        return true;
    }
    let first = 1 << remaining.trailing_zeros();
    triples
        .iter()
        .any(|&t| t & first != 0 && t & remaining == t && exact_cover(remaining ^ t, triples))
}

fn violated_dependency(n: usize, triples: &[usize]) -> bool {
    let k = n / 3;
    let bound = 2 * (4 * k + 1);
    let sign_bit = 1 << (2 * n);
    let mut terms = Vec::new();
    for (support, negative) in triples.iter().map(|&t| (t, false)).chain((0..n).map(|i| {
        let private = (1 << (n + i)) | (1 << (n + (i + 1) % n));
        ((1 << i) | private, i == 0)
    })) {
        let preferred = support | if negative { sign_bit } else { 0 };
        terms.push((preferred, 2));
        terms.push((preferred ^ sign_bit, 8 * k));
    }
    // Any walk can reuse a support and choose either sign. Reaching the
    // negative empty support below the threshold is exactly a violated cut.
    let mut dist = vec![bound; 2 * sign_bit];
    dist[0] = 0;
    let mut queue = BinaryHeap::from([Reverse((0, 0))]);
    while let Some(Reverse((used, syndrome))) = queue.pop() {
        if used != dist[syndrome] {
            continue;
        }
        if syndrome == sign_bit {
            return true;
        }
        for &(term, cost) in &terms {
            let next = syndrome ^ term;
            let alt = used + cost;
            if alt < dist[next] {
                dist[next] = alt;
                queue.push(Reverse((alt, next)));
            }
        }
    }
    false
}

fn check(n: usize, triples: &[usize], totals: &mut [usize; 2]) {
    let expected = exact_cover((1 << n) - 1, triples);
    assert_eq!(
        violated_dependency(n, triples),
        expected,
        "n={n}, triples={triples:?}"
    );
    totals[expected as usize] += 1;
}

fn main() {
    let mut totals = [0, 0];
    for family in [vec![], vec![7]] {
        check(3, &family, &mut totals);
    }
    let triples: Vec<_> = (0usize..64).filter(|t| t.count_ones() == 3).collect();
    check(6, &[], &mut totals);
    for (i, &a) in triples.iter().enumerate() {
        check(6, &[a], &mut totals);
        for (j, &b) in triples.iter().enumerate().skip(i + 1) {
            check(6, &[a, b], &mut totals);
            for &c in &triples[j + 1..] {
                check(6, &[a, b, c], &mut totals);
            }
        }
    }
    let mut seed = 0x6a09e667f3bcc909u64;
    for _ in 0..128 {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        let family: Vec<_> = triples
            .iter()
            .enumerate()
            .filter(|(i, _)| seed >> i & 1 != 0)
            .map(|(_, &t)| t)
            .collect();
        check(6, &family, &mut totals);
    }
    for sparse in [
        vec![],
        vec![7, 56, 448],
        vec![7, 56, 193],
        vec![7, 56, 193, 448],
    ] {
        check(9, &sparse, &mut totals);
    }
    println!(
        "listed-triple cut vs exact cover: {} NO, {} YES, {} comparisons",
        totals[0],
        totals[1],
        totals.iter().sum::<usize>()
    );
}
