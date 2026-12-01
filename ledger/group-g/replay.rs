// Compile with rustc --edition=2021 --test -O replay.rs and run the test binary.
use std::collections::{BTreeMap, BTreeSet};

type Clause = Vec<i32>;
const SEP: &str = include_str!("../part-m/separator.cnf");
const CERT: &str = include_str!("separator-moments.tsv");
fn formula() -> Vec<Clause> {
    SEP.lines()
        .filter(|l| !l.is_empty() && !l.starts_with(['c', 'p']))
        .map(|l| {
            l.split_whitespace()
                .map(|x| x.parse().unwrap())
                .take_while(|&v| v != 0)
                .collect()
        })
        .collect()
}
fn canonical(mut f: Vec<Clause>) -> Vec<Clause> {
    for c in &mut f {
        c.sort_unstable();
    }
    f.sort();
    f
}
#[test]
fn all_triples_and_separator() {
    let mut coeff = BTreeMap::new();
    for l in CERT.lines().filter(|l| !l.starts_with('#')) {
        let mut v: Vec<i32> = l.split_whitespace().map(|x| x.parse().unwrap()).collect();
        let num = v.pop().unwrap();
        assert!(coeff.insert(v, num).is_none());
    }
    let atom = |scope: &[i32; 3], sign: &[i32; 3]| {
        (1..8).fold(6, |n, mask| {
            let s: Vec<_> = (0..3).filter(|j| mask & (1 << j) != 0).collect();
            let key: Vec<_> = s.iter().map(|&j| scope[j]).collect();
            n + coeff.get(&key).unwrap_or(&0) * s.iter().map(|&j| sign[j]).product::<i32>()
        })
    };
    let mut shared = BTreeMap::new();
    let mut checked = 0;
    for i in 1..=24 {
        for j in i + 1..=24 {
            for k in j + 1..=24 {
                let scope = [i, j, k];
                let mass: Vec<_> = (0..8)
                    .map(|m| {
                        let sign = std::array::from_fn(|a| if m & (1 << a) == 0 { -1 } else { 1 });
                        atom(&scope, &sign)
                    })
                    .collect();
                assert!(mass.iter().all(|&p| p >= 0));
                assert_eq!(mass.iter().sum::<i32>(), 48);
                for (a, b) in [(0, 1), (0, 2), (1, 2)] {
                    let marginal: [i32; 4] = std::array::from_fn(|pattern| {
                        (0..8)
                            .filter(|m| ((m >> a) & 1) + 2 * ((m >> b) & 1) == pattern)
                            .map(|m| mass[m])
                            .sum()
                    });
                    if let Some(old) = shared.insert((scope[a], scope[b]), marginal) {
                        assert_eq!(old, marginal);
                    }
                }
                checked += 1;
            }
        }
    }
    assert_eq!(checked, 2024);
    let f = formula();
    assert_eq!(f.len(), 52);
    for mut cl in f {
        cl.sort_by_key(|x| x.abs());
        let scope = std::array::from_fn(|i| cl[i].abs());
        let signs = std::array::from_fn(|i| -cl[i].signum());
        assert_eq!(atom(&scope, &signs), 0);
    }
}

fn split(f: &[Clause], first: i32) -> Vec<Clause> {
    f.iter()
        .enumerate()
        .flat_map(|(i, c)| {
            let p = first + i as i32;
            [vec![c[0], c[1], p], vec![c[0], c[2], -p]]
        })
        .collect()
}
// Eliminate a variable occurring exactly twice in opposite polarities, when
// the resolvent is strict ternary. Recompute occurrences each iteration.
fn recover(mut f: Vec<Clause>) -> Vec<Clause> {
    loop {
        let mut occ = BTreeMap::<i32, Vec<(usize, i32)>>::new();
        for (i, c) in f.iter().enumerate() {
            for &v in c {
                occ.entry(v.abs()).or_default().push((i, v.signum()));
            }
        }
        let pair = occ.into_iter().find_map(|(p, hits)| {
            if hits.len() != 2 || hits[0].1 == hits[1].1 || hits[0].0 == hits[1].0 {
                return None;
            }
            let (a, b) = (hits[0].0, hits[1].0);
            let r: BTreeSet<_> = f[a]
                .iter()
                .chain(&f[b])
                .copied()
                .filter(|v| v.abs() != p)
                .collect();
            if r.len() != 3 || r.iter().any(|v| r.contains(&-v)) {
                return None;
            }
            Some((a, b, r.into_iter().collect::<Clause>()))
        });
        let Some((a, b, r)) = pair else {
            return canonical(f);
        };
        f.remove(b);
        f.remove(a);
        f.push(r);
    }
}
fn raw_rows(f: &[Clause]) -> usize {
    let clauses: BTreeSet<_> = canonical(f.to_vec()).into_iter().collect();
    let mut candidates = BTreeSet::new();
    for a in &clauses {
        for b in &clauses {
            let union: BTreeSet<_> = a.iter().chain(b).copied().collect();
            if union.len() == 4 && !union.iter().any(|v| union.contains(&-v)) {
                candidates.insert(union);
            }
        }
    }
    candidates
        .iter()
        .filter(|u| {
            u.iter().all(|v| {
                clauses.contains(&u.iter().copied().filter(|w| w != v).collect::<Vec<_>>())
            })
        })
        .count()
}
#[test]
fn recover_hidden_capacity_rows() {
    let f = formula();
    let h = split(&f, 25);
    assert_eq!((h.len(), raw_rows(&h)), (104, 0));
    for seed in 0..25i32 {
        let rename = |v: i32| {
            v.signum()
                * (1 + (v.abs() * 13 + seed) % 79)
                * if (v.abs() + seed) % 3 == 0 { -1 } else { 1 }
        };
        let transform = |f: &[Clause]| {
            f.iter()
                .rev()
                .map(|c| c.iter().rev().copied().map(rename).collect())
                .collect::<Vec<_>>()
        };
        assert_eq!(recover(transform(&h)), canonical(transform(&f)));
    }
    for mask in 0..8 {
        let a = mask & 1 != 0;
        let b = mask & 2 != 0;
        let c = mask & 4 != 0;
        let cost = |p| (!(a || b || p)) as usize + (!(a || c || !p)) as usize;
        assert_eq!(cost(false).min(cost(true)), (!(a || b || c)) as usize);
    }
}
fn switch(t: usize) -> Vec<Clause> {
    let mut f = Vec::new();
    for (vs, par, skip) in [
        ([1, 2, 3], 1, true),
        ([1, 4, 5], 0, false),
        ([2, 4, 6], 0, false),
        ([3, 5, 6], 0, false),
    ] {
        for m in 0..8u32 {
            if m.count_ones() % 2 != par && !(skip && m == 0) {
                f.push(
                    (0..3)
                        .map(|i| if m & (1 << i) == 0 { vs[i] } else { -vs[i] })
                        .collect(),
                );
            }
        }
    }
    f.extend([vec![8, 1, 7], vec![-7, 2, 3]]);
    for i in 0..t {
        let w = 9 + i as i32;
        f.extend([vec![-8, w, 4], vec![-8, w, -4]]);
    }
    f
}
#[derive(Default)]
struct Counts {
    emitted: usize,
    visits: usize,
    max_model_decisions: usize,
}
fn visit(f: &[Clause], state: &[i8], depth: usize, decisions: usize, out: &mut Counts) {
    out.visits += 1;
    let bad = f.iter().find(|c| {
        !c.iter()
            .any(|&v| (state[v.unsigned_abs() as usize] == 1) == (v > 0))
    });
    if bad.is_none() || depth == 0 {
        out.emitted += 1;
        if bad.is_none() {
            out.max_model_decisions = out.max_model_decisions.max(decisions);
        }
        return;
    }
    let free: Vec<_> = bad
        .unwrap()
        .iter()
        .map(|v| v.unsigned_abs() as usize)
        .filter(|&v| state[v] == 0)
        .collect();
    let mut frozen = state.to_vec();
    let branch = (free.len() > 1) as usize;
    for v in free {
        frozen[v] = 1;
        visit(f, &frozen, depth - 1, decisions + branch, out);
        frozen[v] = -1;
    }
}
#[test]
fn switch_literal_order() {
    let small = [[1, 5], [6, 11], [12, 17], [18, 18], [19, 14], [15, 14]];
    for t in 0..=128 {
        for k in 0..2 {
            let mut result = Counts::default();
            visit(&switch(t), &vec![0; 9 + t], t + k + 1, 0, &mut result);
            let expected = if t == 0 && k == 0 {
                3
            } else if t < 6 {
                small[t][k]
            } else {
                [15, 14][k]
            };
            assert_eq!(result.emitted, expected, "t={t}, k={k}");
            if k == 1 {
                assert_eq!(result.max_model_decisions, t + 1);
            }
            if [0, 4, 8, 64, 128].contains(&t) {
                println!(
                    "guards={t} radius={} emitted={} visits={} max_model_decisions={}",
                    t + k,
                    result.emitted,
                    result.visits,
                    result.max_model_decisions
                );
            }
        }
    }
}
#[test]
fn budget_floor_and_walsh_extrema() {
    for b in 0..=128 {
        for word in 0..243 {
            let mut m = word;
            let mut surviving = b;
            let mut prod = 1;
            for _ in 0..5 {
                let factor = 1 + m % 3;
                m /= 3;
                prod *= factor;
                surviving /= factor;
            }
            assert_eq!(surviving, b / prod);
        }
    }
    for q in [2, 3] {
        let mut moments = [0; 8];
        for m in 0..8u32 {
            let s = |i| if m & (1u32 << i) == 0u32 { 1 } else { -1 };
            let (a, b, c) = (s(0), s(1), s(2));
            let w = 64 - 2 * (a * b + b * c + a * c) - q * a * b * c;
            assert!(w >= 0);
            if m == 0 {
                assert_eq!(w, 58 - q);
            }
            for j in 0..8 {
                moments[j] += w * if (m & j as u32).count_ones() % 2 == 0 {
                    1
                } else {
                    -1
                };
            }
        }
        assert_eq!(moments, [512, 0, 0, -16, 0, -16, -16, -8 * q]);
    }
}

#[test]
fn model_transport_on_certified_ties() {
    // Every projection checks the input formula itself for invariance.
    // Exercise all conjunctions of the eight signed ternaries on three bits.
    let clause = |m: usize| {
        (0..3)
            .map(|j| if m & (1 << j) == 0 { j + 1 } else { -j - 1 })
            .collect::<Clause>()
    };
    let sat = |f: &[Clause], m: usize| {
        f.iter().all(|c| {
            c.iter()
                .any(|x| (m & (1 << (x.abs() - 1)) != 0) == (*x > 0))
        })
    };
    let mut certificates = 0;
    for mask in 1..256 {
        let f = canonical(
            (0..8)
                .filter(|j| mask & (1 << j) != 0)
                .map(clause)
                .collect(),
        );
        let c = &f[0];
        let certified = c.iter().all(|&source| {
            let target = c[0];
            let swap = |v: i32| {
                if v.abs() == source.abs() {
                    v.signum() * source.signum() * target
                } else if v.abs() == target.abs() {
                    v.signum() * target.signum() * source
                } else {
                    v
                }
            };
            canonical(
                f.iter()
                    .map(|q| q.iter().map(|&v| swap(v)).collect())
                    .collect(),
            ) == f
        });
        if certified {
            certificates += 1;
            assert_eq!(
                (0..8).any(|x| sat(&f, x)),
                (0..8).any(|x| sat(&f, x) && ((x & (1 << (c[0].abs() - 1)) != 0) == (c[0] > 0)))
            );
        }
    }
    assert!(certificates > 0);
    println!("signed symmetry certificates verified={certificates}/255");
}

#[test]
fn isolated_overlap_saturation() {
    let make = |v: [i32; 3], s: usize| {
        v.iter()
            .enumerate()
            .map(|(i, &x)| if s & (1 << i) == 0 { x } else { -x })
            .collect::<Clause>()
    };
    for s in 0..8 {
        for t in 0..8 {
            let mut pool: BTreeSet<_> = canonical(vec![make([1, 2, 3], s), make([1, 2, 4], t)])
                .into_iter()
                .collect();
            loop {
                let old = pool.clone();
                for a in &old {
                    for b in &old {
                        for p in a {
                            if !b.contains(&-p) {
                                continue;
                            }
                            let q: BTreeSet<_> = a
                                .iter()
                                .chain(b)
                                .filter(|x| x.abs() != p.abs())
                                .copied()
                                .collect();
                            if q.len() <= 3 && !q.iter().any(|x| q.contains(&-x)) {
                                pool.insert(q.into_iter().collect());
                            }
                        }
                    }
                }
                if pool == old {
                    break;
                }
            }
            assert!(pool.len() <= 3 && pool.iter().all(|c| c.len() == 3));
        }
    }
}

#[test]
fn sparse_unpinned_pool_census() {
    // Count only instances admitting the isolation certificate. No SAT labels
    // are used. A failed certificate is left undecided by this experiment.
    let mut state = 0x643fb2f82acf891du64;
    let mut rnd = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    for n in [400usize, 1600, 6400, 25600] {
        let mut clean = 0;
        for _ in 0..64 {
            let mut f = Vec::new();
            let mut adjacent: BTreeMap<(usize, usize), Vec<usize>> = BTreeMap::new();
            let mut pairs = BTreeSet::new();
            let mut ok = true;
            for i in 0..(21 * n / 5) {
                let mut scope = BTreeSet::new();
                while scope.len() < 3 {
                    scope.insert(rnd() as usize % n);
                }
                let v: Vec<_> = scope.iter().copied().collect();
                for (a, b) in [(v[0], v[1]), (v[0], v[2]), (v[1], v[2])] {
                    let bucket = adjacent.entry((a, b)).or_default();
                    for &j in bucket.iter() {
                        if !pairs.insert((j, i)) {
                            ok = false;
                        }
                    }
                    bucket.push(i);
                }
                f.push(scope);
            }
            if !ok {
                continue;
            }
            let mut used = BTreeSet::new();
            // Different hulls may meet in one variable. A third source cannot meet a
            // hull in two variables, even when they came from different parents.
            for (a, b) in pairs {
                let u: Vec<_> = f[a].union(&f[b]).copied().collect();
                if u.len() != 4 {
                    ok = false;
                    break;
                }
                for i in 0..4 {
                    for j in i + 1..4 {
                        if !used.insert((u[i], u[j])) {
                            ok = false;
                        }
                        if adjacent
                            .get(&(u[i], u[j]))
                            .is_some_and(|rows| rows.iter().any(|&r| r != a && r != b))
                        {
                            ok = false;
                        }
                    }
                }
            }
            clean += ok as usize;
        }
        println!(
            "uniform supports n={n} m={} isolated={clean}/64",
            21 * n / 5
        );
    }
}

#[test]
fn signs_count_models_and_unsatisfiable_inputs() {
    // On one three-variable support a sign pattern forbids exactly one
    // assignment. DP enumerates every ordered sign sequence by the set seen.
    let mut counts = [0u128; 256];
    counts[0] = 1;
    for clauses in 1..=20 {
        let mut next = [0u128; 256];
        for (seen, count) in counts.iter().copied().enumerate() {
            for pattern in 0..8 {
                next[seen | (1 << pattern)] += count;
            }
        }
        counts = next;
        let total = counts.iter().sum::<u128>();
        let marked: u128 = counts
            .iter()
            .enumerate()
            .map(|(seen, &v)| v * (8 - seen.count_ones()) as u128)
            .sum();
        assert_eq!(total, 8u128.pow(clauses));
        assert_eq!(marked, 8 * 7u128.pow(clauses));
        assert!(total - counts[255] <= marked);
        if clauses == 8 {
            assert_eq!(counts[255], 40320);
        }
        if clauses == 18 {
            assert_eq!(marked * 131072u128.pow(3), total * 117649u128.pow(3));
        }
    }
}
