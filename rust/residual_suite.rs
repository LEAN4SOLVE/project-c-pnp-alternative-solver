//! Independent ground truth, global parity recovery, ordering experiments and kernel receipts.
mod residual_diagram;
use residual_diagram::{affine_count, peel, Diagram, Formula};
use std::collections::BTreeSet;
use std::fmt::Write;
use std::fs;

struct Rng(u64);
impl Rng {
    fn next(&mut self, limit: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % limit as u64) as usize
    }
}
fn bits(n: usize, x: usize) -> Vec<bool> {
    (0..n).map(|i| x >> i & 1 == 1).collect()
}
fn packed(v: &[bool]) -> usize {
    v.iter()
        .enumerate()
        .fold(0, |a, (i, b)| a | ((*b as usize) << i))
}
fn hidden(k: usize) -> Formula {
    let mut c = vec![];
    for j in 0..k {
        let x = 4 * j;
        let y = x + 1;
        for b in [false, true] {
            c.push(vec![(x, false), (y, true), (x + 2, b)]);
            c.push(vec![(x, true), (y, false), (x + 3, b)]);
        }
    }
    Formula::new(c, vec![])
}
fn nae() -> Formula {
    let mut c = vec![];
    for i in 0..5 {
        for j in i + 1..5 {
            for k in j + 1..5 {
                for b in [false, true] {
                    c.push(vec![(i, b), (j, b), (k, b)]);
                }
            }
        }
    }
    Formula::new(c, vec![])
}
fn exact_power(words: &[u64], p: usize) {
    for (i, &w) in words.iter().enumerate() {
        assert_eq!(w, if i == p / 64 { 1 << (p % 64) } else { 0 });
    }
    assert!(p / 64 < words.len());
}
fn note(out: &mut String, name: &str, d: &Diagram, count: &str, hull: Option<(usize, usize)>) {
    let (rank, queries) = hull
        .map(|(r, q)| (r.to_string(), q.to_string()))
        .unwrap_or(("-".into(), "-".into()));
    writeln!(
        out,
        "{name}\t{}\t{}\t{}\t{}\t{count}\t{rank}\t{queries}",
        d.order.len(),
        d.peak,
        d.nodes.len(),
        d.edges
    )
    .unwrap();
}
fn mixed_suite(receipt: &mut String) -> (usize, usize, usize) {
    let mut rng = Rng(0x72d264a75ba);
    let (mut formulas, mut assignments, mut slices) = (0, 0, 0);
    for n in 0..=8 {
        for trial in 0..40 {
            let mut cs = vec![];
            let mut ps = vec![];
            for _ in 0..rng.next(9) {
                let len = if n == 0 { 0 } else { rng.next(4) + 1 };
                cs.push(
                    (0..len)
                        .map(|_| (rng.next(n), rng.next(2) != 0))
                        .collect::<Vec<_>>(),
                );
            }
            for _ in 0..rng.next(5) {
                let len = if n == 0 { 0 } else { rng.next(6) };
                ps.push((
                    (0..len).map(|_| rng.next(n)).collect::<Vec<_>>(),
                    rng.next(2) != 0,
                ));
            }
            let f = Formula::new(cs.clone(), ps.clone());
            let (peeled, _, _) = peel(&f);
            let mut order = (0..n).collect::<Vec<_>>();
            for i in (1..n).rev() {
                let j = rng.next(i + 1);
                order.swap(i, j);
            }
            let d = Diagram::compile(f.clone(), order, 512).unwrap();
            let mut models = vec![];
            for x in 0..1 << n {
                let a = bits(n, x);
                let ok = cs.iter().all(|c| c.iter().any(|&(i, b)| a[i] == b))
                    && ps
                        .iter()
                        .all(|(p, b)| p.iter().filter(|&&i| a[i]).count() % 2 == *b as usize);
                assert_eq!(d.test(&a), ok);
                assert_eq!(peeled.test(&a), ok);
                if ok {
                    models.push(x);
                }
                assignments += 1;
            }
            assert_eq!(d.count().0[0], models.len() as u64);
            if let Some((count, _)) = affine_count(n, &peeled) {
                assert_eq!(count.0[0], models.len() as u64);
            }
            let hull = d.affine_hull();
            assert_eq!(hull.is_some(), !models.is_empty());
            if let Some(h) = hull {
                assert!(h.models.len() <= n + 1);
                assert!(h.models.iter().all(|x| models.contains(&packed(x))));
                let anchor = models[0];
                let mut span = BTreeSet::from([0]);
                for &x in &models {
                    let more = span.iter().map(|y| y ^ x ^ anchor).collect::<Vec<_>>();
                    span.extend(more);
                }
                for x in 0..1 << n {
                    let a = bits(n, x);
                    let inside = h
                        .equations
                        .iter()
                        .all(|(s, r)| s.iter().fold(false, |v, i| v ^ a[*i]) == *r);
                    assert_eq!(span.contains(&(x ^ anchor)), inside);
                }
                assert_eq!(1usize << (h.models.len() - 1), span.len());
                assert_eq!(h.equations.len() + h.models.len(), n + 1);
            }
            if n <= 5 {
                for mask in 0..1 << n {
                    for rhs in [false, true] {
                        let w = d.witness(&bits(n, mask), rhs);
                        slices += 1;
                        let ok = |x: usize| (x & mask).count_ones() % 2 == rhs as u32;
                        assert_eq!(w.is_some(), models.iter().copied().any(ok));
                        if let Some(a) = w {
                            assert!(f.test(&a) && ok(packed(&a)));
                        }
                    }
                }
            }
            if n == 3 && trial == 0 {
                d.write_lean("MixedSeed", receipt);
            }
            formulas += 1;
        }
    }
    (formulas, assignments, slices)
}
type Clause = BTreeSet<i32>;
fn resolve(a: &Clause, b: &Clause, p: i32) -> Clause {
    a.iter()
        .filter(|&&x| x != p)
        .chain(b.iter().filter(|&&x| x != -p))
        .copied()
        .collect()
}
fn shadow(src: &[Clause], steps: &[(usize, usize, i32)], root: usize) -> Option<(usize, usize)> {
    let mut raw = src.to_vec();
    let mut strict = raw.clone();
    let mut map = (0..src.len()).collect::<Vec<_>>();
    for &(i, j, p) in steps {
        let next = resolve(raw.get(i)?, raw.get(j)?, p);
        let (a, b) = (map[i], map[j]);
        let id = if !strict[a].contains(&p) {
            a
        } else if !strict[b].contains(&-p) {
            b
        } else {
            let v = resolve(&strict[a], &strict[b], p);
            strict.push(v);
            strict.len() - 1
        };
        assert!(strict[id].is_subset(&next));
        map.push(id);
        raw.push(next);
    }
    if !raw.get(root)?.is_empty() {
        return None;
    }
    assert!(strict[map[root]].is_empty());
    Some((steps.len(), strict.len() - src.len()))
}
fn shadows() -> usize {
    let src = vec![Clause::from([1]), Clause::from([-1]), Clause::from([2])];
    let short = [(0, 2, 3), (3, 1, 1), (0, 1, 1)];
    assert_eq!(shadow(&src, &short, 5), Some((3, 2)));
    assert!(shadow(&src, &[(0, 7, 2)], 3).is_none());
    assert!(shadow(&src, &short, 4).is_none());
    let mut rng = Rng(95719);
    for _ in 0..160 {
        let mut steps = vec![];
        for j in 0..40 {
            steps.push((rng.next(3 + j), rng.next(3 + j), 1 + rng.next(4) as i32));
        }
        steps.push((0, 1, 1));
        let (before, after) = shadow(&src, &steps, 43).unwrap();
        assert!(after <= before);
    }
    161
}
fn main() {
    let mut out=String::from("family\tn\tpeak_residuals\tnodes_including_sinks\tbranch_edges\tmodels\taffine_dimension\tparity_queries_including_anchor\n");
    let mut receipt=String::from("import ProjectC\nopen ResidualDiagram\nset_option maxRecDepth 12000\nset_option maxHeartbeats 12000000\n");
    let (forms, assign, slices) = mixed_suite(&mut receipt);
    for k in [1, 2, 3, 4, 5, 6, 7, 8, 16, 128] {
        let f = hidden(k);
        let n = 4 * k;
        let (peeled, merges, rows) = peel(&f);
        assert_eq!((merges, rows), (2 * k, k));
        let (count, rank) = affine_count(n, &peeled).unwrap();
        assert_eq!(rank, k);
        exact_power(&count.0, 3 * k);
        let d = Diagram::compile(f.clone(), (0..n).collect(), 256).unwrap();
        exact_power(&d.count().0, 3 * k);
        let stats = if k <= 16 {
            let h = d.affine_hull().unwrap();
            assert_eq!(h.models.len(), 3 * k + 1);
            assert_eq!(h.equations.len(), k);
            assert!(h.models.iter().all(|x| f.test(x)));
            assert!(h
                .equations
                .iter()
                .all(|(s, r)| !r && s.len() == 2 && s[1] % 4 == 0 && s[0] == s[1] + 1));
            Some((3 * k, h.queries))
        } else {
            None
        };
        note(
            &mut out,
            "hidden_interleaved",
            &d,
            &format!("2^{}", 3 * k),
            stats,
        );
        if k == 1 {
            d.write_lean("GuardedEquality", &mut receipt);
        }
        if k <= 8 {
            let order = (0..k)
                .map(|j| 4 * j)
                .chain((0..n).filter(|v| v % 4 != 0))
                .collect();
            let b = Diagram::compile(f, order, 8192).unwrap();
            assert!(b.peak >= 1 << k);
            exact_power(&b.count().0, 3 * k);
            note(
                &mut out,
                "hidden_blocked",
                &b,
                &format!("2^{}", 3 * k),
                None,
            );
        }
    }
    let k = 18;
    let order = (0..k)
        .map(|j| 4 * j)
        .chain((0..4 * k).filter(|v| v % 4 != 0))
        .collect();
    assert!(Diagram::compile(hidden(k), order, 256).is_none());
    let f = nae();
    let d = Diagram::compile(f.clone(), (0..5).collect(), 128).unwrap();
    assert_eq!(d.root(), 0);
    assert!(!d.count().nonzero());
    assert!(d.affine_hull().is_none());
    note(&mut out, "NAE5", &d, "0", None);
    d.write_lean("NaeFive", &mut receipt);
    for i in 0..20 {
        let mut sub = f.clone();
        sub.clauses.remove(i);
        let d = Diagram::compile(sub.clone(), (0..5).collect(), 128).unwrap();
        let h = d.affine_hull().unwrap();
        assert_eq!(d.count().0[0], 1);
        assert_eq!(h.equations.len(), 5);
        assert_eq!(h.models.len(), 1);
        assert!(sub.test(&h.models[0]) && !f.test(&h.models[0]));
        note(
            &mut out,
            &format!("NAE5_remove_{i}"),
            &d,
            "1",
            Some((0, h.queries)),
        );
    }
    let f = Formula::new(vec![vec![(0, true), (1, true), (2, true)]], vec![]);
    let d = Diagram::compile(f, vec![0, 1, 2], 24).unwrap();
    assert!(d.affine_hull().unwrap().equations.is_empty());
    assert_eq!(d.count().0[0], 7);
    assert!(!d.test(&[false; 3]));
    let parity = Formula::new(
        vec![vec![(0, true), (1, false)]],
        vec![(vec![1, 2, 2, 3], true)],
    );
    Diagram::compile(parity, vec![1, 3, 0, 2], 16)
        .unwrap()
        .write_lean("ParityAndClause", &mut receipt);
    let d = Diagram::compile(Formula::new(vec![], vec![]), (0..512).collect(), 1).unwrap();
    exact_power(&d.count().0, 512);
    note(&mut out, "free", &d, "2^512", None);
    let d = Diagram::compile(
        Formula::new(vec![], vec![((0..512).collect(), true)]),
        (0..512).collect(),
        8,
    )
    .unwrap();
    exact_power(&d.count().0, 511);
    note(&mut out, "odd_parity", &d, "2^511", None);
    let traces = shadows();
    fs::write("residual-results.tsv", out).unwrap();
    fs::write("ResidualReceipts.lean", format!("{}\n", receipt.trim_end())).unwrap();
    println!("{forms} random mixed formulas; {assign} exhaustive assignment comparisons; {slices} parity slice queries; 20 NAE-5 deletions; {traces} accepted cover simulations; invalid references and width exhaustion distinguished.");
}
