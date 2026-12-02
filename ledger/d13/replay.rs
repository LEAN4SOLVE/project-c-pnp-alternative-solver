use std::collections::HashSet;
#[derive(Clone, Copy)]
struct Row([usize; 3], u8);
impl Row {
    fn violated(self, x: &[bool]) -> bool {
        self.0
            .iter()
            .enumerate()
            .all(|(i, &v)| x[v] == (self.1 & (1 << i) != 0))
    }
}
fn latin() -> Vec<Row> {
    let mut state = 42u64;
    (0..256)
        .map(|t| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            let (r, c) = (t / 16, t % 16);
            Row([r, 16 + c, 32 + (r + c) % 16], (state & 7) as u8)
        })
        .collect()
}
fn spin(w: u8, i: usize) -> i32 {
    if w & (1 << i) == 0 {
        -1
    } else {
        1
    }
}
fn solve_fibre(bits: usize, f: &[Row]) -> bool {
    let mut reach = [0u64; 64];
    for (i, set) in reach.iter_mut().enumerate() {
        *set |= 1u64 << i;
    }
    for &Row([r, c, d], w) in f {
        if (bits >> r) & 1 != usize::from(w & 1) {
            continue;
        }
        let a = 2 * (c - 16) + usize::from((w >> 1) & 1);
        let b = 2 * (d - 16) + usize::from((w >> 2) & 1);
        reach[a] |= 1u64 << (b ^ 1);
        reach[b] |= 1u64 << (a ^ 1);
    }
    for k in 0..64 {
        let out = reach[k];
        for row in &mut reach {
            if *row & (1u64 << k) != 0 {
                *row |= out;
            }
        }
    }
    !(0..32).any(|i| reach[2 * i] >> (2 * i + 1) & 1 != 0 && reach[2 * i + 1] >> (2 * i) & 1 != 0)
}
fn check_atoms(f: &[Row]) {
    let n = 48;
    let mut pair = vec![vec![0; n]; n];
    let mut triple = vec![0; n * n * n];
    let idx = |i, j, k| (i * n + j) * n + k;
    for &Row(v, w) in f {
        for i in 0..3 {
            for j in i + 1..3 {
                assert_eq!(pair[v[i]][v[j]], 0);
                pair[v[i]][v[j]] = -spin(w, i) * spin(w, j);
            }
        }
        triple[idx(v[0], v[1], v[2])] = -spin(w, 0) * spin(w, 1) * spin(w, 2);
    }
    let mut tables = 0;
    for i in 0..n {
        for j in i + 1..n {
            for k in j + 1..n {
                let mut p = [0; 8];
                for w in 0..8u8 {
                    let (a, b, c) = (spin(w, 0), spin(w, 1), spin(w, 2));
                    p[w as usize] = 4
                        + a * b * pair[i][j]
                        + a * c * pair[i][k]
                        + b * c * pair[j][k]
                        + a * b * c * triple[idx(i, j, k)];
                }
                assert!(p.iter().all(|x| *x >= 0));
                assert_eq!(p.iter().sum::<i32>(), 32);
                for (a, b, q) in [(0, 1, pair[i][j]), (0, 2, pair[i][k]), (1, 2, pair[j][k])] {
                    for va in [-1, 1] {
                        for vb in [-1, 1] {
                            let m: i32 = (0..8u8)
                                .filter(|&w| spin(w, a) == va && spin(w, b) == vb)
                                .map(|w| p[w as usize])
                                .sum();
                            assert_eq!(m, 8 + 2 * va * vb * q);
                        }
                    }
                }
                if i < 16 && (16..32).contains(&j) && k == 32 + (i + j - 16) % 16 {
                    assert_eq!(p[f[i * 16 + j - 16].1 as usize], 0);
                }
                tables += 1;
            }
        }
    }
    println!("All {tables} triple tables normalized and nonnegative, shared pair marginals agree, 256 forbidden atoms zero.");
}
enum Source {
    Home(usize),
    Fixed(bool),
}
const MODEL: u64 = 110714979869394;
fn build(n: usize, base: &[Row], gadget: &[Row]) -> (Vec<Row>, Vec<Source>) {
    let mut sites: Vec<_> = (0..n).map(Source::Home).collect();
    let mut rows = vec![];
    for &Row(vars, bad) in base {
        let mut occ = [0; 3];
        for (s, &v) in vars.iter().enumerate() {
            let o = sites.len();
            sites.push(Source::Home(v));
            let aux = sites.len();
            sites.push(Source::Home(v));
            occ[s] = o;
            for (a, b) in [(v, o), (o, aux), (aux, v)] {
                let offset = sites.len();
                for bit in 0..48 {
                    sites.push(Source::Fixed(MODEL >> bit & 1 != 0));
                }
                rows.push(Row([a, b, offset + 12], 1));
                for &Row(vv, w) in gadget {
                    rows.push(Row(vv.map(|i| i + offset), w));
                }
            }
        }
        rows.push(Row(occ, bad));
    }
    (rows, sites)
}
fn test(n: usize, base: &[Row], gadget: &[Row]) -> usize {
    let (rows, sites) = build(n, base, gadget);
    assert_eq!(rows.len(), 1765 * base.len());
    let mut seen = HashSet::new();
    for &Row(v, _) in &rows {
        for (i, j) in [(0, 1), (1, 2), (0, 2)] {
            assert_ne!(v[i], v[j]);
            assert!(seen.insert((v[i].min(v[j]), v[i].max(v[j]))));
        }
    }
    for mask in 0..1usize << n {
        let x: Vec<_> = (0..n).map(|i| mask >> i & 1 != 0).collect();
        let ext: Vec<_> = sites
            .iter()
            .map(|s| match s {
                Source::Home(i) => x[*i],
                Source::Fixed(v) => *v,
            })
            .collect();
        assert_eq!(
            base.iter().filter(|r| r.violated(&x)).count(),
            rows.iter().filter(|r| r.violated(&ext)).count()
        );
    }
    rows.len()
}
fn main() {
    let f = latin();
    let sat = (0..1 << 16).filter(|&m| solve_fibre(m, &f)).count();
    println!("Latin(16), seed 42: {sat}/65536 satisfiable row fibres.");
    assert_eq!(sat, 0);
    check_atoms(&f);
    let g = &f[..195];
    let mut rows = 0;
    for mask in 0..256u32 {
        let base: Vec<_> = (0..8u8)
            .filter(|&k| mask & (1 << k) != 0)
            .map(|w| Row([0, 1, 2], w))
            .collect();
        rows += test(3, &base, g);
    }
    rows += test(
        3,
        &[Row([0, 0, 0], 0), Row([0, 0, 0], 7), Row([0, 1, 0], 2)],
        g,
    );
    println!("257 formulas, {rows} output triples checked for unique pairs. All 2056 canonical extensions preserve input cost.");
}
