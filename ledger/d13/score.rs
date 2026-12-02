// Exact recognition and optimization of signed cubic weighted-sum objectives.
use std::collections::BTreeMap;
type I = i128;
type Poly = BTreeMap<Vec<usize>, I>;
#[derive(Clone, Copy)]
struct Clause {
    vars: [usize; 3],
    forbidden: u8,
}
fn sign(b: bool) -> I {
    if b {
        1
    } else {
        -1
    }
}
fn polynomial(n: usize, f: &[Clause]) -> Option<Poly> {
    if n > 10_000 || f.len() > 10_000 {
        return None;
    }
    let mut p = Poly::new();
    for &Clause { vars, forbidden } in f {
        if forbidden > 7
            || vars.iter().any(|&i| i >= n)
            || vars[0] == vars[1]
            || vars[1] == vars[2]
            || vars[0] == vars[2]
        {
            return None;
        }
        for mask in 0..8u8 {
            let mut key = vec![];
            let mut c = 1;
            for (j, &i) in vars.iter().enumerate() {
                if mask & (1 << j) != 0 {
                    key.push(i);
                    c *= sign(forbidden & (1 << j) != 0);
                }
            }
            key.sort_unstable();
            *p.entry(key).or_default() += c;
        }
    }
    p.retain(|_, v| *v != 0);
    Some(p)
}
fn coeff(p: &Poly, ids: &[usize]) -> I {
    let mut k = ids.to_vec();
    k.sort_unstable();
    *p.get(&k).unwrap_or(&0)
}
fn specialize(p: &Poly, pins: &[usize], mask: usize) -> Poly {
    let mut q = Poly::new();
    for (k, &v) in p {
        let mut free = vec![];
        let mut c = v;
        for i in k {
            if let Some(j) = pins.iter().position(|p| p == i) {
                c *= sign(mask & (1 << j) != 0)
            } else {
                free.push(*i);
            }
        }
        *q.entry(free).or_default() += c;
    }
    q
}
fn matches(ratio: &mut Option<(I, I)>, a: I, w: I) -> bool {
    if w == 0 {
        return a == 0;
    }
    if let Some((u, v)) = *ratio {
        a * v == u * w
    } else {
        *ratio = Some((a * w.signum(), w.abs()));
        true
    }
}
fn fibre(p: &Poly, free: &[usize], w: &[I]) -> Option<I> {
    let (mut beta, mut gamma) = (None, None);
    for (i, &a) in free.iter().enumerate() {
        for (j, &b) in free.iter().enumerate().skip(i + 1) {
            if !matches(&mut beta, coeff(p, &[a, b]), w[a] * w[b]) {
                return None;
            }
            for &c in free.iter().skip(j + 1) {
                if !matches(&mut gamma, coeff(p, &[a, b, c]), w[a] * w[b] * w[c]) {
                    return None;
                }
            }
        }
    }
    let (u, v) = beta.unwrap_or((0, 1));
    let (g, d) = gamma.unwrap_or((0, 1));
    let scale = 6 * v * d;
    let w2: I = free.iter().map(|&i| w[i].pow(2)).sum();
    let mut table = BTreeMap::from([(0, 0)]);
    for &i in free {
        let h = scale * coeff(p, &[i]) + 2 * g * v * w[i].pow(3);
        let mut next = BTreeMap::<I, I>::new();
        for (&s, &l) in &table {
            for a in [-1, 1] {
                let cost = l + a * h;
                next.entry(s + a * w[i])
                    .and_modify(|c| *c = (*c).min(cost))
                    .or_insert(cost);
            }
        }
        table = next;
    }
    let best = table
        .into_iter()
        .map(|(s, l)| {
            l + scale * coeff(p, &[]) + 3 * u * d * (s * s - w2) + g * v * (s.pow(3) - 3 * w2 * s)
        })
        .min()?;
    assert_eq!(best % scale, 0);
    Some(best / scale)
}
fn solve(n: usize, f: &[Clause]) -> Option<I> {
    let p = polynomial(n, f)?;
    let largest = p
        .keys()
        .max_by_key(|k| k.len())
        .cloned()
        .unwrap_or_default();
    let pins = &largest[..largest.len().saturating_sub(1)];
    let free: Vec<_> = (0..n).filter(|i| !pins.contains(i)).collect();
    let mut w = vec![0; n];
    if !pins.is_empty() {
        for &i in &free {
            let mut key = pins.to_vec();
            key.push(i);
            w[i] = coeff(&p, &key);
        }
    }
    assert!(w.iter().map(|x| x.abs()).sum::<I>() <= 2 * f.len() as I);
    let mut best = I::MAX;
    for mask in 0..1 << pins.len() {
        best = best.min(fibre(&specialize(&p, pins, mask), &free, &w)?);
    }
    assert_eq!(best % 8, 0);
    Some(best / 8)
}
fn brute(n: usize, f: &[Clause]) -> I {
    (0..1usize << n)
        .map(|x| {
            f.iter()
                .filter(|c| {
                    let mut word = 0;
                    for (j, &i) in c.vars.iter().enumerate() {
                        word |= (((x >> i) & 1) as u8) << j;
                    }
                    word == c.forbidden
                })
                .count() as I
        })
        .min()
        .unwrap()
}
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}
fn random_input(n: usize, m: usize, rng: &mut Rng) -> Vec<Clause> {
    (0..m)
        .map(|_| {
            let mut vars = [n; 3];
            for j in 0..3 {
                loop {
                    let i = rng.next() as usize % n;
                    if !vars.contains(&i) {
                        vars[j] = i;
                        break;
                    }
                }
            }
            Clause {
                vars,
                forbidden: (rng.next() % 8) as u8,
            }
        })
        .collect()
}
fn structured(n: usize, r: &mut Rng) -> Vec<Clause> {
    let w: Vec<I> = (0..n)
        .map(|_| (1 + r.next() % 2) as I * sign(r.next() % 2 == 0))
        .collect();
    let mut out = vec![];
    let g = sign(r.next() % 2 == 0);
    for i in 0..n {
        for j in i + 1..n {
            for k in j + 1..n {
                let c = g * w[i] * w[j] * w[k];
                for t in 0..8u8 {
                    if (0..3).map(|b| sign(t & (1 << b) != 0)).product::<I>() == c.signum() {
                        for _ in 0..c.abs() {
                            out.push(Clause {
                                vars: [i, j, k],
                                forbidden: t,
                            });
                        }
                    }
                }
            }
        }
    }
    for i in 0..n {
        let bit = (r.next() % 2) as u8;
        for _ in 0..r.next() % 3 {
            for t in 0..8u8 {
                if t & 1 == bit {
                    out.push(Clause {
                        vars: [i, (i + 1) % n, (i + 2) % n],
                        forbidden: t,
                    });
                }
            }
        }
    }
    out
}
fn main() {
    let mut rng = Rng(0x11dec);
    let (mut accepted, mut random) = (0, 0);
    for n in 3..=9 {
        for m in [0, 1, 3, 6, 12, 25] {
            for _ in 0..25 {
                let f = random_input(n, m, &mut rng);
                random += 1;
                if let Some(k) = solve(n, &f) {
                    assert_eq!(k, brute(n, &f));
                    accepted += 1;
                }
            }
        }
    }
    let mut dense = 0;
    for n in 4..=9 {
        for _ in 0..12 {
            let f = structured(n, &mut rng);
            assert_eq!(solve(n, &f), Some(brute(n, &f)));
            dense += 1;
        }
    }
    let mut nae = 0;
    for n in 3..=12 {
        let mut f = vec![];
        for i in 0..n {
            for j in i + 1..n {
                for k in j + 1..n {
                    for forbidden in [0, 7] {
                        f.push(Clause {
                            vars: [i, j, k],
                            forbidden,
                        });
                    }
                }
            }
        }
        assert_eq!(solve(n, &f), Some(brute(n, &f)));
        nae += 1;
    }
    for dim in 2..=7 {
        let n = (1usize << dim) - 1;
        let mut rows = vec![];
        for a in 1..=n {
            for b in a + 1..=n {
                let c = a ^ b;
                if b < c {
                    for forbidden in [0, 7] {
                        rows.push(Clause {
                            vars: [a - 1, b - 1, c - 1],
                            forbidden,
                        });
                    }
                }
            }
        }
        let blocks = (rows.len() / 2) as I;
        let expected = (blocks - (n / 2) as I) / 4;
        assert_eq!(solve(n, &rows), Some(expected));
        if n <= 15 {
            assert_eq!(expected, brute(n, &rows));
        }
        println!("Steiner system n={n}, blocks={blocks}, exact minimum {expected}.");
    }
    assert!(solve(
        2,
        &[Clause {
            vars: [0, 0, 1],
            forbidden: 0
        }]
    )
    .is_none());
    println!("Unrestricted controls: {accepted}/{random} recognized, all recognized minima agree with brute force.");
    println!(
        "Dense signed cubic inputs with fields: {dense}/{dense} recognized, every minimum agrees."
    );
    println!("Complete NAE inputs: {nae}/{nae} recognized, every minimum agrees. Malformed input rejected.");
}
