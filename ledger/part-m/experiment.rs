// Exact width-three resolution, followed by the Part L XOR extractor.
// A clause is a disjunction with the indicated positive and negative variables.
use std::cell::Cell;
use std::collections::{BTreeMap, HashSet};
use std::env;
thread_local! {static ACCEL:Cell<bool>=const{Cell::new(false)}; static CHECKS:Cell<usize>=const{Cell::new(0)}; static STEPS:Cell<usize>=const{Cell::new(0)};}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
struct C {
    p: u64,
    q: u64,
}
fn bits(mut m: u64) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if m == 0 {
            return None;
        }
        let i = m.trailing_zeros() as usize;
        m &= m - 1;
        Some(i)
    })
}
impl C {
    fn scope(self) -> u64 {
        self.p | self.q
    }
    fn size(self) -> usize {
        self.scope().count_ones() as usize
    }
    fn codes(self) -> impl Iterator<Item = usize> {
        bits(self.scope()).map(move |i| 2 * i + ((self.p >> i) & 1) as usize)
    }
    fn satisfied(self, x: u64) -> bool {
        (self.p & x) | (self.q & !x) != 0
    }
}
fn literal(i: usize, b: bool) -> C {
    let v = 1 << i;
    if b {
        C { p: v, q: 0 }
    } else {
        C { p: 0, q: v }
    }
}
fn mask(n: usize) -> u64 {
    assert!(n < 64);
    (1u64 << n) - 1
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Status {
    Clear,
    Res,
    Xor,
}
struct Closure {
    n: usize,
    seen: HashSet<C>,
    queue: [Vec<C>; 4],
    by: Vec<Vec<C>>,
    short: Vec<Vec<C>>,
    pairs: Vec<Vec<C>>,
    units: [u64; 2],
    conflict: bool,
}
impl Closure {
    fn new(n: usize) -> Self {
        Self {
            n,
            seen: HashSet::new(),
            queue: Default::default(),
            by: vec![vec![]; 2 * n],
            short: vec![vec![]; 2 * n],
            pairs: vec![vec![]; 4 * n * n],
            units: [0, 0],
            conflict: false,
        }
    }
    fn add(&mut self, c: C) {
        let k = c.size();
        if k == 0 {
            self.conflict = true;
            return;
        }
        if !self.seen.insert(c) {
            return;
        }
        if k == 1 {
            let s = (c.p != 0) as usize;
            if self.units[1 - s] & c.scope() != 0 {
                self.conflict = true;
            }
            self.units[s] |= c.scope();
        }
        self.queue[k].push(c);
    }
    fn resolve(c: C, d: C) -> Option<C> {
        let opp = c.p & d.q | c.q & d.p;
        if !opp.is_power_of_two() {
            return None;
        }
        let r = C {
            p: (c.p | d.p) & !opp,
            q: (c.q | d.q) & !opp,
        };
        (r.size() <= 3).then_some(r)
    }
    fn run(&mut self) {
        let l = 2 * self.n;
        let mut partners = Vec::new();
        while !self.conflict {
            let Some(c) = self.queue.iter_mut().find_map(|q| q.pop()) else {
                break;
            };
            let k = c.size();
            partners.clear();
            for a in c.codes() {
                let opposite = a ^ 1;
                if k < 3 {
                    partners.extend_from_slice(&self.by[opposite]);
                } else {
                    partners.extend_from_slice(&self.short[opposite]);
                    for b in c.codes().filter(|&b| b != a) {
                        partners.extend_from_slice(&self.pairs[opposite * l + b]);
                    }
                }
            }
            for &d in &partners {
                if let Some(r) = Self::resolve(c, d) {
                    self.add(r);
                }
                if self.conflict {
                    break;
                }
            }
            for a in c.codes() {
                self.by[a].push(c);
                if k < 3 {
                    self.short[a].push(c);
                } else {
                    for b in c.codes().filter(|&b| a != b) {
                        self.pairs[a * l + b].push(c);
                    }
                }
            }
        }
    }
    fn status(&self) -> Status {
        if self.conflict {
            return Status::Res;
        }
        let mut basis = [(0u64, false); 64];
        let mut insert = |mut row: u64, mut rhs: bool| {
            while row != 0 {
                let i = row.trailing_zeros() as usize;
                let (p, b) = basis[i];
                if p == 0 {
                    basis[i] = (row, rhs);
                    return false;
                }
                row ^= p;
                rhs ^= b;
            }
            rhs
        };
        for b in 0..2 {
            for i in bits(self.units[b]) {
                if insert(1 << i, b != 0) {
                    return Status::Xor;
                }
            }
        }
        let mut triples = BTreeMap::<u64, u8>::new();
        for &c in &self.seen {
            if c.size() != 3 {
                continue;
            }
            let mut corner = 0;
            for (j, i) in bits(c.scope()).enumerate() {
                corner |= ((c.q >> i) & 1) << j;
            }
            *triples.entry(c.scope()).or_default() |= 1 << corner;
        }
        for (s, forbidden) in triples {
            for (sector, rhs) in [(0x69, true), (0x96, false)] {
                if forbidden & sector == sector && insert(s, rhs) {
                    return Status::Xor;
                }
            }
        }
        Status::Clear
    }
}
// Optional measurement shortcut. A verified satisfying assignment certifies that
// sound resolution/XOR closure is clear. This answer is never returned to the
// search as a witness. Charge all lookahead nodes separately in the TSV.
fn quick_model(f: &[C], mut on: u64, mut off: u64, budget: &mut usize) -> Option<u64> {
    if *budget == 0 {
        return None;
    }
    *budget -= 1;
    loop {
        let mut v = [[0usize; 2]; 64];
        let mut force = [0u64; 2];
        let mut any = false;
        for &c in f {
            if (c.p & on) | (c.q & off) != 0 {
                continue;
            }
            let r = C {
                p: c.p & !off,
                q: c.q & !on,
            };
            match r.size() {
                0 => return None,
                1 => {
                    force[0] |= r.q;
                    force[1] |= r.p;
                }
                _ => {}
            }
            any = true;
            for j in r.codes() {
                v[j / 2][j % 2] += 1;
            }
        }
        if force[0] & force[1] != 0 {
            return None;
        }
        if !any {
            return Some(on);
        }
        if force != [0, 0] {
            off |= force[0];
            on |= force[1];
            continue;
        }
        let i = (0..64).max_by_key(|&i| v[i][0] + v[i][1]).unwrap();
        for b in [v[i][1] >= v[i][0], v[i][1] < v[i][0]] {
            if let Some(x) = quick_model(
                f,
                on | ((b as u64) << i),
                off | (((!b) as u64) << i),
                budget,
            ) {
                return Some(x);
            }
        }
        return None;
    }
}
fn probe(n: usize, f: &[C], pin: Option<(usize, bool)>) -> Status {
    if ACCEL.get() {
        let (on, off) = pin.map_or((0, 0), |(i, b)| if b { (1 << i, 0) } else { (0, 1 << i) });
        let mut budget = 512;
        let model = quick_model(f, on, off, &mut budget);
        STEPS.set(STEPS.get() + 512 - budget);
        if let Some(x) = model {
            assert!(f.iter().all(|&c| c.satisfied(x)) && x & on == on && x & off == 0);
            CHECKS.set(CHECKS.get() + 1);
            return Status::Clear;
        }
    }
    let mut cl = Closure::new(n);
    for &c in f {
        cl.add(c);
    }
    if let Some((i, b)) = pin {
        cl.add(literal(i, b));
    }
    cl.run();
    cl.status()
}
fn restricted(f: &[C], ones: u64, zeros: u64) -> Vec<C> {
    f.iter()
        .filter(|c| c.p & ones == 0 && c.q & zeros == 0)
        .map(|c| C {
            p: c.p & !zeros,
            q: c.q & !ones,
        })
        .collect()
}
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }
    fn under(&mut self, n: usize) -> usize {
        let m = n as u64;
        let threshold = m.wrapping_neg() % m;
        loop {
            let x = self.next();
            if x >= threshold {
                return (x % m) as usize;
            }
        }
    }
}
fn random(n: usize, m: usize, seed: u64) -> Vec<C> {
    let mut rng = Rng(seed);
    (0..m)
        .map(|_| {
            let mut s = 0u64;
            while s.count_ones() < 3 {
                s |= 1 << rng.under(n);
            }
            let p = rng.next() & s;
            C { p, q: s ^ p }
        })
        .collect()
}
#[derive(Default)]
struct Stats {
    split: u64,
    depth: usize,
    forced: u64,
    closures: u64,
    res: u64,
    xor: u64,
    nodes: u64,
}
impl Stats {
    fn check(&mut self, n: usize, f: &[C], pin: Option<(usize, bool)>) -> bool {
        self.closures += 1;
        let ans = probe(n, f, pin);
        match ans {
            Status::Res => self.res += 1,
            Status::Xor => self.xor += 1,
            _ => (),
        }
        ans != Status::Clear
    }
}
fn solve(
    n: usize,
    f0: &[C],
    mut on: u64,
    mut off: u64,
    depth: usize,
    do_probe: bool,
    stats: &mut Stats,
) -> Option<u64> {
    stats.nodes += 1;
    stats.depth = stats.depth.max(depth);
    loop {
        let f = restricted(f0, on, off);
        if f.iter().any(|c| c.size() == 0) {
            return None;
        }
        if f.is_empty() {
            return Some(on);
        }
        if let Some(c) = f.iter().find(|c| c.size() == 1) {
            on |= c.p;
            off |= c.q;
            continue;
        }
        let mut votes = [[0usize; 2]; 64];
        for &c in &f {
            for j in c.codes() {
                votes[j / 2][j % 2] += 1;
            }
        }
        let mut vars: Vec<_> = (0..n).filter(|&i| votes[i] != [0, 0]).collect();
        vars.sort_by_key(|&i| (std::cmp::Reverse(votes[i][0] + votes[i][1]), i));
        let trial = vars
            .iter()
            .fold(on, |x, &i| x | ((votes[i][1] >= votes[i][0]) as u64) << i);
        if f0.iter().all(|&c| c.satisfied(trial)) {
            return Some(trial);
        }
        if do_probe {
            if stats.check(n, &f, None) {
                return None;
            }
            let mut forced = None;
            for &v in &vars {
                for b in [false, true] {
                    if stats.check(n, &f, Some((v, b))) {
                        forced = Some((v, !b));
                        break;
                    }
                }
                if forced.is_some() {
                    break;
                }
            }
            if let Some((i, b)) = forced {
                stats.forced += 1;
                if b {
                    on |= 1 << i;
                } else {
                    off |= 1 << i;
                }
                continue;
            }
        }
        let v = vars[0];
        stats.split += 1;
        let preferred = votes[v][1] >= votes[v][0];
        for b in [preferred, !preferred] {
            let ans = solve(
                n,
                f0,
                on | ((b as u64) << v),
                off | (((!b) as u64) << v),
                depth + 1,
                do_probe,
                stats,
            );
            if ans.is_some() {
                return ans;
            }
        }
        return None;
    }
}
fn random_trial(n: usize, id: usize) {
    CHECKS.set(0);
    STEPS.set(0);
    let m = (21 * n + 2) / 5;
    let seed = (n as u64) << 32 | id as u64;
    let f = random(n, m, seed);
    let base = probe(n, &f, None);
    let mut root = [0usize; 3];
    if base == Status::Clear {
        for i in 0..n {
            for b in [false, true] {
                match probe(n, &f, Some((i, b))) {
                    Status::Clear => root[0] += 1,
                    Status::Res => root[1] += 1,
                    Status::Xor => root[2] += 1,
                }
            }
        }
    }
    let mut s = Stats::default();
    let mut vanilla = Stats::default();
    let answer = solve(n, &f, 0, 0, 0, true, &mut s);
    let plain = solve(n, &f, 0, 0, 0, false, &mut vanilla);
    assert_eq!(answer.is_some(), plain.is_some());
    if let Some(x) = answer {
        assert!(f.iter().all(|&c| c.satisfied(x)));
    }
    if n <= 18 {
        assert_eq!(
            answer.is_some(),
            (0..1u64 << n).any(|x| f.iter().all(|&c| c.satisfied(x)))
        );
    }
    println!(
        "{n}\t{m}\t{id}\t{base:?}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
        root[0],
        root[1],
        root[2],
        answer.is_some() as u8,
        s.split,
        s.depth,
        s.forced,
        s.closures,
        s.res,
        s.xor,
        vanilla.split,
        vanilla.depth,
        CHECKS.get(),
        STEPS.get()
    );
}
// Cyclic 3-by-4 lift of the complete base incidence graph. Each edge gets its own Boolean variable.
fn matching(k: usize, seed: Option<u64>) -> (usize, Vec<C>) {
    let n = 12 * k;
    assert!(n <= 63);
    let mut f = Vec::new();
    let mut holes = vec![0u64; 3 * k];
    let mut rng = Rng(seed.unwrap_or(0));
    let mut perm = vec![vec![]; 12];
    for p in &mut perm {
        p.extend(0..k);
        for j in (1..k).rev() {
            let h = rng.under(j + 1);
            p.swap(j, h);
        }
    }
    for r in 0..4 {
        for v in 0..k {
            let mut pigeon = 0;
            for j in 0..3 {
                let e = 1 << (3 * (r * k + v) + j);
                pigeon |= e;
                holes[j * k
                    + if seed.is_some() {
                        perm[r * 3 + j][v]
                    } else {
                        (v + r * j) % k
                    }] |= e;
            }
            f.push(C { p: pigeon, q: 0 });
        }
    }
    for h in holes {
        for i in bits(h) {
            for j in bits(h).filter(|&j| j < i) {
                f.push(C {
                    p: 0,
                    q: (1 << i) | (1 << j),
                });
            }
        }
    }
    (n, f)
}
// Orient every edge toward one endpoint. Each vertex asks for at least two incoming edges.
// Removing edge (0,1) leaves 2v-1 edges for demand 2v.
fn orientation(v: usize, plane: bool) -> (usize, Vec<C>) {
    assert!((5..=31).contains(&v));
    let mut positions = vec![Vec::new(); v];
    let mut n = 0;
    let mut edges = Vec::new();
    if plane {
        let k = v / 2;
        assert!(v % 2 == 0 && k >= 4);
        let shifts = if k >= 11 { [0, 1, 3, 9] } else { [0, 1, 2, 3] };
        for i in 0..k {
            for d in shifts {
                edges.push((i, k + (i + d) % k));
            }
        }
    } else {
        for a in 0..v {
            for d in [1, 2] {
                edges.push((a, (a + d) % v));
            }
        }
    }
    for (a, b) in edges.into_iter().skip(1) {
        positions[a].push(literal(n, false));
        positions[b].push(literal(n, true));
        n += 1;
    }
    let mut f = Vec::new();
    for row in positions {
        for omitted in 0..row.len() {
            let mut c = C { p: 0, q: 0 };
            for (j, l) in row.iter().enumerate() {
                if j != omitted {
                    c.p |= l.p;
                    c.q |= l.q;
                }
            }
            f.push(c);
        }
    }
    (n, f)
}
fn switch(t: usize) -> (usize, Vec<C>) {
    let mut f = Vec::new();
    for (scope, odd, skip) in [
        ([0, 1, 2], true, true),
        ([0, 3, 4], false, false),
        ([1, 3, 5], false, false),
        ([2, 4, 5], false, false),
    ] {
        for x in 0u8..8 {
            if (x.count_ones() % 2 == 1) == odd || (skip && x == 0) {
                continue;
            }
            let mut c = C { p: 0, q: 0 };
            for (j, &v) in scope.iter().enumerate() {
                let l = literal(v, x & (1 << j) == 0);
                c.p |= l.p;
                c.q |= l.q;
            }
            f.push(c)
        }
    }
    f.push(C {
        p: 1 | 1 << 6 | 1 << 7,
        q: 0,
    });
    f.push(C {
        p: 2 | 4,
        q: 1 << 6,
    });
    for i in 0..t {
        f.push(C {
            p: 1 << (8 + i) | 1 << 3,
            q: 1 << 7,
        });
        f.push(C {
            p: 1 << (8 + i),
            q: 1 << 7 | 1 << 3,
        });
    }
    (8 + t, f)
}
fn main() {
    let args: Vec<_> = env::args().collect();
    if args[1] == "switch" {
        for t in 0..=8 {
            let (n, f) = switch(t);
            for b in [false, true] {
                let mut cl = Closure::new(n);
                for &c in &f {
                    cl.add(c)
                }
                cl.add(literal(7, b));
                let raw = cl.status();
                cl.run();
                println!("t={t} z={b} initial={raw:?} saturated={:?}", cl.status());
            }
        }
    } else if args[1] == "matching" || args[1] == "orient" || args[1] == "bip" {
        let k = args[2].parse().unwrap();
        let (mut n, mut f) = if args[1] != "matching" {
            orientation(k, args[1] == "bip")
        } else {
            matching(k, args.get(3).map(|s| s.parse().unwrap()))
        };
        if args.get(4).is_some_and(|s| s == "strict") {
            f = f
                .into_iter()
                .flat_map(|c| {
                    if c.size() == 2 {
                        vec![
                            C {
                                p: c.p | 1 << n,
                                q: c.q,
                            },
                            C {
                                p: c.p,
                                q: c.q | 1 << n,
                            },
                        ]
                    } else {
                        vec![c]
                    }
                })
                .collect();
            n += 1;
        }
        let base = probe(n, &f, None);
        let mut statuses = [0; 3];
        if base == Status::Clear {
            for v in 0..n {
                for b in [false, true] {
                    statuses[probe(n, &f, Some((v, b))) as usize] += 1;
                }
            }
        }
        println!(
            "k={k} vars={n} clauses={} root={base:?} pins(clear,res,xor)={statuses:?}",
            f.len()
        );
    } else if args[1] == "random" || args[1] == "fast" {
        ACCEL.set(args[1] == "fast");
        let n: usize = args[2].parse().unwrap();
        assert!((3..64).contains(&n));
        for i in args[3].parse().unwrap()..args[4].parse().unwrap() {
            random_trial(n, i);
        }
    } else if args[1] == "check" {
        let mut cases = 0;
        for n in 3..=8 {
            for id in 0..50 {
                let f = random(n, (21 * n + 2) / 5, id);
                for i in 0..n {
                    for b in [false, true] {
                        if probe(n, &f, Some((i, b))) != Status::Clear {
                            assert!(!(0..=mask(n)).any(
                                |x| (x >> i & 1 != 0) == b && f.iter().all(|&c| c.satisfied(x))
                            ));
                        }
                        cases += 1;
                    }
                }
            }
        }
        println!("{cases} pin soundness checks");
    } else {
        panic!("expected matching, random or check")
    }
}
