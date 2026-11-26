// search_flip_minima.rs — Fable · 2026-11-26T00:20Z (UTC)
// Searches for the exact obstruction the §86-§89 census located at the BOX BOUNDARY:
// a SATISFIABLE 3-CNF and a Boolean assignment s with at least one violated clause at which NO flip of
// 1, 2 or 3 variables decreases the number of violated clauses.  At a vertex of [-1,1]^N the {1,2,3}-sparse
// continuous moves inside the box ARE the 1-, 2- and 3-flips, so such a witness refutes the boundary half
// of Sheet 003's Keystone C-1 escape (claims 088, 090, 095, 099) and of Path PNP-1.
//
// Then it MINIMISES the witness (drops clauses while keeping: satisfiable, s violated >= 1, no improving
// flip of size <= 3) so the result is small enough to encode and `decide` in Lean.
//   rustc -O rust/search_flip_minima.rs -o /tmp/sfm && /tmp/sfm

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { let mut x = self.0; x ^= x << 13; x ^= x >> 7; x ^= x << 17; self.0 = x; x }
    fn below(&mut self, n: usize) -> usize { (self.next() % (n as u64)) as usize }
}

type Clause = [(usize, bool); 3]; // (var, polarity): satisfied when assignment[var] == polarity

fn violated(cls: &[Clause], a: &[bool]) -> usize {
    cls.iter().filter(|c| !c.iter().any(|&(v, p)| a[v] == p)).count()
}
fn satisfiable(cls: &[Clause], n: usize) -> Option<Vec<bool>> {
    // exhaustive for n <= 24
    for mask in 0u32..(1u32 << n) {
        let a: Vec<bool> = (0..n).map(|i| (mask >> i) & 1 == 1).collect();
        if violated(cls, &a) == 0 { return Some(a); }
    }
    None
}
/// best improvement over all flips of size <= 3 (returns the most negative delta, and the flip)
fn best_flip(cls: &[Clause], a: &[bool], n: usize) -> (i64, Vec<usize>) {
    let base = violated(cls, a) as i64;
    let mut best = (0i64, Vec::new());
    let mut b = a.to_vec();
    for i in 0..n {
        b[i] = !b[i];
        let d = violated(cls, &b) as i64 - base;
        if d < best.0 { best = (d, vec![i]); }
        for j in (i + 1)..n {
            b[j] = !b[j];
            let d = violated(cls, &b) as i64 - base;
            if d < best.0 { best = (d, vec![i, j]); }
            for k in (j + 1)..n {
                b[k] = !b[k];
                let d = violated(cls, &b) as i64 - base;
                if d < best.0 { best = (d, vec![i, j, k]); }
                b[k] = !b[k];
            }
            b[j] = !b[j];
        }
        b[i] = !b[i];
    }
    best
}
fn planted(n: usize, m: usize, rng: &mut Rng) -> (Vec<Clause>, Vec<bool>) {
    let hidden: Vec<bool> = (0..n).map(|_| rng.below(2) == 1).collect();
    let mut cls = Vec::with_capacity(m);
    while cls.len() < m {
        let mut v = [0usize; 3];
        v[0] = rng.below(n); v[1] = rng.below(n); v[2] = rng.below(n);
        if v[0] == v[1] || v[1] == v[2] || v[0] == v[2] { continue; }
        let mut p = [false; 3];
        for k in 0..3 { p[k] = rng.below(2) == 1; }
        if !(0..3).any(|k| hidden[v[k]] == p[k]) { let k = rng.below(3); p[k] = hidden[v[k]]; }
        cls.push([(v[0], p[0]), (v[1], p[1]), (v[2], p[2])]);
    }
    (cls, hidden)
}

fn show(cls: &[Clause], a: &[bool]) {
    print!("  clauses: ");
    for c in cls.iter() {
        print!("(");
        for (t, &(v, p)) in c.iter().enumerate() {
            if t > 0 { print!(" "); }
            print!("{}{}", if p { "" } else { "!" }, v);
        }
        print!(") ");
    }
    println!();
    print!("  stuck assignment: ");
    for (i, &b) in a.iter().enumerate() { print!("{}{}", if b { "+" } else { "-" }, i); if i + 1 < a.len() { print!(" "); } }
    println!();
}

fn main() {
    println!("search_flip_minima — Fable 2026-11-26T00:20Z");
    println!("looking for: satisfiable 3-CNF + assignment with >=1 violated clause and NO improving flip of size <=3\n");
    let mut rng = Rng(0x2545F4914F6CDD1D);
    let mut found: Option<(usize, Vec<Clause>, Vec<bool>)> = None;
    'outer: for &n in [8usize, 9, 10, 11, 12, 13, 14].iter() {
        for &ratio in [4.0f64, 4.5, 5.0, 5.5, 6.0, 7.0].iter() {
            let m = (ratio * n as f64).round() as usize;
            for _trial in 0..4000 {
                let (cls, hidden) = planted(n, m, &mut rng);
                // random start, 1-flip descent to a 1-flip minimum, then test <=3 flips
                let mut a: Vec<bool> = (0..n).map(|_| rng.below(2) == 1).collect();
                loop {
                    let base = violated(&cls, &a) as i64;
                    let mut moved = false;
                    for i in 0..n {
                        a[i] = !a[i];
                        if (violated(&cls, &a) as i64) < base { moved = true; break; }
                        a[i] = !a[i];
                    }
                    if !moved { break; }
                }
                if violated(&cls, &a) == 0 { continue; }
                let (d, _) = best_flip(&cls, &a, n);
                if d < 0 { continue; }
                // a is stuck against all <=3 flips with >=1 violated; confirm the instance is satisfiable
                if satisfiable(&cls, n).is_none() { continue; }
                let _ = hidden;
                println!("FOUND at N = {}, M = {}, violated = {}", n, m, violated(&cls, &a));
                found = Some((n, cls, a));
                break 'outer;
            }
        }
    }
    let (n, cls, a) = match found {
        Some(f) => f,
        None => { println!("none found in the searched range"); return; }
    };
    show(&cls, &a);
    // minimise: drop clauses while keeping satisfiable, violated >= 1, no improving flip of size <= 3
    let mut cur = cls.clone();
    let mut changed = true;
    while changed {
        changed = false;
        for idx in 0..cur.len() {
            let mut trial = cur.clone();
            trial.remove(idx);
            if trial.is_empty() { continue; }
            if violated(&trial, &a) == 0 { continue; }
            if best_flip(&trial, &a, n).0 < 0 { continue; }
            if satisfiable(&trial, n).is_none() { continue; }
            cur = trial; changed = true; break;
        }
    }
    // drop unused variables by renaming
    let mut used: Vec<usize> = Vec::new();
    for c in cur.iter() { for &(v, _) in c.iter() { if !used.contains(&v) { used.push(v); } } }
    used.sort();
    let remap = |v: usize| used.iter().position(|&u| u == v).unwrap();
    let small: Vec<Clause> = cur.iter()
        .map(|c| [(remap(c[0].0), c[0].1), (remap(c[1].0), c[1].1), (remap(c[2].0), c[2].1)])
        .collect();
    let sa: Vec<bool> = used.iter().map(|&v| a[v]).collect();
    println!("\nMINIMISED: N = {}, M = {}, violated at the stuck point = {}",
             used.len(), small.len(), violated(&small, &sa));
    show(&small, &sa);
    println!("  satisfiable: {}", satisfiable(&small, used.len()).is_some());
    println!("  best flip delta (<=3): {:?}", best_flip(&small, &sa, used.len()).0);
    // Lean-ready literal lists: variable index and polarity as the project encodes it
    println!("\nLean form (Formula3 {} {}): clauses as (vars, negated?)", used.len(), small.len());
    for c in small.iter() {
        println!("    (![{}, {}, {}], ![{}, {}, {}]),",
                 c[0].0, c[1].0, c[2].0,
                 if c[0].1 { "false" } else { "true" },
                 if c[1].1 { "false" } else { "true" },
                 if c[2].1 { "false" } else { "true" });
    }
    print!("  stuck vertex (true/false per variable): ![");
    for (i, &b) in sa.iter().enumerate() { print!("{}{}", b, if i + 1 < sa.len() { ", " } else { "" }); }
    println!("]");
}
