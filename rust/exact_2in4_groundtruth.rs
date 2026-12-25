//! Exhaustive ground-truth anchor for the r=4 two-odd-vertex exact-2-in-4 instance.
//! This is deliberately separate from the polynomial-calculus benchmark.

#[derive(Clone, Copy)]
struct Clause { vars: [usize; 4], rhs: u8 }

fn build() -> Vec<Clause> {
    let r = 4usize;
    let mut cs = Vec::new();
    for u in 0..r {
        cs.push(Clause { vars: [4*u, 4*u+1, 4*u+2, 4*u+3], rhs: 2 });
    }
    for v in 0..r {
        let mut e = [0usize; 4];
        for s in 0..4 { e[s] = 4 * ((v + r - s) % r) + s; }
        cs.push(Clause { vars: e, rhs: if v >= r - 2 { 1 } else { 2 } });
    }
    cs
}

fn main() {
    let clauses = build();
    let mut satisfying = Vec::new();
    for mask in 0u32..(1u32 << 16) {
        let ok = clauses.iter().all(|c| {
            c.vars.iter().map(|&v| ((mask >> v) & 1) as u8).sum::<u8>() == c.rhs
        });
        if ok { satisfying.push(mask); }
    }
    println!("r=4 n=16 clauses={} assignments=65536 satisfying={}", clauses.len(), satisfying.len());
    assert!(satisfying.is_empty());
    println!("ground_truth=UNSAT");
}
