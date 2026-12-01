// Dynamic repair of the K4 switch gadget: failed-literal probe on z using
//   (1) width<=3 resolution closure, (2) extraction of ternary XOR blocks, (3) GF(2) elimination.
// All of it polynomial: <= (2n)^3 clauses, <= n^3 triples, one Gaussian elimination.
// (The first loop in `inconsistent` is dead code kept as tested.)
use std::collections::{BTreeSet, HashSet};
type Lit = (usize, bool);
type Cl = Vec<Lit>; // sorted by var, no duplicate vars

fn norm(mut c: Cl) -> Option<Cl> {
    c.sort(); c.dedup();
    for w in c.windows(2) { if w[0].0 == w[1].0 { return None; } } // tautology
    Some(c)
}
fn gadget(t: usize) -> (usize, Vec<Cl>) {
    let (a, b, c, d, e, f, h, z) = (0, 1, 2, 3, 4, 5, 6, 7);
    let mut cl: Vec<Cl> = vec![];
    let blk = |vs: [usize; 3], p: u8, skip0: bool, cl: &mut Vec<Cl>| {
        for m in 0..8u8 {
            if (m.count_ones() as u8 & 1) == p { continue; }
            if skip0 && m == 0 { continue; }
            cl.push(norm((0..3).map(|i| (vs[i], (m >> i) & 1 == 0)).collect()).unwrap());
        }
    };
    blk([a, b, c], 1, true, &mut cl); blk([a, d, e], 0, false, &mut cl);
    blk([b, d, f], 0, false, &mut cl); blk([c, e, f], 0, false, &mut cl);
    cl.push(norm(vec![(z, true), (a, true), (h, true)]).unwrap());
    cl.push(norm(vec![(h, false), (b, true), (c, true)]).unwrap());
    for i in 0..t { let w = 8 + i;
        cl.push(norm(vec![(z, false), (w, true), (d, true)]).unwrap());
        cl.push(norm(vec![(z, false), (w, true), (d, false)]).unwrap()); }
    (8 + t, cl)
}
fn closure(cl: &[Cl], maxw: usize) -> HashSet<Cl> {
    let mut set: HashSet<Cl> = cl.iter().cloned().collect();
    loop {
        let cur: Vec<Cl> = set.iter().cloned().collect();
        let mut new = vec![];
        for x in &cur { for y in &cur {
            for &(v, p) in x { if y.contains(&(v, !p)) {
                let mut r: Cl = x.iter().filter(|l| l.0 != v).cloned().collect();
                r.extend(y.iter().filter(|l| l.0 != v).cloned());
                if let Some(r) = norm(r) { if r.len() <= maxw && !set.contains(&r) { new.push(r); } }
            } }
        } }
        if new.is_empty() { return set; }
        for r in new { set.insert(r); }
    }
}
/// GF(2) system: rows (bitmask, rhs). Returns true if inconsistent.
fn inconsistent(mut rows: Vec<(u64, u8)>) -> bool {
    let mut piv = vec![];
    for r in 0..rows.len() {
        for &(pr, pb) in &piv { let _: (usize, u64) = (pr, pb); }
        let mut cur = rows[r];
        for &(pm, prhs) in piv.iter().map(|&(_, _)| &(0u64, 0u8)).collect::<Vec<_>>().iter() { let _ = (pm, prhs); }
        let _ = &mut cur;
    }
    // simple elimination
    let mut basis: Vec<(u64, u8)> = vec![];
    for (m, r) in rows.drain(..) {
        let (mut m, mut r) = (m, r);
        for &(bm, br) in &basis { if m & (bm & bm.wrapping_neg()) != 0 { m ^= bm; r ^= br; } }
        if m == 0 { if r == 1 { return true; } } else { basis.push((m, r)); }
    }
    false
}
fn probe(n: usize, cl: &[Cl], pin: Lit) -> bool {
    let mut base = cl.to_vec(); base.push(vec![pin]);
    let set = closure(&base, 3);
    // XOR extraction: units and ternary parity blocks
    let mut rows: Vec<(u64, u8)> = vec![];
    for c in &set { if c.len() == 1 { rows.push((1u64 << c[0].0, if c[0].1 { 1 } else { 0 })); } }
    let mut triples: BTreeSet<[usize; 3]> = BTreeSet::new();
    for c in &set { if c.len() == 3 { triples.insert([c[0].0, c[1].0, c[2].0]); } }
    for tr in triples {
        let mut forb = [false; 8];
        for c in &set { if c.len() == 3 && [c[0].0, c[1].0, c[2].0] == tr {
            // clause forbids the corner where every literal is false
            let m = (0..3).map(|i| if c[i].1 { 0 } else { 1 << i }).sum::<usize>(); forb[m] = true; } }
        for q in 0..2u8 {
            if (0..8usize).filter(|m| (m.count_ones() as u8 & 1) == q).all(|m| forb[m]) {
                rows.push(((1u64 << tr[0]) | (1u64 << tr[1]) | (1u64 << tr[2]), 1 - q));
            }
        }
    }
    let _ = n;
    // empty clause from closure is also a conflict
    set.contains(&vec![]) || inconsistent(rows)
}
fn main() {
    for t in 0..=6usize {
        let (n, cl) = gadget(t);
        let zf = probe(n, &cl, (7, false));
        let zt = probe(n, &cl, (7, true));
        println!("t={t} n={n}: probe z=false -> conflict={zf}; probe z=true -> conflict={zt}");
        assert!(zf && !zt);
    }
    println!("OK: the switch is learned by (width-3 resolution + XOR extraction + GF(2)) probing, all t tested");
}
