// rs190 -- Fable 2026-12-01T05:10:00Z.  Project C, Answer Group G (Layer 52), reach of the
// Hall-capacity cut.
//
// QUESTION.  partG_thm1/thm2 (and Fable's s209_hall_capacity_global / _subset, which prove the
// summed form for every graph) certify a deficit only when a vertex carries its COMPLETE
// omit-one capacity row: for a 4-set of literals z1..z4, all four clauses
// (z2|z3|z4), (z1|z3|z4), (z1|z2|z4), (z1|z2|z3) present with the SAME polarity on each
// variable.  The ASI states the raw frequency is O(n^-4) and proposes recovering missing rows by
// width-<=3 resolution.  This run measures both, exactly, on random 3-CNF at the threshold
// density, and also counts rows that are one clause short (recoverable in principle).
//
// Everything here is exact integer counting.  No floating point, no claim beyond the counts.

use std::collections::HashSet;

const INSTANCES: usize = 20;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545F4914F6CDD1D)
    }
    fn below(&mut self, k: usize) -> usize { (self.next() % (k as u64)) as usize }
}

/// a literal is 2*var + (0 for positive, 1 for negative)
fn gen(n: usize, m: usize, rng: &mut Rng) -> Vec<[u32; 3]> {
    let mut cs = Vec::with_capacity(m);
    for _ in 0..m {
        let a = rng.below(n);
        let mut b = rng.below(n); while b == a { b = rng.below(n); }
        let mut c = rng.below(n); while c == a || c == b { c = rng.below(n); }
        let mut t = [ (2*a + rng.below(2)) as u32,
                      (2*b + rng.below(2)) as u32,
                      (2*c + rng.below(2)) as u32 ];
        t.sort_unstable();
        cs.push(t);
    }
    cs
}

/// count complete omit-one capacity rows: 4-sets of literals all four of whose 3-subsets
/// are clauses of the formula, and 4-sets with exactly 3 of the 4 present.
fn count_rows(cs: &[[u32; 3]], lits_by_var: &Vec<Vec<u32>>, n: usize) -> (usize, usize) {
    let set: HashSet<[u32; 3]> = cs.iter().cloned().collect();
    let mut complete = 0usize;
    let mut three_of_four = 0usize;
    let mut seen: HashSet<[u32; 4]> = HashSet::new();
    for c in cs {
        for v in 0..n {
            // the 4th literal must be on a variable not already in the clause
            if c.iter().any(|&l| (l / 2) as usize == v) { continue; }
            for pol in 0..2u32 {
                let d = (2 * v as u32) + pol;
                let mut q = [c[0], c[1], c[2], d];
                q.sort_unstable();
                if !seen.insert(q) { continue; }
                let mut present = 0;
                for omit in 0..4 {
                    let mut t = [0u32; 3];
                    let mut j = 0;
                    for k in 0..4 { if k != omit { t[j] = q[k]; j += 1; } }
                    // t is already sorted since q is sorted
                    if set.contains(&t) { present += 1; }
                }
                if present == 4 { complete += 1; }
                else if present == 3 { three_of_four += 1; }
            }
        }
    }
    let _ = lits_by_var;
    (complete, three_of_four)
}

/// one-step width-<=3 resolvents: two clauses sharing exactly one complementary literal pair
/// AND one further literal in common, so the resolvent has width <= 3.
fn width3_resolvents(cs: &[[u32; 3]]) -> Vec<[u32; 3]> {
    let mut out: HashSet<[u32; 3]> = HashSet::new();
    let m = cs.len();
    for i in 0..m {
        for j in (i + 1)..m {
            // find complementary pairs
            let mut comp: Option<(u32, u32)> = None;
            let mut ncomp = 0;
            for &a in cs[i].iter() {
                for &b in cs[j].iter() {
                    if a / 2 == b / 2 && a != b { ncomp += 1; comp = Some((a, b)); }
                }
            }
            if ncomp != 1 { continue; }
            let (a, b) = comp.unwrap();
            let mut res: Vec<u32> = Vec::new();
            for &l in cs[i].iter() { if l != a { res.push(l); } }
            for &l in cs[j].iter() { if l != b && !res.contains(&l) { res.push(l); } }
            if res.len() <= 3 && res.len() == 3 {
                let mut t = [res[0], res[1], res[2]];
                t.sort_unstable();
                out.insert(t);
            }
        }
    }
    out.into_iter().collect()
}

fn main() {
    println!("rs190  Fable 2026-12-01T05:10:00Z  alpha=4.26  instances per n = {}", INSTANCES);
    println!("    n     m   rows_raw  rows_3of4  w3_resolvents  rows_after_res");
    let mut rng = Rng(0x5DEECE66D1234567);
    for &n in &[50usize, 100, 200, 400] {
        let m = (4.26 * n as f64).round() as usize;
        let mut tot_rows = 0usize;
        let mut tot_3of4 = 0usize;
        let mut tot_res = 0usize;
        let mut tot_rows_after = 0usize;
        for _ in 0..INSTANCES {
            let cs = gen(n, m, &mut rng);
            let lbv: Vec<Vec<u32>> = vec![Vec::new(); n];
            let (c0, t0) = count_rows(&cs, &lbv, n);
            tot_rows += c0;
            tot_3of4 += t0;
            let res = width3_resolvents(&cs);
            tot_res += res.len();
            let mut aug = cs.clone();
            for r in res { if !aug.contains(&r) { aug.push(r); } }
            let (c1, _) = count_rows(&aug, &lbv, n);
            tot_rows_after += c1;
        }
        println!("{:>5} {:>5} {:>10} {:>10} {:>14} {:>15}",
                 n, m, tot_rows, tot_3of4, tot_res, tot_rows_after);
    }
    println!("# rows_raw       : complete omit-one capacity rows in the raw formula (summed over {} instances)", INSTANCES);
    println!("# rows_3of4      : 4-literal sets with exactly three of the four omit-one clauses present");
    println!("# w3_resolvents  : distinct width-3 resolvents derivable in ONE step");
    println!("# rows_after_res : complete rows after adding all one-step width-3 resolvents");
}
