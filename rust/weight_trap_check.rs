// Sonnet 2026-11-26: independent check of the combinatorial core of `weightTrap` (lean/ProjectC.lean, §100).
// 45 variables, 22 clauses.  Clause 0 = (x0 | x1 | x2).  For core i in 0..3 and t in 0..7 the support clause is (!x_i | y | z)
// with y = 3 + 14 i + 2 t, z = 4 + 14 i + 2 t.  Enumerates EVERY set of at most three variables set true, from the all-false
// vertex, and reports: (a) the number of such sets, (b) the minimum number of violated clauses over sets that repair clause 0,
// (c) the minimum over those sets of  (violated clauses) - 4  -- the worst-case weighted gain margin when the weights lie in [1,4]
//     (repair gains at most 4, each broken clause costs at least 1).
// Build and run:  rustc -O rust/weight_trap_check.rs -o /tmp/weight_trap_check && /tmp/weight_trap_check
fn clause(j: usize) -> ([usize; 3], [bool; 3]) {
    if j == 0 { return ([0, 1, 2], [false, false, false]); }
    let u = j - 1; let i = u / 7; let t = u % 7;
    ([i, 3 + 14 * i + 2 * t, 4 + 14 * i + 2 * t], [true, false, false])
}
fn holds(j: usize, b: &[bool; 45]) -> bool {
    let (v, p) = clause(j);
    (0..3).any(|k| b[v[k]] == !p[k])
}
fn main() {
    let mut sets = 0u64; let mut min_viol_repair = u32::MAX; let mut repairing = 0u64;
    let mut check = |s: &[usize]| {
        let mut b = [false; 45];
        for &x in s { b[x] = true; }
        sets += 1;
        let viol: u32 = (0..22).filter(|&j| !holds(j, &b)).count() as u32;
        if holds(0, &b) { repairing += 1; if viol < min_viol_repair { min_viol_repair = viol; } }
    };
    check(&[]);
    for a in 0..45 { check(&[a]); }
    for a in 0..45 { for b in a + 1..45 { check(&[a, b]); } }
    for a in 0..45 { for b in a + 1..45 { for c in b + 1..45 { check(&[a, b, c]); } } }
    println!("sets of at most 3 true variables: {}", sets);
    println!("sets that repair clause 0: {}", repairing);
    println!("minimum violated clauses over repairing sets: {}", min_viol_repair);
    println!("worst-case weighted margin with weights in [1,4]: {} (positive means no weighted descent)", min_viol_repair as i64 - 4);
    assert_eq!(sets, 1 + 45 + 990 + 14190);
    assert!(min_viol_repair >= 5);
}
