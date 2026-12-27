//! Independent integrity checker for the retained S383 n=20 artifact.
//! It deliberately recomputes class membership and all 2^20 assignments from
//! the retained clause list, including the incidence residual that the source
//! report called “zero slack”.  At n=20,m=26 the exact residual is 4n-3m=2.

const C: [[usize; 3]; 26] = [
    [1,2,12],[5,6,16],[0,4,5],[2,8,16],[1,7,13],[4,10,11],
    [6,17,18],[9,10,19],[7,12,15],[0,1,16],[11,13,14],[2,9,15],
    [6,8,15],[12,13,16],[10,15,17],[5,8,12],[1,4,18],[5,13,18],
    [3,7,19],[7,11,18],[8,9,17],[3,9,14],[11,17,19],[0,3,10],
    [2,4,6],[0,14,19],
];

fn main() {
    let n = 20usize;
    let mut degree = [0usize; 20];
    let mut pairs = std::collections::BTreeSet::new();
    let mut proper = true;
    for q in C {
        proper &= q[0] != q[1] && q[0] != q[2] && q[1] != q[2];
        for i in 0..3 { degree[q[i]] += 1; }
        for i in 0..3 { for j in (i+1)..3 {
            let p = (q[i].min(q[j]), q[i].max(q[j]));
            assert!(pairs.insert(p), "repeated primal pair {:?}", p);
        }}
    }
    let mut sat = false;
    for a in 0u32..(1u32 << n) {
        if C.iter().all(|q| {
            let x = (a >> q[0]) & 1;
            let y = (a >> q[1]) & 1;
            let z = (a >> q[2]) & 1;
            !(x == y && y == z)
        }) { sat = true; break; }
    }
    let residual = 4 * n - 3 * C.len();
    println!(
        "n={} m={} proper={} pair_linear=true max_degree={} unsat_exhaustive={} 3m={} 4n={} residual={} exact_zero_slack={}",
        n, C.len(), proper, degree.iter().max().unwrap(), !sat,
        3 * C.len(), 4 * n, residual, residual == 0
    );
    assert!(proper && !sat && degree.iter().max() == Some(&4));
    assert_eq!(residual, 2);
}
