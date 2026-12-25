//! Degree-one GF(3) audit for the same exact-2-in-4 / two-1-in-4 family.
//!
//! The equations are linear over GF(3): each row is `sum(x_i) = rhs`.
//! Gaussian elimination on the augmented matrix reports whether the degree-one
//! linear span contains the constant contradiction. This is separate from the
//! GF(2) sparse PC benchmark.

#[derive(Clone, Copy)]
struct Clause { vars: [usize; 4], rhs: i32 }

fn build(r: usize) -> (usize, Vec<Clause>) {
    let n = 4 * r;
    let mut cs = Vec::new();
    for u in 0..r { cs.push(Clause { vars: [4*u, 4*u+1, 4*u+2, 4*u+3], rhs: 2 }); }
    for v in 0..r {
        let mut e = [0usize; 4];
        for s in 0..4 { let u = (v + r - s) % r; e[s] = 4*u+s; }
        cs.push(Clause { vars: e, rhs: if v >= r-2 { 1 } else { 2 } });
    }
    (n, cs)
}

fn inv3(x: i32) -> i32 { match x.rem_euclid(3) { 1 => 1, 2 => 2, _ => 0 } }

fn gf3_linear_contradiction(n: usize, clauses: &[Clause]) -> bool {
    let mut a = vec![vec![0i32; n + 1]; clauses.len()];
    for (row, c) in clauses.iter().enumerate() {
        for &v in &c.vars { a[row][v] = (a[row][v] + 1).rem_euclid(3); }
        a[row][n] = (-c.rhs).rem_euclid(3);
    }
    let mut pivot_row = 0usize;
    for col in 0..n {
        let Some(r) = (pivot_row..a.len()).find(|&r| a[r][col] != 0) else { continue; };
        a.swap(pivot_row, r);
        let inv = inv3(a[pivot_row][col]);
        for j in col..=n { a[pivot_row][j] = (a[pivot_row][j] * inv).rem_euclid(3); }
        for r2 in 0..a.len() {
            if r2 == pivot_row { continue; }
            let factor = a[r2][col];
            if factor != 0 { for j in col..=n {
                a[r2][j] = (a[r2][j] - factor * a[pivot_row][j]).rem_euclid(3);
            }}
        }
        pivot_row += 1;
    }
    a.iter().any(|row| row[..n].iter().all(|&x| x == 0) && row[n] != 0)
}

fn main() {
    for r in [4usize, 5, 6, 8] {
        let (n, clauses) = build(r);
        let contradiction = gf3_linear_contradiction(n, &clauses);
        println!("r={} n={} clauses={} gf3_degree1_contradiction={}", r, n, clauses.len(), contradiction);
        assert!(contradiction);
    }
    println!("GF3_LINEAR_AUDIT exact=true");
}
