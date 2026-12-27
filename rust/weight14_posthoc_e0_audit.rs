//! Mechanism-15 refutation-detector audit.
//!
//! This deliberately separates two questions that are easy to conflate:
//!
//! 1. incremental row reduction: does a generated row reduce to the singleton
//!    constant row `[0]` while the basis is being built?
//! 2. finished-basis membership: after every generated row has been processed,
//!    does the final row space contain the target constant row `[0]`?
//!
//! The first test is sound when every generated row is fully reduced against
//! the current echelon basis.  The second test is an independent audit of that
//! invariant.  This file is intentionally standalone and uses the corrected v2
//! normal/exceptional row semantics from `weight14_extension_*_v2.rs`.

use std::collections::HashMap;

fn mons(n: usize, d: usize) -> (Vec<u64>, HashMap<u64, usize>) {
    let mut out = Vec::new();
    fn rec(n: usize, k: usize, start: usize, mask: u64, out: &mut Vec<u64>) {
        if k == 0 {
            out.push(mask);
            return;
        }
        for i in start..=n - k {
            rec(n, k - 1, i + 1, mask | (1u64 << i), out);
        }
    }
    for k in 0..=d {
        rec(n, k, 0, 0, &mut out);
    }
    let index = out.iter().enumerate().map(|(i, &m)| (m, i)).collect();
    (out, index)
}

fn xor_rows(a: &[usize], b: &[usize]) -> Vec<usize> {
    let (mut i, mut j) = (0, 0);
    let mut out = Vec::new();
    while i < a.len() || j < b.len() {
        match (a.get(i), b.get(j)) {
            (Some(&x), Some(&y)) if x > y => {
                out.push(x);
                i += 1;
            }
            (Some(&x), Some(&y)) if y > x => {
                out.push(y);
                j += 1;
            }
            (Some(_), Some(_)) => {
                i += 1;
                j += 1;
            }
            (Some(&x), None) => {
                out.push(x);
                i += 1;
            }
            (None, Some(&y)) => {
                out.push(y);
                j += 1;
            }
            _ => break,
        }
    }
    out
}

fn build_v2(r: usize) -> (usize, Vec<Vec<u64>>) {
    let shifts = if r == 4 { vec![0, 1, 2, 3] } else { vec![0, 1, 2, r - 1] };
    let mut left = vec![Vec::new(); r];
    let mut right = vec![Vec::new(); r];
    let mut edge = 0;
    for u in 0..r {
        for &shift in &shifts {
            let v = (u + shift) % r;
            left[u].push(edge);
            right[v].push(edge);
            edge += 1;
        }
    }

    let mut rows = Vec::new();
    for (vertex, edges) in left.iter().enumerate() {
        let (a, b, c, d) = (
            1u64 << edges[0],
            1u64 << edges[1],
            1u64 << edges[2],
            1u64 << edges[3],
        );
        let w = 1u64 << (4 * r + 2 * vertex);
        let u = 1u64 << (4 * r + 2 * vertex + 1);
        // Normal weight-{1,4} row: e2 = 0, no constant mask.
        rows.push(vec![a | b, a | c, a | d, b | c, b | d, c | d]);
        rows.push(vec![0, a, b, c, d, w | u]);
        rows.push(vec![w, a | b]);
        rows.push(vec![w, a | w]);
        rows.push(vec![w, b | w]);
        rows.push(vec![u, c | d]);
        rows.push(vec![u, c | u]);
        rows.push(vec![u, d | u]);
    }
    for (vertex, edges) in right.iter().enumerate() {
        let (a, b, c, d) = (
            1u64 << edges[0],
            1u64 << edges[1],
            1u64 << edges[2],
            1u64 << edges[3],
        );
        if vertex < 2 {
            // Exceptional weight-two vertex: constant + e2 = 0.
            rows.push(vec![a, b, c, d]);
            rows.push(vec![0, a | b, a | c, a | d, b | c, b | d, c | d]);
        } else {
            let w = 1u64 << (4 * r + 2 * (r + vertex));
            let u = 1u64 << (4 * r + 2 * (r + vertex) + 1);
            rows.push(vec![a | b, a | c, a | d, b | c, b | d, c | d]);
            rows.push(vec![0, a, b, c, d, w | u]);
            rows.push(vec![w, a | b]);
            rows.push(vec![w, a | w]);
            rows.push(vec![w, b | w]);
            rows.push(vec![u, c | d]);
            rows.push(vec![u, c | u]);
            rows.push(vec![u, d | u]);
        }
    }
    (8 * r, rows)
}

fn generated_rows(n: usize, polys: &[Vec<u64>], d: usize) -> Vec<Vec<usize>> {
    let (monomials, index) = mons(n, d);
    let mut generated = Vec::new();
    for poly in polys {
        let poly_degree = poly.iter().map(|m| m.count_ones() as usize).max().unwrap_or(0);
        if poly_degree > d {
            continue;
        }
        for &shift in &monomials {
            if shift.count_ones() as usize + poly_degree > d {
                break;
            }
            let mut cols = poly
                .iter()
                .map(|&term| index[&(shift | term)])
                .collect::<Vec<_>>();
            cols.sort_unstable_by(|a, b| b.cmp(a));
            let mut row = Vec::new();
            let mut i = 0;
            while i < cols.len() {
                let mut j = i + 1;
                while j < cols.len() && cols[j] == cols[i] {
                    j += 1;
                }
                if (j - i) % 2 == 1 {
                    row.push(cols[i]);
                }
                i = j;
            }
            generated.push(row);
        }
    }
    generated
}

#[derive(Debug)]
struct Audit {
    generated_rows: usize,
    pivots: usize,
    incremental_constant_rows: usize,
    final_constant_pivot: bool,
    target_reduces_to_zero: bool,
}

fn audit(rows: &[Vec<usize>], columns: usize) -> Audit {
    // Process all rows without early return.  A constant row is retained at
    // pivot 0 so the final basis records the whole row-space membership fact.
    let mut basis: Vec<Option<Vec<usize>>> = vec![None; columns];
    let mut pivots = 0;
    let mut incremental_constant_rows = 0;
    for source in rows {
        let mut row = source.clone();
        loop {
            match row.first().copied() {
                None => break,
                Some(lead) => {
                    if let Some(old) = &basis[lead] {
                        row = xor_rows(&row, old);
                    } else {
                        if lead == 0 {
                            incremental_constant_rows += 1;
                        }
                        basis[lead] = Some(row);
                        pivots += 1;
                        break;
                    }
                }
            }
        }
    }

    let final_constant_pivot = basis[0].is_some();
    // Independently add the target e0 to a clone of the finished basis.  It is
    // dependent exactly when the finished row space contains e0.
    let mut target = vec![0usize];
    let mut target_reduces_to_zero = false;
    loop {
        match target.first().copied() {
            None => {
                target_reduces_to_zero = true;
                break;
            }
            Some(lead) => {
                if let Some(old) = &basis[lead] {
                    target = xor_rows(&target, old);
                } else {
                    break;
                }
            }
        }
    }
    Audit {
        generated_rows: rows.len(),
        pivots,
        incremental_constant_rows,
        final_constant_pivot,
        target_reduces_to_zero,
    }
}

fn main() {
    let (n, polys) = build_v2(4);
    let rows = generated_rows(n, &polys, 4);
    let audit = audit(&rows, mons(n, 4).0.len());
    println!(
        "r=4 vars={n} source_rows={} generated_rows={} pivots={} incremental_constant_rows={} final_constant_pivot={} target_e0_reduces_to_zero={}",
        polys.len(),
        audit.generated_rows,
        audit.pivots,
        audit.incremental_constant_rows,
        audit.final_constant_pivot,
        audit.target_reduces_to_zero,
    );
    assert_eq!(audit.incremental_constant_rows > 0, audit.final_constant_pivot);
    assert_eq!(audit.final_constant_pivot, audit.target_reduces_to_zero);
    assert_eq!(audit.final_constant_pivot, false);
}
