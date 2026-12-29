// Exact boundary-relation audit for the Hajós-type merge.
//
// For a critical 3-uniform hypergraph H and a deleted edge e=(u,a,b),
// Ext(H,e) is the set of profiles (u,a,b) induced by proper colourings of
// H-e.  For a merge, the actual criticality test is a finite relational join:
// for every output edge deletion on the X side, join Ext(X-f,eX) with
// Ext(Y,eY) at the identified coordinate and require the chosen new edge to
// be non-monochromatic; and symmetrically on Y.  This executable checks that
// criterion against exhaustive colouring of every candidate generated from
// Fano and the n=9 design-free critical witness.
#![allow(clippy::type_complexity)]

use std::collections::HashSet;

type Tri = [usize; 3];
type Profile = [bool; 3];

const FANO: [Tri; 7] = [
    [0, 1, 2],
    [0, 3, 4],
    [0, 5, 6],
    [1, 3, 5],
    [1, 4, 6],
    [2, 3, 6],
    [2, 4, 5],
];
const W: [Tri; 10] = [
    [3, 4, 7],
    [1, 2, 7],
    [0, 2, 6],
    [0, 1, 3],
    [1, 4, 6],
    [2, 4, 5],
    [2, 3, 8],
    [6, 7, 8],
    [0, 5, 8],
    [3, 5, 6],
];

fn mono3(t: [bool; 3]) -> bool {
    t[0] == t[1] && t[1] == t[2]
}
fn proper(es: &[Tri], mask: u64) -> bool {
    let bit = |v: usize| ((mask >> v) & 1) != 0;
    es.iter().all(|e| !mono3([bit(e[0]), bit(e[1]), bit(e[2])]))
}
fn nae(es: &[Tri], n: usize) -> bool {
    (0..(1u64 << n)).any(|m| proper(es, m))
}
fn critical(es: &[Tri], n: usize) -> bool {
    !nae(es, n)
        && (0..es.len()).all(|i| {
            let r: Vec<_> = es
                .iter()
                .enumerate()
                .filter(|(j, _)| *j != i)
                .map(|(_, e)| *e)
                .collect();
            nae(&r, n)
        })
}
fn linear(es: &[Tri]) -> bool {
    (0..es.len())
        .all(|i| (i + 1..es.len()).all(|j| es[i].iter().filter(|v| es[j].contains(v)).count() <= 1))
}
fn degrees(es: &[Tri], n: usize) -> Vec<usize> {
    let mut d = vec![0; n];
    for e in es {
        for &v in e {
            d[v] += 1;
        }
    }
    d
}

fn profiles(es: &[Tri], n: usize, deleted: usize, boundary: [usize; 3]) -> HashSet<Profile> {
    let rest: Vec<_> = es
        .iter()
        .enumerate()
        .filter(|(i, _)| *i != deleted)
        .map(|(_, e)| *e)
        .collect();
    let mut out = HashSet::new();
    for m in 0..(1u64 << n) {
        if proper(&rest, m) {
            out.insert([
                ((m >> boundary[0]) & 1) != 0,
                ((m >> boundary[1]) & 1) != 0,
                ((m >> boundary[2]) & 1) != 0,
            ]);
        }
    }
    out
}

fn profiles_two(
    es: &[Tri],
    n: usize,
    d0: usize,
    d1: usize,
    boundary: [usize; 3],
) -> HashSet<Profile> {
    let rest: Vec<_> = es
        .iter()
        .enumerate()
        .filter(|(i, _)| *i != d0 && *i != d1)
        .map(|(_, e)| *e)
        .collect();
    let mut out = HashSet::new();
    for m in 0..(1u64 << n) {
        if proper(&rest, m) {
            out.insert([
                ((m >> boundary[0]) & 1) != 0,
                ((m >> boundary[1]) & 1) != 0,
                ((m >> boundary[2]) & 1) != 0,
            ]);
        }
    }
    out
}

fn selected_bits(px: Profile, py: Profile, skip: usize) -> [bool; 3] {
    // pool = [a,b,c,d] = px[1], px[2], py[1], py[2]
    let pool = [px[1], px[2], py[1], py[2]];
    let mut out = [false; 3];
    let mut k = 0;
    for i in 0..4 {
        if i != skip {
            out[k] = pool[i];
            k += 1;
        }
    }
    out
}

fn join_has_new_edge(rx: &HashSet<Profile>, ry: &HashSet<Profile>, skip: usize) -> bool {
    rx.iter().any(|px| {
        ry.iter()
            .any(|py| px[0] == py[0] && !mono3(selected_bits(*px, *py, skip)))
    })
}

fn exact_merge_criterion(
    a: &[Tri],
    b: &[Tri],
    na: usize,
    nb: usize,
    ia: usize,
    ib: usize,
    ua: usize,
    xb: usize,
    skip: usize,
) -> bool {
    let da = a[ia];
    let db = b[ib];
    let ra: Vec<usize> = da.iter().copied().filter(|&v| v != ua).collect();
    let rb: Vec<usize> = db.iter().copied().filter(|&v| v != xb).collect();
    // Put the identified vertex first.  The remaining two coordinates are the
    // same pool order used by `selected_bits`.
    let boundary_a = [ua, ra[0], ra[1]];
    let boundary_b = [xb, rb[0], rb[1]];
    for fa in 0..a.len() {
        if fa == ia {
            continue;
        }
        let rx = profiles_two(a, na, ia, fa, boundary_a);
        let ry = profiles(b, nb, ib, boundary_b);
        if !join_has_new_edge(&rx, &ry, skip) {
            return false;
        }
    }
    for fb in 0..b.len() {
        if fb == ib {
            continue;
        }
        let rx = profiles(a, na, ia, boundary_a);
        let ry = profiles_two(b, nb, ib, fb, boundary_b);
        // `profiles` is local to B; the identified coordinate is still py[0].
        if !join_has_new_edge(&rx, &ry, skip) {
            return false;
        }
    }
    true
}

fn build_merge(
    a: &[Tri],
    b0: &[Tri],
    na: usize,
    ia: usize,
    ib: usize,
    ua: usize,
    xb: usize,
    skip: usize,
) -> Vec<Tri> {
    let b: Vec<Tri> = b0
        .iter()
        .map(|e| [e[0] + na, e[1] + na, e[2] + na])
        .collect();
    let ra: Vec<usize> = a[ia].iter().copied().filter(|&v| v != ua).collect();
    let rb: Vec<usize> = b[ib].iter().copied().filter(|&v| v != xb).collect();
    let pool = [ra[0], ra[1], rb[0], rb[1]];
    let newv: Vec<usize> = (0..4).filter(|&k| k != skip).map(|k| pool[k]).collect();
    let map = |v: usize| if v == xb { ua } else { v };
    let mut out = Vec::new();
    for (i, e) in a.iter().enumerate() {
        if i != ia {
            out.push(*e);
        }
    }
    for (i, e) in b.iter().enumerate() {
        if i != ib {
            out.push([map(e[0]), map(e[1]), map(e[2])]);
        }
    }
    out.push([map(newv[0]), map(newv[1]), map(newv[2])]);
    out
}

fn run_pair(
    name_a: &str,
    a0: &[Tri],
    na: usize,
    name_b: &str,
    b0: &[Tri],
    nb: usize,
) -> (usize, usize) {
    let a = a0.to_vec();
    let b: Vec<Tri> = b0
        .iter()
        .map(|e| [e[0] + na, e[1] + na, e[2] + na])
        .collect();
    let da = degrees(&a, na);
    let db = degrees(&b, na + nb);
    let mut tested = 0;
    let mut mismatch = 0;
    for ia in 0..a.len() {
        for ib in 0..b.len() {
            for ua_pos in 0..3 {
                for xb_pos in 0..3 {
                    let ua = a[ia][ua_pos];
                    let xb = b[ib][xb_pos];
                    if da[ua] != 3 || db[xb] != 3 {
                        continue;
                    }
                    for skip in 0..4 {
                        let es = build_merge(&a, b0, na, ia, ib, ua, xb, skip);
                        if !linear(&es) {
                            continue;
                        }
                        if degrees(&es, na + nb).into_iter().max().unwrap_or(0) > 4 {
                            continue;
                        }
                        tested += 1;
                        let actual = critical(&es, na + nb);
                        let criterion =
                            exact_merge_criterion(a0, b0, na, nb, ia, ib, ua, xb - na, skip);
                        if actual != criterion {
                            mismatch += 1;
                            if mismatch <= 3 {
                                eprintln!("mismatch {name_a}+{name_b} ia={ia} ib={ib} ua={ua} xb={xb} skip={skip} actual={actual} criterion={criterion}");
                                let da = a[ia];
                                let db = b[ib];
                                let ra: Vec<usize> =
                                    da.iter().copied().filter(|&v| v != ua).collect();
                                let rb: Vec<usize> =
                                    db.iter().copied().filter(|&v| v != xb).collect();
                                let ba = [ua, ra[0], ra[1]];
                                let bb = [xb - na, rb[0] - na, rb[1] - na];
                                let rx = profiles_two(a0, na, ia, if ia == 0 { 1 } else { 0 }, ba);
                                let ry = profiles(b0, nb, ib, bb);
                                eprintln!("  rx={:?} ry={:?}", rx, ry);
                                for px in &rx {
                                    for py in &ry {
                                        if px[0] == py[0] {
                                            eprintln!(
                                                "  join {:?} {:?} -> {:?}",
                                                px,
                                                py,
                                                selected_bits(*px, *py, skip)
                                            );
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    println!("{name_a}+{name_b}: tested={tested} exact_criterion_mismatches={mismatch}");
    (tested, mismatch)
}

fn main() {
    let mut total = 0;
    let mut mismatches = 0;
    for (na, a, nb, b) in [
        (7, &FANO[..], 7, &FANO[..]),
        (7, &FANO[..], 9, &W[..]),
        (9, &W[..], 7, &FANO[..]),
        (9, &W[..], 9, &W[..]),
    ] {
        let (t, m) = run_pair(
            if na == 7 { "Fano" } else { "witness" },
            a,
            na,
            if nb == 7 { "Fano" } else { "witness" },
            b,
            nb,
        );
        total += t;
        mismatches += m;
    }
    println!(
        "total_tested={total} total_mismatches={mismatches} exact={}",
        mismatches == 0
    );
    if std::env::args().any(|arg| arg == "--negative-canary") {
        // Deliberately demand a false result.  The expected nonzero exit proves
        // that the harness can fail loudly instead of treating an absent
        // mismatch as a successful check.
        assert_eq!(mismatches, 1, "intentional negative canary");
    } else {
        assert_eq!(mismatches, 0);
    }
}
