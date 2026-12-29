// Exact local edge-connectivity audit for the Fano and n=9 witness.
// Yue, arXiv:2611.07856, classifies 3-critical hypergraphs with lambda <= 2;
// this executable checks whether the two concrete obstructions are in that
// range before importing the theorem as a route for this project.
#![allow(clippy::type_complexity)]

type Tri = [usize; 3];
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

fn crossing(es: &[Tri], mask: usize) -> usize {
    es.iter()
        .filter(|e| {
            let a = (mask >> e[0]) & 1;
            let b = (mask >> e[1]) & 1;
            let c = (mask >> e[2]) & 1;
            !(a == b && b == c)
        })
        .count()
}

fn lambda(es: &[Tri], n: usize) -> (usize, (usize, usize)) {
    let mut global = 0;
    let mut witness = (0, 1);
    for x in 0..n {
        for y in (x + 1)..n {
            let mut local = usize::MAX;
            for mask in 0..(1usize << n) {
                if ((mask >> x) & 1) == 0 || ((mask >> y) & 1) != 0 {
                    continue;
                }
                local = local.min(crossing(es, mask));
            }
            if local > global {
                global = local;
                witness = (x, y);
            }
        }
    }
    (global, witness)
}

fn main() {
    let (lf, pf) = lambda(&FANO, 7);
    let (lw, pw) = lambda(&W, 9);
    println!("Fano lambda={lf} witness_pair={pf:?}");
    println!("witness lambda={lw} witness_pair={pw:?}");
    assert_eq!(lf, 3);
    assert_eq!(lw, 4);
}
