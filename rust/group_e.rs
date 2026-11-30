//! Group E experiments using the repository's rs167 two-phase simplex.
#[allow(dead_code, unused_variables)]
mod previous {
    include!("rs167/main.rs");

    pub fn minimum(mut rows: Vec<Vec<f64>>, mut rhs: Vec<f64>, costs: &[f64]) -> f64 {
        simplex(&mut rows, &mut rhs, costs, costs.len()).expect("feasible bounded atom LP")
    }

    pub fn graphs() -> Vec<(&'static str, Vec<[usize; 3]>, usize)> {
        let (tetrahedron, six) = k4();
        let (triangular_prism, nine) = prism();
        vec![("K4", tetrahedron, six), ("prism", triangular_prism, nine)]
    }
}

use std::collections::BTreeMap;

struct Table {
    vars: [usize; 3],
    cost: [u8; 8],
}

fn moment_sign(atom: usize, mask: usize) -> i32 {
    if (atom & mask).count_ones() % 2 == 0 { 1 } else { -1 }
}

// One variable per local atom. A shared monomial gets the same expectation
// on all its supports. The last one or two columns are nonnegative LP slacks.
fn atom_lp(tables: &[Table], gates: &[usize], cycle: &[(usize, i32)], triangle: bool) -> f64 {
    let atoms = 8 * tables.len();
    let columns = atoms + usize::from(!cycle.is_empty()) + usize::from(triangle);
    let mut rows = Vec::new();
    let mut rhs = Vec::new();
    let mut shared = BTreeMap::new();
    let mut objective = vec![0.; columns];
    let mut add = |row, target| {
        rows.push(row);
        rhs.push(target);
    };

    for (i, table) in tables.iter().enumerate() {
        let mut norm = vec![0.; columns];
        for atom in 0..8 {
            norm[8 * i + atom] = 1.;
            objective[8 * i + atom] = f64::from(table.cost[atom]);
        }
        add(norm, 1.);
        for mask in 1..8 {
            let mut variables: Vec<_> = (0..3)
                .filter(|j| mask & (1 << j) != 0)
                .map(|j| table.vars[j])
                .collect();
            variables.sort_unstable();
            if let Some(&(first, old_mask)) = shared.get(&variables) {
                let mut row = vec![0.; columns];
                for atom in 0..8 {
                    row[8 * i + atom] = f64::from(moment_sign(atom, mask));
                    row[8 * first + atom] -= f64::from(moment_sign(atom, old_mask));
                }
                add(row, 0.);
            } else {
                shared.insert(variables, (i, mask));
            }
        }
    }
    for &i in gates {
        let mut row = vec![0.; columns];
        for atom in 0..8 {
            let sign = |mask| moment_sign(atom, mask);
            row[8 * i + atom] = f64::from(2 * sign(1) + 1 - sign(2) - sign(4) - sign(6));
        }
        add(row, 0.);
    }
    if !cycle.is_empty() {
        let mut row = vec![0.; columns];
        for &(i, target) in cycle {
            for atom in 0..8 {
                row[8 * i + atom] += f64::from(target * moment_sign(atom, 7));
            }
        }
        row[atoms] = 1.;
        add(row, cycle.len() as f64 - 2.);
    }
    if triangle {
        let mut row = vec![0.; columns];
        for (atom, coefficient) in row[..8].iter_mut().enumerate() {
            let sign = |mask| moment_sign(atom, mask);
            *coefficient = f64::from(sign(3) + sign(5) - sign(6));
        }
        row[columns - 1] = 1.;
        add(row, 1.);
    }
    previous::minimum(rows, rhs, &objective)
}

fn check(actual: f64, expected: f64) {
    assert!((actual - expected).abs() < 1.0e-6, "observed {actual}, expected {expected}");
}

fn fq6() {
    let supports = [[0,1,2], [0,1,3], [0,2,3], [1,2,3]];
    let tables: Vec<_> = supports.iter().enumerate().map(|(i, &vars)| Table {
        vars,
        cost: std::array::from_fn(|atom| match i {
            0 => u8::from(atom & 1 != 0),
            1 | 2 => u8::from(atom & 3 == 2),
            _ => u8::from(atom & 3 == 0),
        }),
    }).collect();
    for triangle in [false, true] {
        let minimum = atom_lp(&tables, &[], &[], triangle);
        check(minimum, 1.);
        println!("FQ6 triangle={triangle} minimum={minimum:.6}");
    }
}

fn tf2(name: &str, graph: &[[usize; 3]], edges: usize, odd: bool) {
    let mut tables = Vec::new();
    let mut cycle = Vec::new();
    for (i, &vars) in graph.iter().enumerate() {
        let target = if odd && i == 0 { -1 } else { 1 };
        tables.push(Table {
            vars,
            cost: std::array::from_fn(|atom| u8::from(moment_sign(atom, 7) != target)),
        });
        cycle.push((i, target));
    }
    let gates: Vec<_> = (graph.len()..graph.len() + edges).collect();
    for edge in 0..edges {
        tables.push(Table {
            vars: [edge, edges + 2 * edge, edges + 2 * edge + 1],
            cost: std::array::from_fn(|atom| {
                let e = moment_sign(atom, 1) > 0;
                let u = moment_sign(atom, 2) > 0;
                let v = moment_sign(atom, 4) > 0;
                u8::from(e && !u) + u8::from(e && !v) + u8::from(!e && u && v)
            }),
        });
    }

    let local = atom_lp(&tables, &[], &[], false);
    let gate = atom_lp(&tables, &gates, &[], false);
    let both = atom_lp(&tables, &gates, &[], true);
    let applicable: &[(usize, i32)] = if odd { &cycle } else { &[] };
    let parity = atom_lp(&tables, &gates, applicable, true);
    check(local, 0.);
    check(gate, 0.);
    check(both, 0.);
    check(parity, if odd { 1. } else { 0. });
    println!("TF2 {name} odd={odd} local={local:.6} AND={gate:.6} AND+triangle={both:.6} AND+triangle+applicable-parity={parity:.6}");
}

fn main() {
    fq6();
    for (name, graph, edges) in previous::graphs() {
        for odd in [false, true] {
            tf2(name, &graph, edges, odd);
        }
    }
}
