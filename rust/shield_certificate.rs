// Signed GPT Astra · 2026-11-25T05:40:47Z
// Exact finite checks of the lifted width-three formulas. Phase coordinates are in 1/32 units.
use std::collections::BTreeSet;

#[derive(Clone, Copy)]
struct Clause {
    vars: [usize; 3],
    signs: [i128; 3],
}

fn lift(r: usize) -> (usize, Vec<Clause>) {
    let width = 3 * (r + 1);
    let mut clauses = Vec::with_capacity(width * width);
    for block in 0..width {
        for row in 0..width {
            let mut signs = [-1; 3];
            if row >= 3 {
                signs[row % 3] = 1;
            }
            clauses.push(Clause {
                vars: [3 * block, 3 * ((block + row) % width) + 1, 3 * block + 2],
                signs,
            });
        }
    }
    (3 * width, clauses)
}

// At a fixed phase and coordinate each clause contribution is linear in its own memory.
// Choosing the lower endpoint for positive terms and upper endpoint for negative terms is exact.
fn force_min(clauses: &[Clause], phase: &[i128], max_memory: i128) -> Vec<i128> {
    let mut force = vec![0; phase.len()];
    for clause in clauses {
        for i in 0..3 {
            let j = (i + 1) % 3;
            let k = (i + 2) % 3;
            let term = clause.signs[i]
                * (32 - clause.signs[j] * phase[clause.vars[j]])
                * (32 - clause.signs[k] * phase[clause.vars[k]]);
            force[clause.vars[i]] += term * if term < 0 { max_memory } else { 1 };
        }
    }
    force
}

fn main() {
    let (variables, clauses) = lift(16);
    let mut seen = BTreeSet::new();
    for clause in &clauses {
        let mut triple = clause.vars;
        triple.sort_unstable();
        assert!(triple[0] < triple[1] && triple[1] < triple[2]);
        assert!(seen.insert(triple));
        assert!(clause.signs.contains(&-1)); // The all-false assignment is a model.
    }
    let top = vec![32; variables];
    // r=16 and A=2 yield the exact componentwise worst-memory margin (16-3*2)/2 = 5.
    assert!(force_min(&clauses, &top, 2).iter().all(|&g| g == 5 * 8 * 32 * 32));
    let mut checked = 0;
    for mask in 0..8 {
        let phase: Vec<i128> = (0..variables).map(|i| 31 + ((mask >> (i % 3)) & 1)).collect();
        for (i, g) in force_min(&clauses, &phase, 1).into_iter().enumerate() {
            assert!(g >= (32 - phase[i]) * 8 * 32 * 16); // h=1/16 clamps to +1.
            checked += 1;
        }
    }
    println!("{variables} variables, {} different unordered triples, {checked} exact first-step coordinate checks; worst-memory corner margin = 5", seen.len());
}
