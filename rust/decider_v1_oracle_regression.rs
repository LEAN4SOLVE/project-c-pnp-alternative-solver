//! deg4_five_phase_decider.rs
//! Project C — 5-Phase Modular Solver (`DECIDER_V1`) for Proper Linear DEG4 NAE-3SAT
//! Zero external crates. Compiles on Rust 1.85+ / 1.96+:
//!   rustc -O deg4_five_phase_decider.rs -o deg4_five_phase_decider.exe

use std::collections::{HashMap, HashSet};
use std::time::Instant;

#[derive(Clone, Debug)]
pub struct NAEInstance {
    pub n_vars: usize,
    pub clauses: Vec<[usize; 3]>,
}

impl NAEInstance {
    pub fn verify_solution(&self, assign: &[bool]) -> bool {
        if assign.len() < self.n_vars {
            return false;
        }
        for &[a, b, c] in &self.clauses {
            if assign[a] == assign[b] && assign[b] == assign[c] {
                return false;
            }
        }
        true
    }
}

/// PHASE 1: Iterated Peeling (`§P190`):
/// Repeatedly removes clauses containing a degree-1 (private) variable.
/// Records peeled `(clause, private_var)` pairs on a stack so any solution on the
/// peeling core lifts back to a full solution in O(N + M) time!
pub fn phase1_peel(inst: &NAEInstance) -> (Vec<[usize; 3]>, Vec<([usize; 3], usize)>) {
    let mut active = vec![true; inst.clauses.len()];
    let mut deg = vec![0usize; inst.n_vars];
    let mut occ: Vec<Vec<usize>> = vec![Vec::new(); inst.n_vars];

    for (ci, &[a, b, c]) in inst.clauses.iter().enumerate() {
        for v in [a, b, c] {
            deg[v] += 1;
            occ[v].push(ci);
        }
    }

    let mut queue: Vec<usize> = (0..inst.n_vars).filter(|&v| deg[v] == 1).collect();
    let mut peeled_stack = Vec::new();

    while let Some(v) = queue.pop() {
        if deg[v] != 1 {
            continue;
        }
        if let Some(&ci) = occ[v].iter().find(|&&c| active[c]) {
            active[ci] = false;
            let cl = inst.clauses[ci];
            peeled_stack.push((cl, v));
            for u in cl {
                deg[u] = deg[u].saturating_sub(1);
                if deg[u] == 1 {
                    queue.push(u);
                }
            }
        }
    }

    let core_clauses: Vec<[usize; 3]> = inst
        .clauses
        .iter()
        .enumerate()
        .filter(|&(ci, _)| active[ci])
        .map(|(_, &cl)| cl)
        .collect();
    (core_clauses, peeled_stack)
}

/// PHASE 2: Maximum Clause-to-Variable Matching + Tarjan SCC Strong-Block Analysis (`Codex R63`):
/// Computes a maximum matching of clauses to incident variables, builds the directed
/// dependency graph `pivot(c) -> other_two(c)`, and returns `(matched_count, unmatched_q, sccs)`.
pub fn phase2_strong_blocks(
    n_vars: usize,
    clauses: &[[usize; 3]],
) -> (usize, usize, Vec<Vec<usize>>) {
    let m = clauses.len();
    let mut var_match: Vec<Option<usize>> = vec![None; n_vars];
    let mut clause_match: Vec<Option<usize>> = vec![None; m];

    fn dfs_match(
        ci: usize,
        clauses: &[[usize; 3]],
        visited_var: &mut [bool],
        var_match: &mut [Option<usize>],
        clause_match: &mut [Option<usize>],
    ) -> bool {
        for &v in &clauses[ci] {
            if visited_var[v] {
                continue;
            }
            visited_var[v] = true;
            if match var_match[v] {
                None => true,
                Some(prev_c) => dfs_match(prev_c, clauses, visited_var, var_match, clause_match),
            } {
                var_match[v] = Some(ci);
                clause_match[ci] = Some(v);
                return true;
            }
        }
        false
    }

    let mut matched = 0usize;
    for ci in 0..m {
        let mut vis = vec![false; n_vars];
        if dfs_match(ci, clauses, &mut vis, &mut var_match, &mut clause_match) {
            matched += 1;
        }
    }

    // Build directed representative graph on matched variables:
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n_vars];
    for ci in 0..m {
        if let Some(piv) = clause_match[ci] {
            for &u in &clauses[ci] {
                if u != piv {
                    adj[piv].push(u);
                }
            }
        }
    }

    // Tarjan's O(N + M) Strongly Connected Components:
    let mut index = 0usize;
    let mut indices: Vec<Option<usize>> = vec![None; n_vars];
    let mut lowlink = vec![0usize; n_vars];
    let mut on_stack = vec![false; n_vars];
    let mut stack = Vec::new();
    let mut sccs = Vec::new();

    fn strongconnect(
        v: usize,
        adj: &[Vec<usize>],
        index: &mut usize,
        indices: &mut [Option<usize>],
        lowlink: &mut [usize],
        on_stack: &mut [bool],
        stack: &mut Vec<usize>,
        sccs: &mut Vec<Vec<usize>>,
    ) {
        indices[v] = Some(*index);
        lowlink[v] = *index;
        *index += 1;
        stack.push(v);
        on_stack[v] = true;

        for &w in &adj[v] {
            if indices[w].is_none() {
                strongconnect(w, adj, index, indices, lowlink, on_stack, stack, sccs);
                lowlink[v] = lowlink[v].min(lowlink[w]);
            } else if on_stack[w] {
                lowlink[v] = lowlink[v].min(indices[w].unwrap());
            }
        }

        if lowlink[v] == indices[v].unwrap() {
            let mut comp = Vec::new();
            while let Some(w) = stack.pop() {
                on_stack[w] = false;
                comp.push(w);
                if w == v {
                    break;
                }
            }
            if comp.len() > 1 {
                sccs.push(comp);
            }
        }
    }

    for v in 0..n_vars {
        if indices[v].is_none() && !adj[v].is_empty() {
            strongconnect(
                v,
                &adj,
                &mut index,
                &mut indices,
                &mut lowlink,
                &mut on_stack,
                &mut stack,
                &mut sccs,
            );
        }
    }

    (matched, m.saturating_sub(matched), sccs)
}

/// PHASE 4A: Exact GF(3) Pair-Agreement Gaussian Elimination (`Codex R41 §1`):
/// Every unsigned NAE clause `(a, b, c)` enforces `e_{ab} + e_{bc} + e_{ac} = 1 (mod 3)`.
/// Returns `true` if a `0 = 1 (mod 3)` UNSAT contradiction is certified in polynomial time!
pub fn phase4_gf3_pair_refutes(clauses: &[[usize; 3]]) -> bool {
    let mut pair_id: HashMap<(usize, usize), usize> = HashMap::new();
    let mut get_pair = |u: usize, v: usize| -> usize {
        let key = if u < v { (u, v) } else { (v, u) };
        let next = pair_id.len();
        *pair_id.entry(key).or_insert(next)
    };

    let mut raw_rows: Vec<[usize; 3]> = Vec::with_capacity(clauses.len());
    for &[a, b, c] in clauses {
        raw_rows.push([get_pair(a, b), get_pair(b, c), get_pair(a, c)]);
    }
    let num_cols = pair_id.len();
    let mut mat: Vec<Vec<u8>> = Vec::with_capacity(clauses.len());
    for [p0, p1, p2] in raw_rows {
        let mut row = vec![0u8; num_cols + 1];
        row[p0] = (row[p0] + 1) % 3;
        row[p1] = (row[p1] + 1) % 3;
        row[p2] = (row[p2] + 1) % 3;
        row[num_cols] = 1; // RHS = 1 (mod 3)
        mat.push(row);
    }

    let num_rows = mat.len();
    let mut pivot_row = 0usize;
    for col in 0..num_cols {
        if pivot_row >= num_rows {
            break;
        }
        if let Some(r_piv) = (pivot_row..num_rows).find(|&r| mat[r][col] != 0) {
            mat.swap(pivot_row, r_piv);
            let inv = mat[pivot_row][col]; // In GF(3), 1^-1 = 1 and 2^-1 = 2!
            if inv == 2 {
                for c in col..=num_cols {
                    mat[pivot_row][c] = (mat[pivot_row][c] * 2) % 3;
                }
            }
            let p_row = mat[pivot_row].clone();
            for r in 0..num_rows {
                if r != pivot_row && mat[r][col] != 0 {
                    let factor = mat[r][col];
                    for c in col..=num_cols {
                        mat[r][c] = (mat[r][c] + 3 - (factor * p_row[c]) % 3) % 3;
                    }
                }
            }
            pivot_row += 1;
        }
    }

    // Check for `[0, ..., 0 | 1 or 2]` contradiction mod 3:
    for r in pivot_row..num_rows {
        if mat[r][num_cols] != 0 && mat[r][..num_cols].iter().all(|&x| x == 0) {
            return true;
        }
    }
    false
}

/// PHASE 5: Exact Propagation-Guided Residual Solver with Witness Reconstruction:
pub fn phase5_solve_residual(
    n_vars: usize,
    clauses: &[[usize; 3]],
) -> (Option<Vec<bool>>, usize) {
    let mut assign: Vec<Option<bool>> = vec![None; n_vars];
    let mut nodes = 0usize;

    fn propagate(
        clauses: &[[usize; 3]],
        assign: &mut [Option<bool>],
        trail: &mut Vec<usize>,
    ) -> bool {
        let mut changed = true;
        while changed {
            changed = false;
            for &[a, b, c] in clauses {
                match (assign[a], assign[b], assign[c]) {
                    (Some(x), Some(y), Some(z)) => {
                        if x == y && y == z {
                            return false;
                        }
                    }
                    (Some(x), Some(y), None) if x == y => {
                        assign[c] = Some(!x);
                        trail.push(c);
                        changed = true;
                    }
                    (Some(x), None, Some(z)) if x == z => {
                        assign[b] = Some(!x);
                        trail.push(b);
                        changed = true;
                    }
                    (None, Some(y), Some(z)) if y == z => {
                        assign[a] = Some(!y);
                        trail.push(a);
                        changed = true;
                    }
                    _ => {}
                }
            }
        }
        true
    }

    fn search(
        clauses: &[[usize; 3]],
        assign: &mut [Option<bool>],
        nodes: &mut usize,
    ) -> bool {
        *nodes += 1;
        let mut trail = Vec::new();
        if !propagate(clauses, assign, &mut trail) {
            for v in trail {
                assign[v] = None;
            }
            return false;
        }

        // Pick an unassigned variable in an active clause:
        let mut pick = None;
        for &[a, b, c] in clauses {
            for v in [a, b, c] {
                if assign[v].is_none() {
                    pick = Some(v);
                    break;
                }
            }
            if pick.is_some() {
                break;
            }
        }

        let v = match pick {
            None => return true,
            Some(v) => v,
        };

        for val in [false, true] {
            assign[v] = Some(val);
            if search(clauses, assign, nodes) {
                return true;
            }
            assign[v] = None;
        }

        for u in trail {
            assign[u] = None;
        }
        false
    }

    if search(clauses, &mut assign, &mut nodes) {
        let full: Vec<bool> = assign.into_iter().map(|o| o.unwrap_or(false)).collect();
        (Some(full), nodes)
    } else {
        (None, nodes)
    }
}

/// Complete 5-Phase `DECIDER_V1` Driver:
pub fn run_decider_v1(name: &str, inst: &NAEInstance) {
    let t0 = Instant::now();
    let (core_clauses, peeled_stack) = phase1_peel(inst);
    let (matched, unmatched_q, sccs) = phase2_strong_blocks(inst.n_vars, &core_clauses);
    let max_scc = sccs.iter().map(|c| c.len()).max().unwrap_or(0);

    if core_clauses.is_empty() {
        let mut sol = vec![false; inst.n_vars];
        for &(cl, piv) in peeled_stack.iter().rev() {
            let others: Vec<usize> = cl.iter().copied().filter(|&u| u != piv).collect();
            sol[piv] = !sol[others[0]];
        }
        assert!(inst.verify_solution(&sol));
        println!(
            "{:<22} | n={:<3} k={:<3} | Peel->0 | Phase 1 SAT ({} us)",
            name,
            inst.n_vars,
            inst.clauses.len(),
            t0.elapsed().as_micros()
        );
        return;
    }

    if phase4_gf3_pair_refutes(&core_clauses) {
        println!(
            "{:<22} | n={:<3} k={:<3} | m={:<2} q={:<2} maxSCC={:<2} | Phase 4 GF(3) UNSAT ({} us)",
            name,
            inst.n_vars,
            inst.clauses.len(),
            matched,
            unmatched_q,
            max_scc,
            t0.elapsed().as_micros()
        );
        return;
    }

    let (res, nodes) = phase5_solve_residual(inst.n_vars, &core_clauses);
    match res {
        Some(mut sol) => {
            for &(cl, piv) in peeled_stack.iter().rev() {
                let others: Vec<usize> = cl.iter().copied().filter(|&u| u != piv).collect();
                sol[piv] = !sol[others[0]];
            }
            assert!(inst.verify_solution(&sol));
            println!(
                "{:<22} | n={:<3} k={:<3} | m={:<2} q={:<2} maxSCC={:<2} | Phase 5 SAT ({} nodes, {} us)",
                name,
                inst.n_vars,
                inst.clauses.len(),
                matched,
                unmatched_q,
                max_scc,
                nodes,
                t0.elapsed().as_micros()
            );
        }
        None => {
            println!(
                "{:<22} | n={:<3} k={:<3} | m={:<2} q={:<2} maxSCC={:<2} | Phase 5 UNSAT ({} nodes, {} us)",
                name,
                inst.n_vars,
                inst.clauses.len(),
                matched,
                unmatched_q,
                max_scc,
                nodes,
                t0.elapsed().as_micros()
            );
        }
    }
}

fn original_main() {
    println!("=== PROJECT C: 5-PHASE DECIDER_V1 BENCHMARK HARNESS ===");
    let fano = NAEInstance {
        n_vars: 7,
        clauses: vec![
            [0, 1, 2], [0, 3, 4], [0, 5, 6], [1, 3, 5], [1, 4, 6], [2, 3, 6], [2, 4, 5],
        ],
    };
    run_decider_v1("Fano (n=7, k=7)", &fano);

    let sts9 = NAEInstance {
        n_vars: 9,
        clauses: vec![
            [0, 1, 2], [3, 4, 5], [6, 7, 8], [0, 3, 6], [1, 4, 7], [2, 5, 8],
            [0, 4, 8], [1, 5, 6], [2, 3, 7], [0, 5, 7], [1, 3, 8], [2, 4, 6],
        ],
    };
    run_decider_v1("STS(9) (n=9, k=12)", &sts9);

    let fano_minus_1 = NAEInstance {
        n_vars: 7,
        clauses: fano.clauses[..6].to_vec(),
    };
    run_decider_v1("Fano-minus-1 (SAT)", &fano_minus_1);

    // Codex R42 26-variable, 35-clause counterexample (re-indexed 0..27):
    let codex_r42 = NAEInstance {
        n_vars: 27,
        clauses: vec![
            [0, 13, 24], [10, 16, 24], [7, 20, 24], [6, 10, 18], [0, 14, 25],
            [8, 14, 26], [10, 13, 23], [1, 10, 20], [3, 15, 21], [5, 17, 18],
            [2, 7, 22], [0, 20, 26], [11, 15, 18], [6, 19, 23], [8, 17, 25],
            [9, 15, 20], [3, 13, 25], [5, 7, 26], [6, 8, 15], [1, 9, 26],
            [1, 12, 19], [1, 11, 21], [17, 20, 22], [12, 18, 25], [5, 8, 24],
            [6, 14, 20], [2, 9, 25], [2, 15, 24], [3, 10, 17], [3, 11, 26],
            [5, 12, 13], [3, 8, 16], [1, 24, 25], [0, 17, 23], [2, 16, 26],
        ],
    };
    run_decider_v1("Codex R42 (26v/35c)", &codex_r42);
}


fn brute_sat(inst: &NAEInstance) -> bool {
    for mask in 0u64..(1u64 << inst.n_vars) {
        let a: Vec<bool> = (0..inst.n_vars).map(|i| ((mask >> i) & 1) != 0).collect();
        if inst.verify_solution(&a) { return true; }
    }
    false
}

fn main() {
    println!("=== DECIDER_V1 EXHAUSTIVE ORACLE REGRESSION ===");
    let clauses = vec![
        [0usize,1,2], [0,1,3], [0,2,3], [1,2,3],
    ];
    let mut checked = 0usize;
    let mut mismatches = 0usize;
    for mask in 0u64..(1u64 << clauses.len()) {
        let cs: Vec<[usize;3]> = clauses.iter().enumerate()
            .filter(|(i,_)| ((mask >> i) & 1) != 0)
            .map(|(_,c)| *c).collect();
        let inst = NAEInstance { n_vars: 4, clauses: cs.clone() };
        let truth = brute_sat(&inst);
        let (res, nodes) = phase5_solve_residual(inst.n_vars, &inst.clauses);
        let solver = res.is_some();
        checked += 1;
        if solver != truth { mismatches += 1; println!("MISMATCH mask={} truth={} solver={} nodes={} clauses={:?}", mask, truth, solver, nodes, cs); }
        if let Some(w) = res { assert!(inst.verify_solution(&w)); }
    }
    println!("checked={} mismatches={}", checked, mismatches);
    assert_eq!(mismatches, 0);
}

