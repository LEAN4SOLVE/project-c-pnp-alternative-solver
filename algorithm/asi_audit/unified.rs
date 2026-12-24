use std::time::Instant;

#[derive(Clone, Debug)]
pub struct SignedNAE { pub lits: Vec<(usize, bool)> }

impl SignedNAE {
    pub fn unsigned_triple(a: usize, b: usize, c: usize) -> Self {
        Self { lits: vec![(a, true), (b, true), (c, true)] }
    }
    pub fn eval_lit(assign: &[bool], lit: (usize, bool)) -> bool {
        if lit.1 { assign[lit.0] } else { !assign[lit.0] }
    }
    pub fn is_satisfied(&self, assign: &[bool]) -> bool {
        let mut has_t = false; let mut has_f = false;
        for &l in &self.lits {
            if Self::eval_lit(assign, l) { has_t = true; } else { has_f = true; }
            if has_t && has_f { return true; }
        }
        false
    }
}

#[derive(Clone, Debug)]
pub enum UndoStep {
    Peel { priv_var: usize, priv_pos: bool, other_lit: (usize, bool) },
    Deg2Elim { var_x: usize, p1: bool, a_lits: Vec<(usize, bool)>, p2: bool, b_lits: Vec<(usize, bool)> },
}

pub struct ParityUF { parent: Vec<usize>, parity: Vec<bool> }

impl ParityUF {
    pub fn new(n: usize) -> Self { Self { parent: (0..n).collect(), parity: vec![false; n] } }
    pub fn find(&mut self, v: usize) -> (usize, bool) {
        if self.parent[v] == v { return (v, false); }
        let (r, p) = self.find(self.parent[v]);
        self.parity[v] ^= p; self.parent[v] = r;
        (r, self.parity[v])
    }
    pub fn union(&mut self, u: usize, v: usize, req_xor: bool) -> bool {
        let (ru, pu) = self.find(u); let (rv, pv) = self.find(v);
        if ru == rv { return (pu ^ pv) == req_xor; }
        self.parent[ru] = rv; self.parity[ru] = pu ^ pv ^ req_xor;
        true
    }
}

pub fn simplify_phases_1_and_3(n_vars: usize, mut clauses: Vec<SignedNAE>)
    -> Result<(Vec<SignedNAE>, Vec<UndoStep>), ()> {
    let mut undo = Vec::new();
    loop {
        let mut cleaned = Vec::with_capacity(clauses.len());
        for cl in clauses {
            let mut seen: Vec<(usize, bool)> = Vec::new(); let mut taut = false;
            for (v, pos) in cl.lits {
                if let Some(&(_, prev_pos)) = seen.iter().find(|&&(u, _)| u == v) {
                    if prev_pos != pos { taut = true; break; }
                } else { seen.push((v, pos)); }
            }
            if taut { continue; }
            if seen.len() <= 1 { return Err(()); }
            cleaned.push(SignedNAE { lits: seen });
        }
        clauses = cleaned;
        let mut occ: Vec<Vec<usize>> = vec![Vec::new(); n_vars];
        for (ci, cl) in clauses.iter().enumerate() { for &(v, _) in &cl.lits { occ[v].push(ci); } }
        if let Some(v) = (0..n_vars).find(|&v| occ[v].len() == 1) {
            let ci = occ[v][0];
            let cl = clauses.swap_remove(ci);
            let priv_pos = cl.lits.iter().find(|&&(u, _)| u == v).unwrap().1;
            let other_lit = *cl.lits.iter().find(|&&(u, _)| u != v).unwrap();
            undo.push(UndoStep::Peel { priv_var: v, priv_pos, other_lit });
            continue;
        }
        let mut did_elim = false;
        for x in 0..n_vars {
            if occ[x].len() == 2 {
                let (c1_idx, c2_idx) = (occ[x][0], occ[x][1]);
                let w1 = clauses[c1_idx].lits.len(); let w2 = clauses[c2_idx].lits.len();
                if w1 + w2 - 2 <= 4 {
                    let (hi, lo) = if c1_idx > c2_idx { (c1_idx, c2_idx) } else { (c2_idx, c1_idx) };
                    let cl_hi = clauses.swap_remove(hi);
                    let cl_lo = clauses.swap_remove(lo);
                    let p1 = cl_lo.lits.iter().find(|&&(u, _)| u == x).unwrap().1;
                    let p2 = cl_hi.lits.iter().find(|&&(u, _)| u == x).unwrap().1;
                    let a_lits: Vec<(usize, bool)> = cl_lo.lits.into_iter().filter(|&(u, _)| u != x).collect();
                    let b_lits: Vec<(usize, bool)> = cl_hi.lits.into_iter().filter(|&(u, _)| u != x).collect();
                    let mut merged = a_lits.clone();
                    for &(u, pos) in &b_lits { merged.push((u, if p1 == p2 { !pos } else { pos })); }
                    clauses.push(SignedNAE { lits: merged });
                    undo.push(UndoStep::Deg2Elim { var_x: x, p1, a_lits, p2, b_lits });
                    did_elim = true; break;
                }
            }
        }
        if !did_elim { break; }
    }
    Ok((clauses, undo))
}

pub fn phase2_parity_uf_check(n_vars: usize, clauses: &[SignedNAE]) -> bool {
    let mut uf = ParityUF::new(n_vars);
    for cl in clauses {
        if cl.lits.len() == 2 {
            let (u, pu) = cl.lits[0]; let (v, pv) = cl.lits[1];
            if !uf.union(u, v, pu == pv) { return false; }
        }
    }
    true
}

pub fn phase5_solve_signed_nae(n_vars: usize, clauses: &[SignedNAE]) -> (Option<Vec<bool>>, usize) {
    let mut assign: Vec<Option<bool>> = vec![None; n_vars];
    let mut nodes = 0usize;
    fn propagate(clauses: &[SignedNAE], assign: &mut [Option<bool>], trail: &mut Vec<usize>) -> bool {
        let mut changed = true;
        while changed {
            changed = false;
            for cl in clauses {
                let mut seen_t = false; let mut seen_f = false;
                let mut unassigned: Option<(usize, bool)> = None; let mut unassigned_cnt = 0usize;
                for &(v, pos) in &cl.lits {
                    match assign[v] {
                        Some(b) => { let val = if pos { b } else { !b };
                            if val { seen_t = true; } else { seen_f = true; } }
                        None => { unassigned = Some((v, pos)); unassigned_cnt += 1; }
                    }
                }
                if seen_t && seen_f { continue; }
                if unassigned_cnt == 0 { return false; }
                if unassigned_cnt == 1 {
                    let (v, pos) = unassigned.unwrap();
                    let need_lit_val = !seen_t;
                    let var_val = if pos { need_lit_val } else { !need_lit_val };
                    assign[v] = Some(var_val); trail.push(v); changed = true;
                }
            }
        }
        true
    }
    fn search(clauses: &[SignedNAE], assign: &mut [Option<bool>], nodes: &mut usize) -> bool {
        *nodes += 1;
        let mut trail = Vec::new();
        if !propagate(clauses, assign, &mut trail) { for v in trail { assign[v] = None; } return false; }
        let mut best_var = None; let mut best_len = usize::MAX;
        for cl in clauses {
            let mut has_t = false; let mut has_f = false;
            let mut first_un = None; let mut un_cnt = 0;
            for &(v, pos) in &cl.lits {
                match assign[v] {
                    Some(b) => { if if pos { b } else { !b } { has_t = true; } else { has_f = true; } }
                    None => { if first_un.is_none() { first_un = Some(v); } un_cnt += 1; }
                }
            }
            if !(has_t && has_f) && un_cnt > 0 && un_cnt < best_len { best_len = un_cnt; best_var = first_un; }
        }
        let v = match best_var { None => return true, Some(v) => v };
        for val in [false, true] {
            assign[v] = Some(val);
            if search(clauses, assign, nodes) { return true; }
            assign[v] = None;
        }
        for u in trail { assign[u] = None; }
        false
    }
    if search(clauses, &mut assign, &mut nodes) {
        (Some(assign.into_iter().map(|o| o.unwrap_or(false)).collect()), nodes)
    } else { (None, nodes) }
}

pub fn solve_unified(n_vars: usize, orig_clauses: &[SignedNAE]) -> (Option<Vec<bool>>, usize) {
    let (res_clauses, undo) = match simplify_phases_1_and_3(n_vars, orig_clauses.to_vec()) {
        Ok(x) => x, Err(()) => return (None, 0) };
    if !phase2_parity_uf_check(n_vars, &res_clauses) { return (None, 0); }
    let (sol_opt, nodes) = phase5_solve_signed_nae(n_vars, &res_clauses);
    if let Some(mut sol) = sol_opt {
        for step in undo.into_iter().rev() {
            match step {
                UndoStep::Peel { priv_var, priv_pos, other_lit } => {
                    let other_val = SignedNAE::eval_lit(&sol, other_lit);
                    let need_lit = !other_val;
                    sol[priv_var] = if priv_pos { need_lit } else { !need_lit };
                }
                UndoStep::Deg2Elim { var_x, p1, a_lits, p2, b_lits } => {
                    sol[var_x] = false;
                    let mut c1 = a_lits.clone(); c1.push((var_x, p1));
                    let mut c2 = b_lits.clone(); c2.push((var_x, p2));
                    if !(SignedNAE { lits: c1 }.is_satisfied(&sol) && SignedNAE { lits: c2 }.is_satisfied(&sol)) {
                        sol[var_x] = true;
                    }
                }
            }
        }
        for cl in orig_clauses {
            assert!(cl.is_satisfied(&sol), "BUG: reconstructed witness failed original clause!");
        }
        (Some(sol), nodes)
    } else { (None, nodes) }
}

/// INDEPENDENT ground truth, added by Fable -- the ASI's driver asserts but never cross-checks
/// UNSAT verdicts against brute force.
fn brute_sat(n: usize, cls: &[SignedNAE]) -> bool {
    (0u32..(1u32 << n)).any(|x| {
        let a: Vec<bool> = (0..n).map(|i| (x >> i) & 1 == 1).collect();
        cls.iter().all(|c| c.is_satisfied(&a))
    })
}

fn main() {
    println!("=== ASI Group AK unified driver, run verbatim + Fable cross-check ===\n");
    let r80_reg = vec![
        SignedNAE::unsigned_triple(0, 1, 2),
        SignedNAE::unsigned_triple(0, 3, 4),
        SignedNAE { lits: vec![(1, true), (5, true)] },
        SignedNAE { lits: vec![(2, true), (5, true)] },
        SignedNAE { lits: vec![(3, true), (5, false)] },
        SignedNAE { lits: vec![(4, true), (5, false)] },
    ];
    let (r_res, r_nodes) = solve_unified(6, &r80_reg);
    println!("R80 regression        | driver says {:<6} | brute force says {:<6} | {}",
        if r_res.is_none() {"UNSAT"} else {"SAT"},
        if brute_sat(6, &r80_reg) {"SAT"} else {"UNSAT"},
        if r_res.is_none() == !brute_sat(6, &r80_reg) {"AGREE"} else {"*** DISAGREE ***"});
    let _ = r_nodes;

    let fano: Vec<SignedNAE> = [[0,1,2],[0,3,4],[0,5,6],[1,3,5],[1,4,6],[2,3,6],[2,4,5]]
        .iter().map(|&[a,b,c]| SignedNAE::unsigned_triple(a,b,c)).collect();
    let t0 = Instant::now();
    let (f_res, f_nodes) = solve_unified(7, &fano);
    println!("Fano (7v/7c)          | driver says {:<6} | brute force says {:<6} | {} ({} nodes, {} us)",
        if f_res.is_none() {"UNSAT"} else {"SAT"},
        if brute_sat(7, &fano) {"SAT"} else {"UNSAT"},
        if f_res.is_none() == !brute_sat(7, &fano) {"AGREE"} else {"*** DISAGREE ***"},
        f_nodes, t0.elapsed().as_micros());

    let f1: Vec<SignedNAE> = fano[..6].to_vec();
    let (f1_res, _) = solve_unified(7, &f1);
    println!("Fano-minus-1 (7v/6c)  | driver says {:<6} | brute force says {:<6} | {}",
        if f1_res.is_none() {"UNSAT"} else {"SAT"},
        if brute_sat(7, &f1) {"SAT"} else {"UNSAT"},
        if f1_res.is_some() == brute_sat(7, &f1) {"AGREE"} else {"*** DISAGREE ***"});

    let codex_r42: Vec<SignedNAE> = [
        [0,13,24],[10,16,24],[7,20,24],[6,10,18],[0,14,25],[8,14,26],[10,13,23],
        [1,10,20],[3,15,21],[5,17,18],[2,7,22],[0,20,26],[11,15,18],[6,19,23],
        [8,17,25],[9,15,20],[3,13,25],[5,7,26],[6,8,15],[1,9,26],[1,12,19],
        [1,11,21],[17,20,22],[12,18,25],[5,8,24],[6,14,20],[2,9,25],[2,15,24],
        [3,10,17],[3,11,26],[5,12,13],[3,8,16],[1,24,25],[0,17,23],[2,16,26]
    ].iter().map(|&[a,b,c]| SignedNAE::unsigned_triple(a,b,c)).collect();
    let t1 = Instant::now();
    let (c_res, c_nodes) = solve_unified(27, &codex_r42);
    println!("Codex R42 (27v/35c)   | driver says {:<6} | (brute force 2^27 skipped) | ({} nodes, {} us)",
        if c_res.is_none() {"UNSAT"} else {"SAT"}, c_nodes, t1.elapsed().as_micros());

    println!("\n=== Fable: randomized soundness sweep the ASI driver omits ===");
    let mut rng: u64 = 0xA51_2026;
    let mut next = || { rng ^= rng<<13; rng ^= rng>>7; rng ^= rng<<17; rng };
    let (mut tested, mut disagree, mut false_unsat, mut false_sat) = (0,0,0,0);
    for _ in 0..4000 {
        let n = 6 + (next() % 5) as usize;
        let m = 4 + (next() % 8) as usize;
        let mut cls = Vec::new();
        for _ in 0..m {
            let a = (next() % n as u64) as usize;
            let b = (next() % n as u64) as usize;
            let c = (next() % n as u64) as usize;
            if a==b || b==c || a==c { continue; }
            cls.push(SignedNAE::unsigned_triple(a,b,c));
        }
        if cls.len() < 3 { continue; }
        tested += 1;
        let truth = brute_sat(n, &cls);
        let (res, _) = solve_unified(n, &cls);
        let driver_sat = res.is_some();
        if driver_sat != truth {
            disagree += 1;
            if truth { false_unsat += 1; } else { false_sat += 1; }
        }
    }
    println!("  {} random instances | disagreements {} | false UNSAT {} | false SAT {}",
        tested, disagree, false_unsat, false_sat);
    if disagree == 0 { println!("  VERDICT: driver is SOUND and COMPLETE on this sweep."); }
    else { println!("  VERDICT: *** driver is UNSOUND -- {} wrong verdicts ***", disagree); }
}
