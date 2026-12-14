// Dynamic polynomial-calculus refutation at degree <= D over GF(2), multilinear.
// Monomials are encoded as u64 bitmasks on up to 64 variables; polynomials are Vec<u64> of monomials (duplicates XOR to cancel).
pub fn popcount(x: u64) -> u32 { x.count_ones() }
pub fn monomial_degree(m: u64) -> u32 { m.count_ones() }
// Multiply p by x_v (multilinear, x_v^2 = x_v): each monomial m -> m | (1<<v)
pub fn mul_var(p: &[u64], v: usize) -> Vec<u64> {
    let bit = 1u64 << v;
    let mut out: Vec<u64> = p.iter().map(|&m| m | bit).collect();
    // deduplicate XOR
    out.sort_unstable();
    let mut final_: Vec<u64> = Vec::new();
    let mut i = 0;
    while i < out.len() { if i + 1 < out.len() && out[i] == out[i + 1] { i += 2; } else { final_.push(out[i]); i += 1; } }
    final_
}
pub fn add(p: &[u64], q: &[u64]) -> Vec<u64> {
    let mut r = Vec::with_capacity(p.len() + q.len());
    let (mut i, mut j) = (0, 0);
    while i < p.len() && j < q.len() {
        if p[i] < q[j] { r.push(p[i]); i += 1; }
        else if p[i] > q[j] { r.push(q[j]); j += 1; }
        else { i += 1; j += 1; }
    }
    while i < p.len() { r.push(p[i]); i += 1; }
    while j < q.len() { r.push(q[j]); j += 1; }
    r
}
pub fn deg(p: &[u64]) -> u32 { p.iter().map(|&m| monomial_degree(m)).max().unwrap_or(0) }
// NAE_k clause polynomial = 1 + sum_{j=1}^{k-1} e_j(y), y_i = x_v + s.
// Represented in the multilinear x_v basis by expansion.
pub fn clause_poly(c: &[(usize, u8)]) -> Vec<u64> {
    let k = c.len();
    // start with 0
    let mut acc: Vec<u64> = vec![0u64]; // represents "1"
    // actually: we build sum_{j=1}^{k-1} e_j(y) + 1
    // e_j(y) = sum over J subset [k], |J|=j of prod_{i in J} y_i = sum over J prod (x_{v_i} + s_i)
    let mut poly: Vec<u64> = vec![0u64]; // "1" = {empty monomial}
    for j in 1..k {
        // Iterate J subsets of size j
        let mut idxs: Vec<usize> = (0..j).collect();
        loop {
            // product of (x_{v_i} + s_i) for i in idxs
            let mut term: Vec<u64> = vec![0u64]; // = 1
            for &i in &idxs {
                let (v, s) = c[i];
                let bit = 1u64 << v;
                // multiply term by (x_v + s): result = term*x_v + s*term
                let mut new_term: Vec<u64> = term.iter().map(|&m| m | bit).collect();
                if s == 1 {
                    for &m in &term { new_term.push(m); }
                }
                new_term.sort_unstable();
                let mut collapsed: Vec<u64> = Vec::new();
                let mut i2 = 0;
                while i2 < new_term.len() { if i2 + 1 < new_term.len() && new_term[i2] == new_term[i2 + 1] { i2 += 2; } else { collapsed.push(new_term[i2]); i2 += 1; } }
                term = collapsed;
            }
            poly = add(&poly, &term);
            // next subset
            let mut r = j;
            while r > 0 && idxs[r - 1] == k - j + r - 1 { r -= 1; }
            if r == 0 { break; }
            idxs[r - 1] += 1;
            for i in r..j { idxs[i] = idxs[i - 1] + 1; }
        }
    }
    poly
}
// Dynamic PC: refutes iff 1 can be derived with intermediate degree <= max_deg.
// Returns true if 1 is derived.
pub fn pc_refutes(n: usize, clauses: &[Vec<(usize, u8)>], max_deg: u32) -> bool {
    if n > 32 { return false; } // bound for u64 monomial masks
    let mut basis: Vec<Vec<u64>> = Vec::new();
    let mut leading_map: std::collections::HashMap<u64, usize> = std::collections::HashMap::new();
    // Reduce p modulo basis using leading monomials in lex order.
    let reduce = |p: Vec<u64>, basis: &Vec<Vec<u64>>, leading_map: &std::collections::HashMap<u64, usize>| -> Vec<u64> {
        let mut p = p;
        loop {
            if p.is_empty() { return p; }
            let leader = *p.last().unwrap();
            if let Some(&idx) = leading_map.get(&leader) {
                p = add(&p, &basis[idx]);
            } else { return p; }
        }
    };
    for c in clauses {
        let p = clause_poly(c);
        if deg(&p) > max_deg { continue; }
        let r = reduce(p, &basis, &leading_map);
        if r.is_empty() { continue; }
        if r == vec![0u64] { return true; }
        leading_map.insert(*r.last().unwrap(), basis.len());
        basis.push(r);
    }
    // Saturation: multiply basis by variables.
    let mut changed = true;
    let mut step = 0;
    while changed && step < 5000 {
        changed = false; step += 1;
        let snapshot: Vec<Vec<u64>> = basis.clone();
        for p in &snapshot {
            for v in 0..n {
                let q = mul_var(p, v);
                if deg(&q) > max_deg { continue; }
                let r = reduce(q, &basis, &leading_map);
                if r.is_empty() { continue; }
                if r == vec![0u64] { return true; }
                leading_map.insert(*r.last().unwrap(), basis.len());
                basis.push(r);
                changed = true;
            }
        }
    }
    false
}
