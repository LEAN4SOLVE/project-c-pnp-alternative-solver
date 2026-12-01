// APPEND to /opt/lean/rs/pelp/src/partf.rs ; main.rs arm:  "xoriff" => partf::xoriff(n, m, trials, seed, with_lp(0/1))
// (the c4/c5 lines are gated: cap-4 only for n<=44, cap-5 only for n<=26; a '0' at larger n means SKIPPED, not 'failed')
pub fn closure_conflict(blocks: &[([usize; 3], i32)], cap: u32) -> bool {
    use std::collections::HashMap;
    let mut f: HashMap<u64, i32> = HashMap::new();
    let mut order: Vec<u64> = vec![];
    let mut queue: Vec<u64> = vec![];
    for (t, s) in blocks {
        let m = (1u64 << t[0]) | (1u64 << t[1]) | (1u64 << t[2]);
        match f.get(&m) { Some(&o) => { if o != *s { return true; } } None => { f.insert(m, *s); order.push(m); queue.push(m); } }
    }
    while let Some(x) = queue.pop() {
        let sx = f[&x];
        let mut i = 0;
        while i < order.len() {
            let y = order[i]; i += 1;
            if y == x { continue; }
            let z = x ^ y;
            if z.count_ones() > cap { continue; }
            let sz = sx * f[&y];
            match f.get(&z) { Some(&o) => { if o != sz { return true; } } None => { f.insert(z, sz); order.push(z); queue.push(z); } }
        }
    }
    false
}
pub fn gf2_inconsistent(blocks: &[([usize; 3], i32)], n: usize) -> bool {
    let mut rows: Vec<u64> = blocks.iter().map(|(t, s)| (1u64 << t[0]) | (1u64 << t[1]) | (1u64 << t[2]) | if *s == -1 { 1u64 << n } else { 0 }).collect();
    let mut r = 0;
    for c in 0..n {
        if let Some(p) = (r..rows.len()).find(|&i| rows[i] >> c & 1 == 1) {
            rows.swap(r, p);
            for i in 0..rows.len() { if i != r && rows[i] >> c & 1 == 1 { rows[i] ^= rows[r]; } }
            r += 1;
        }
    }
    rows[r..].iter().any(|&w| w >> n & 1 == 1)
}
pub fn xoriff(n: usize, m: usize, trials: usize, seed: u64, with_lp: bool) {
    let mut rng = Rng(seed | 1);
    let (mut t_inc, mut t_cc, mut t_lp, mut agree, mut both_ok, mut lpmin_pos_cc0) = (0, 0, 0, 0, 0, 0);
    let mut c4 = 0; let mut c5 = 0;
    for _ in 0..trials {
        let mut blocks: Vec<([usize; 3], i32)> = vec![];
        for _ in 0..m {
            let mut vs = vec![];
            while vs.len() < 3 { let v = rng.below(n); if !vs.contains(&v) { vs.push(v); } }
            vs.sort();
            blocks.push(([vs[0], vs[1], vs[2]], if rng.below(2) == 0 { 1 } else { -1 }));
        }
        let inc = gf2_inconsistent(&blocks, n);
        let cc = closure_conflict(&blocks, 3);
        if n <= 44 && closure_conflict(&blocks, 4) { c4 += 1; }
        if n <= 26 && closure_conflict(&blocks, 5) { c5 += 1; }
        if inc { t_inc += 1; }
        if cc { t_cc += 1; }
        if with_lp {
            let mut cl: Vec<Clause> = vec![];
            for (t, s) in &blocks { cl.extend(xor_block(*t, *s)); }
            let mut both = product_cuts(&all_coords(n));
            both.extend(triangle_cuts(n));
            let v = solve(&cl, &both);
            let pos = v > 1e-7;
            if pos { t_lp += 1; }
            if pos == cc { agree += 1; }
            if cc && v >= 1.0 / 4.0 - 1e-9 { both_ok += 1; }
            if !cc && pos { lpmin_pos_cc0 += 1; }
        }
    }
    println!("xoriff n={} m={} trials={}: GF2-inconsistent={} closure3-conflict={} closure4-conflict={} closure5-conflict={}", n, m, trials, t_inc, t_cc, c4, c5);
    if with_lp { println!("   LP(prod+tri,all coords)>0: {}  agree(LP>0 <=> closure3 conflict): {}/{}  closure-conflict&&LP>=1/4: {}  LP>0 but no closure conflict: {}", t_lp, agree, trials, both_ok, lpmin_pos_cc0); }
}
