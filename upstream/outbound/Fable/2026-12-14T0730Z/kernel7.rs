// Fable kernel7: (A) answer-flip census of degree-preserving single-endpoint swaps;
// (B) refutation power of degree-2 GF(2) linearization (x_v and y_{uv} as unknowns, Gaussian elimination).
const N: usize = 8;
struct Rng(u64);
impl Rng { fn next(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0 }
           fn below(&mut self, k: usize) -> usize { (self.next() % k as u64) as usize } }
fn sat(cl: &[[usize; 3]]) -> bool {
    (0u32..(1 << N)).any(|g| cl.iter().all(|c| { let s = ((g >> c[0]) & 1) + ((g >> c[1]) & 1) + ((g >> c[2]) & 1); s == 1 || s == 2 }))
}
fn pid(a: usize, b: usize) -> usize { let (u, v) = if a < b { (a, b) } else { (b, a) }; N + u * N + v }
// linear system over GF(2): columns 0..N for x, N.. for pairs, last bit = rhs. Returns true if INCONSISTENT.
fn lin_refutes(cl: &[[usize; 3]]) -> bool {
    let cols = N + N * N; // generous
    let mut rows: Vec<Vec<u64>> = Vec::new();
    let words = (cols + 1 + 63) / 64;
    for c in cl {
        let mut r = vec![0u64; words];
        let mut flip = |i: usize, r: &mut Vec<u64>| { r[i / 64] ^= 1 << (i % 64); };
        for &v in c { flip(v, &mut r); }
        flip(pid(c[0], c[1]), &mut r); flip(pid(c[1], c[2]), &mut r); flip(pid(c[0], c[2]), &mut r);
        flip(cols, &mut r); // rhs = 1
        rows.push(r);
    }
    let mut piv = 0;
    for col in 0..cols {
        if let Some(p) = (piv..rows.len()).find(|&i| (rows[i][col / 64] >> (col % 64)) & 1 == 1) {
            rows.swap(piv, p);
            for i in 0..rows.len() { if i != piv && (rows[i][col / 64] >> (col % 64)) & 1 == 1 {
                let pr = rows[piv].clone(); for w in 0..words { rows[i][w] ^= pr[w]; } } }
            piv += 1;
        }
    }
    rows.iter().any(|r| { (0..cols).all(|c| (r[c / 64] >> (c % 64)) & 1 == 0) && (r[cols / 64] >> (cols % 64)) & 1 == 1 })
}
fn main() {
    let mut rng = Rng(0x9E3779B97F4A7C15);
    for &m in &[10usize, 12, 14, 16] {
        let (mut ns, mut nu, mut flips_from_unsat, mut swaps_unsat, mut flips_from_sat, mut swaps_sat) = (0, 0, 0u64, 0u64, 0u64, 0u64);
        let (mut isolated_unsat, mut lin_ref, mut lin_ref_sat_bug) = (0, 0, 0);
        for _ in 0..4000 {
            let mut cl: Vec<[usize; 3]> = (0..m).map(|_| { let a = rng.below(N); let mut b = rng.below(N); while b == a { b = rng.below(N); }
                let mut c = rng.below(N); while c == a || c == b { c = rng.below(N); } [a, b, c] }).collect();
            let s = sat(&cl);
            let lr = lin_refutes(&cl);
            if s { ns += 1; if lr { lin_ref_sat_bug += 1; } } else { nu += 1; if lr { lin_ref += 1; } }
            let (mut sw, mut fl) = (0u64, 0u64);
            for i in 0..m { for j in 0..m { if i == j { continue; } for p in 0..3 { for q in 0..3 {
                let (u, w) = (cl[i][p], cl[j][q]);
                if u == w || cl[i].contains(&w) || cl[j].contains(&u) { continue; }
                cl[i][p] = w; cl[j][q] = u;
                sw += 1; if sat(&cl) != s { fl += 1; }
                cl[i][p] = u; cl[j][q] = w;
            }}}}
            if s { swaps_sat += sw; flips_from_sat += fl; } else { swaps_unsat += sw; flips_from_unsat += fl; if sw > 0 && fl == sw { isolated_unsat += 1; } }
        }
        println!("n={} m={:>2}  SAT {:>4} UNSAT {:>4} | swap flips: from UNSAT {:.3} ({}/{})  from SAT {:.4} | switch-isolated UNSAT {} | deg-2 linearization refutes {}/{} UNSAT (false refutations on SAT: {})",
            N, m, ns, nu, if swaps_unsat > 0 { flips_from_unsat as f64 / swaps_unsat as f64 } else { 0.0 }, flips_from_unsat, swaps_unsat,
            if swaps_sat > 0 { flips_from_sat as f64 / swaps_sat as f64 } else { 0.0 }, isolated_unsat, lin_ref, nu, lin_ref_sat_bug);
    }
}
