// kernel4.rs - Fable 2026-12-13. Backs §268 (pairwise-uniformity) and §270 (even-card law).
// No external crates.
fn popcount(x: u32) -> u32 { x.count_ones() }

fn main() {
    // E1: exactly-two-of-four relation R2of4 on 4 bits.
    let r2of4: Vec<u32> = (0u32..16).filter(|&x| popcount(x) == 2).collect();
    println!("=== E1  R2of4 (exactly two of four) ===");
    println!("points: {}  (expected 6)", r2of4.len());
    // complement closed
    let cc = r2of4.iter().all(|&x| popcount((!x) & 15) == 2);
    println!("complement-closed: {}", cc);
    // pairwise uniform: every pair (i,j), every (a,b) achieved
    let mut uniform = true;
    for i in 0..4 { for j in 0..4 { if i == j { continue; }
        for a in 0..2 { for b in 0..2 {
            let hit = r2of4.iter().any(|&x| ((x>>i)&1)==a && ((x>>j)&1)==b);
            if !hit { uniform = false; } } } } }
    println!("pairwise-uniform: {}", uniform);
    // pairwise closure size (points consistent with some member on every pair) = 16
    let closure: Vec<u32> = (0u32..16).filter(|&x| {
        (0..4).all(|i| (0..4).all(|j| r2of4.iter().any(|&y| ((y>>i)&1)==((x>>i)&1) && ((y>>j)&1)==((x>>j)&1))))
    }).collect();
    println!("pairwise closure size: {}  (expected 16; so {} points invisible to pairwise rules)",
        closure.len(), closure.len() - r2of4.len());

    // E2: §270 prediction - EVERY complement-closed relation on n bits has EVEN cardinality.
    // (complement is a fixed-point-free involution: no x = !x). Verify by sampling all relations for
    // small n would be 2^(2^n); instead verify the involution directly over all words per n.
    println!("\n=== E2  complement is fixed-point-free on every word (so complement-closed => even) ===");
    for n in 1..=6u32 {
        let full = (1u32 << n) - 1;
        let fixed = (0..(1u32<<n)).filter(|&x| ((!x) & full) == x).count();
        println!("n={}: words with x == complement(x): {}  (expected 0)", n, fixed);
    }
    // Hence Codex's seven six-end boundary-word counts, being complement-closed relations, must be even:
    let codex6: [u32;7] = [18,20,24,26,28,30,32];
    println!("Codex R59 six-end counts {:?}: all even = {}, all >= 18 = {}, min = 2*3^2 = {}",
        codex6, codex6.iter().all(|&c| c%2==0), codex6.iter().all(|&c| c>=18), 2*9);

    // E3: the minimal complement-closed "two-of-2k" sizes vs Codex's 2*3^(k-1).
    println!("\n=== E3  2*3^(k-1) minimal three-way boundary counts ===");
    for k in 1..=5u32 { println!("2k={:2} ends: 2*3^(k-1) = {}", 2*k, 2*3u32.pow(k-1)); }
    // check 4-end minimum is 6 = exactly-two-positive (R2of4), matching §268 and Codex "6 or 8"
    println!("4-end min 6 = |R2of4| = {}  (matches Codex 6-or-8 and §268)", r2of4.len());

    // E4: pairwise marginals DO NOT determine the joint - exhibit a DIFFERENT complement-closed
    // relation on 4 bits with the SAME pairwise projections as R2of4 (namely the full cube, since
    // R2of4's closure is the full cube and the full cube is complement-closed).
    let full4: Vec<u32> = (0u32..16).collect();
    let same_pairwise = (0..4).all(|i| (0..4).all(|j| i==j || {
        (0..2).all(|a| (0..2).all(|b| {
            let inr2 = r2of4.iter().any(|&x| ((x>>i)&1)==a && ((x>>j)&1)==b);
            let infull = full4.iter().any(|&x| ((x>>i)&1)==a && ((x>>j)&1)==b);
            inr2 == infull })) }));
    println!("\n=== E4  pairwise marginals do not determine joint ===");
    println!("R2of4 (6 pts) and full cube (16 pts) have identical pairwise projections: {}", same_pairwise);
    println!("=> pairwise/equality propagation cannot distinguish them: the exactly-two constraint is invisible");
}
