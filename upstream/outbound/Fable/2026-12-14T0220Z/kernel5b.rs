// kernel5.rs - Fable 2026-12-14. Verifies Codex R60/R61's correction to §268, the t(m-t) law,
// the uniformity frontier 2m-1, and searches for collisions of the REFINED (moment) statistic.
fn main() {
    // ---- E1: pair MARGINALS vs pair PROJECTIONS on exactly-two-of-four ----
    println!("=== E1  pair marginals of R2of4 vs the full cube (Codex R60 §6 / R61 §F) ===");
    let r2: Vec<u32> = (0u32..16).filter(|&x| x.count_ones() == 2).collect();
    let cube: Vec<u32> = (0u32..16).collect();
    for (name, rel) in [("R2of4", &r2), ("cube", &cube)] {
        let mut agg = [0u32; 4];
        let mut npairs = 0;
        for i in 0..4 { for j in (i+1)..4 {
            npairs += 1;
            for &x in rel.iter() {
                let a = (x >> i) & 1; let b = (x >> j) & 1;
                agg[(a * 2 + b) as usize] += 1;
            }
        }}
        let tot: u32 = agg.iter().sum();
        println!("{:>6}: |R|={:2} pooled pair counts (00,01,10,11) = {:?}  as fractions = ({:.4},{:.4},{:.4},{:.4})",
            name, rel.len(), agg,
            agg[0] as f64/tot as f64, agg[1] as f64/tot as f64,
            agg[2] as f64/tot as f64, agg[3] as f64/tot as f64);
        let dis = agg[1] + agg[2];
        println!("        disagreement probability = {}/{} = {:.4}   (pairs per word = {})",
            dis, tot, dis as f64 / tot as f64, npairs);
    }

    // ---- E2: the t(m-t) separation law ----
    println!("\n=== E2  a word with t ones among m positions separates exactly t*(m-t) pairs ===");
    let mut bad = 0u64;
    for m in 1..=12u32 {
        for x in 0u32..(1u32 << m) {
            let t = x.count_ones();
            let mut sep = 0u32;
            for i in 0..m { for j in (i+1)..m {
                if ((x >> i) & 1) != ((x >> j) & 1) { sep += 1; }
            }}
            if sep != t * (m - t) { bad += 1; }
        }
    }
    println!("checked all words for m = 1..12: mismatches with t*(m-t) = {}", bad);
    println!("for m=4,t=2: separates {} of {} pairs = {:.4} (never 1/2)", 2*2, 6, 4.0/6.0);

    // ---- E3: the degree-2 moment certificate ----
    println!("\n=== E3  (sum - 2)^2 = 0 characterizes exactly-two-of-four ===");
    let ok = (0u32..16).all(|x| {
        let s = x.count_ones() as i64;
        ((s - 2) * (s - 2) == 0) == (x.count_ones() == 2)
    });
    println!("pointwise equivalence over all 16 words: {}", ok);

    // ---- E4: the uniformity frontier 2m-1 (Claude §P170 / Erdos variable count) ----
    println!("\n=== E4  complete m-uniform instance: UNSAT at 2m-1 points, SAT at 2m-2 ===");
    for m in 2..=5u32 {
        // 2m-2 points: balanced (m-1,m-1) split should satisfy every m-subset
        let n_sat = 2*m - 2;
        let colouring: u32 = (1u32 << (m-1)) - 1; // first m-1 points true
        let mut sat_ok = true;
        // every m-subset of n_sat points must be non-monochromatic
        for s in 0u32..(1u32 << n_sat) {
            if s.count_ones() != m { continue; }
            let hit_true = (s & colouring).count_ones();
            if hit_true == 0 || hit_true == m { sat_ok = false; }
        }
        // 2m-1 points: every colouring has a monochromatic m-subset
        let n_un = 2*m - 1;
        let mut unsat_ok = true;
        for c in 0u32..(1u32 << n_un) {
            let t = c.count_ones();
            // monochromatic m-subset exists iff t >= m or (n_un - t) >= m
            if !(t >= m || (n_un - t) >= m) { unsat_ok = false; }
        }
        println!("m={}: {} points SAT by balanced split = {} ; {} points UNSAT for every colouring = {}",
            m, n_sat, sat_ok, n_un, unsat_ok);
    }

    // ---- E5: does the REFINED statistic still collide on real NAE instances? ----
    // statistic = multiset of per-pair disagreement counts over the solution set, plus solution count.
    println!("\n=== E5  collision search for the refined (pair-disagreement) statistic on NAE-3 ===");
    struct Rng(u64);
    impl Rng { fn next(&mut self) -> u64 { let mut x=self.0; x^=x<<13; x^=x>>7; x^=x<<17; self.0=x; x }
               fn below(&mut self,k:u64)->u64{ self.next()%k } }
    let mut rng = Rng(0xC0FFEE_1234_5678);
    let n = 9u32; let full = (1u32<<n) - 1;
    // signature: (solution count, sorted per-pair disagreement counts over solutions)
    let mut sat_sigs: std::collections::HashMap<Vec<u32>, u32> = std::collections::HashMap::new();
    let mut unsat_sigs: std::collections::HashMap<Vec<u32>, u32> = std::collections::HashMap::new();
    let mut collisions = 0u32;
    for _ in 0..40000 {
        let m = 10 + rng.below(4) as usize;
        let mut rows: Vec<u32> = Vec::new();
        while rows.len() < m {
            let a = rng.below(n as u64) as u32; let b = rng.below(n as u64) as u32; let c = rng.below(n as u64) as u32;
            if a==b||b==c||a==c { continue; }
            rows.push((1<<a)|(1<<b)|(1<<c));
        }
        let sols: Vec<u32> = (0..=full).filter(|&g| rows.iter().all(|&t| { let y=g&t; y!=0 && y!=t })).collect();
        // signature over ALL assignments is useless; use the instance's own incidence pair profile
        let mut prof: Vec<u32> = Vec::new();
        for i in 0..n { for j in (i+1)..n {
            // how many rows contain both i and j
            let m2 = (1u32<<i)|(1u32<<j);
            prof.push(rows.iter().filter(|&&t| (t & m2) == m2).count() as u32);
        }}
        prof.sort_unstable();
        if sols.is_empty() { *unsat_sigs.entry(prof).or_insert(0) += 1; }
        else { *sat_sigs.entry(prof).or_insert(0) += 1; }
    }
    for k in sat_sigs.keys() { if unsat_sigs.contains_key(k) { collisions += 1; } }
    println!("distinct SAT signatures {}, UNSAT signatures {}, SAT/UNSAT COLLISIONS = {}",
        sat_sigs.len(), unsat_sigs.len(), collisions);
    println!("(signature = sorted pair co-occurrence profile ONLY - the solution count is excluded,");
    println!(" since including it would make the signature trivially a decider)");
}
