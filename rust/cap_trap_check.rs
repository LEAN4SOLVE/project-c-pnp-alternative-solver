// [Fable 2026-11-26 UTC] Independent enumeration check of the CAP TRAP of Lean §104/§105.
// capTrap G : variables 0,1,2 = x_0,x_1,x_2 ; 3+2i,4+2i = a_i,b_i for i < K, K = G+1.
// clauses   : C0 = (x0 v x1 v x2) ; guard(j,i) = (~x_j v a_i v b_i).
// Claim checked: at the all-false vertex exactly C0 is violated, and every assignment within three
// flips either leaves C0 violated or has at least K-2 violated clauses.  Hence for weights in [1,B]
// with B <= K-2 no three-flip move lowers the weighted energy.
fn main() {
    println!("{:>3} {:>3} {:>4} {:>4} {:>8} {:>10} {:>10} {:>8}",
             "G", "K", "N", "M", "subsets", "min_repair", "predicted", "tight");
    // G = 1 has K-2 = 0 and is solvable in three flips; the trap needs K-2 >= B >= 1, i.e. G >= 2.
    for g in 1usize..=12 {
        let k = g + 1;
        let n = 3 + 2 * k;
        // clause list: (var, negated) triples
        let mut cls: Vec<[(usize, bool); 3]> = Vec::new();
        cls.push([(0, false), (1, false), (2, false)]);
        for i in 0..k {
            for j in 0..3 {
                cls.push([(j, true), (3 + 2 * i, false), (4 + 2 * i, false)]);
            }
        }
        let m = cls.len();
        let viol = |asg: &Vec<bool>| -> usize {
            cls.iter().filter(|c| !c.iter().any(|&(v, neg)| asg[v] != neg)).count()
        };
        // the designed solution: x_0 true, every a_i true
        let mut sol = vec![false; n];
        sol[0] = true;
        for i in 0..k { sol[3 + 2 * i] = true; }
        assert_eq!(viol(&sol), 0, "designed solution must satisfy every clause");
        let base = vec![false; n];
        assert_eq!(viol(&base), 1, "all-false vertex must violate exactly one clause");
        // enumerate every set of at most three flipped variables
        let mut count = 0usize;
        let mut min_repair = usize::MAX;   // min violated among assignments that satisfy C0
        let mut min_any = usize::MAX;
        for a in 0..=n {
            for b in a..=n {
                for c in b..=n {
                    let mut asg = base.clone();
                    if a < n { asg[a] = true; }
                    if b < n { asg[b] = true; }
                    if c < n { asg[c] = true; }
                    count += 1;
                    let v = viol(&asg);
                    min_any = min_any.min(v);
                    let c0_sat = asg[0] || asg[1] || asg[2];
                    if c0_sat { min_repair = min_repair.min(v); }
                }
            }
        }
        let predicted = k - 2;
        println!("{:>3} {:>3} {:>4} {:>4} {:>8} {:>10} {:>10} {:>8}",
                 g, k, n, m, count, min_repair, predicted,
                 if min_repair == predicted { "yes" } else { "NO" });
        assert!(min_repair >= predicted, "repair cheaper than predicted at G={}", g);
        if g >= 2 {
            assert!(min_any >= 1, "a three-flip move solved the instance at G={}", g);
        }
    }
    println!("\nAll G checked: every three-flip repair of the violated clause leaves at least K-2 = G-1");
    println!("clauses violated, so a weight cap B <= G-1 can never pay for the repair.");
}
