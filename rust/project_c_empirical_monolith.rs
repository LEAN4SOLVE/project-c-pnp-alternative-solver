//! Sheet 008 corrected experiment. Build with rustc --edition=2021 -O.
//! The optional argument is a directory for the generated certificate and telemetry.
mod sheet008_affine;
use sheet008_affine::*;
#[allow(dead_code, unused_variables, non_snake_case, unused_parens)]
#[path = "../preserved/extracted/ASI_NP_Sheet_008.block1.original.rs"]
mod submitted;
use std::{fmt::Write as _, fs, io, path::Path};
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn pick(&mut self, n: usize) -> usize {
        (self.next() as usize) % n
    }
}
fn planted(n: usize, seed: u64) -> (Vec<Clause>, Vec<Equation>) {
    let mut rng = Rng(seed);
    let x: Vec<_> = (0..n).map(|_| rng.next() & 1 == 0).collect();
    let xor = (0..n / 3)
        .map(|k| (vec![3 * k, 3 * k + 1], x[3 * k] ^ x[3 * k + 1]))
        .collect();
    let mut cnf = vec![];
    while cnf.len() < n * 4267 / 1000 {
        let a = rng.pick(n);
        let mut b = rng.pick(n);
        while b == a {
            b = rng.pick(n)
        }
        let mut c = rng.pick(n);
        while c == a || c == b {
            c = rng.pick(n)
        }
        let row = [a, b, c].map(|i| {
            let v = i as i32 + 1;
            if rng.next() & 1 == 0 {
                v
            } else {
                -v
            }
        });
        if row.iter().any(|&l| value(&x, l)) {
            cnf.push(row);
        }
    }
    (cnf, xor)
}
struct ResultRow {
    solution: Option<Vec<bool>>,
    status: &'static str,
    moves: usize,
    rank: usize,
}
fn walk(base: &Flat, clauses: &[Clause], seed: u64, budget: usize) -> (Option<Vec<bool>>, usize) {
    let mut rng = Rng(seed | 1);
    let dirs = base.moves();
    let mut flip_by = vec![vec![]; base.n];
    let mut occurs = vec![vec![]; base.n];
    for (j, c) in clauses.iter().enumerate() {
        for l in c {
            occurs[l.unsigned_abs() as usize - 1].push(j);
        }
    }
    let touches: Vec<Vec<usize>> = dirs
        .iter()
        .enumerate()
        .map(|(d, g)| {
            let mut t = vec![];
            for &i in g {
                flip_by[i].push(d);
                t.extend_from_slice(&occurs[i]);
            }
            t.sort_unstable();
            t.dedup();
            t
        })
        .collect();
    let holds = |j: usize, x: &[bool]| clauses[j].iter().any(|&l| value(x, l));
    let mut x = base.model();
    let mut bad = Vec::new();
    let mut pos = vec![usize::MAX; clauses.len()];
    let restart = (base.n * 180).max(500);
    for step in 0..=budget {
        if step % restart == 0 {
            x = base.model();
            for g in &dirs {
                if rng.next() & 1 != 0 {
                    for &i in g {
                        x[i] = !x[i]
                    }
                }
            }
            bad.clear();
            pos.fill(usize::MAX);
            for j in 0..clauses.len() {
                if !holds(j, &x) {
                    pos[j] = bad.len();
                    bad.push(j);
                }
            }
        }
        if bad.is_empty() {
            return (Some(x), step);
        }
        if step == budget {
            break;
        }
        let c = clauses[bad[rng.pick(bad.len())]];
        let mut options = Vec::new();
        for l in c {
            options.extend_from_slice(&flip_by[l.unsigned_abs() as usize - 1]);
        }
        options.sort_unstable();
        options.dedup();
        if options.is_empty() {
            break;
        }
        let mut costs = Vec::new();
        for &d in &options {
            for &i in &dirs[d] {
                x[i] = !x[i]
            }
            let breaks = touches[d]
                .iter()
                .filter(|&&j| pos[j] == usize::MAX && !holds(j, &x))
                .count();
            costs.push(breaks);
            for &i in &dirs[d] {
                x[i] = !x[i]
            }
        }
        let best = *costs.iter().min().unwrap();
        if best == 0 || rng.pick(100) >= 55 {
            let mut k = 0;
            options.retain(|_| {
                let keep = costs[k] == best;
                k += 1;
                keep
            });
        }
        let d = options[rng.pick(options.len())];
        for &i in &dirs[d] {
            x[i] = !x[i]
        }
        for &j in &touches[d] {
            let good = holds(j, &x);
            let k = pos[j];
            if good && k != usize::MAX {
                bad.swap_remove(k);
                pos[j] = usize::MAX;
                if k < bad.len() {
                    pos[bad[k]] = k;
                }
            } else if !good && k == usize::MAX {
                pos[j] = bad.len();
                bad.push(j);
            }
        }
    }
    (None, budget)
}
fn solve(n: usize, cnf: &[Clause], extras: &[Equation], seed: u64) -> ResultRow {
    let (derived, rest) = extract(cnf);
    let mut f = Flat::new(n);
    for (row, rhs) in derived.iter().chain(extras) {
        if !f.insert(row, *rhs) {
            return ResultRow {
                solution: None,
                status: "UNSAT-XOR",
                moves: 0,
                rank: f.rank(),
            };
        }
    }
    let candidate = f.model();
    let (x, moves) = if verified(&candidate, cnf, extras) {
        (Some(candidate), 0)
    } else if rest.len() <= 12 {
        (counted_witness(&f, &rest, 8192).unwrap(), 0)
    } else {
        walk(&f, &rest, seed, n * 4000)
    };
    let status = if let Some(ref w) = x {
        assert!(verified(w, cnf, extras));
        "SAT"
    } else if rest.len() <= 12 {
        "UNSAT-COUNT"
    } else {
        "UNKNOWN"
    };
    ResultRow {
        solution: x,
        status,
        moves,
        rank: f.rank(),
    }
}
fn record(
    name: &str,
    n: usize,
    cnf: &[Clause],
    extras: &[Equation],
    seed: u64,
    table: &mut String,
    evidence: &mut String,
) -> ResultRow {
    let r = solve(n, cnf, extras, seed);
    assert_eq!(
        r.status,
        if name == "F4-XOR-core" {
            "UNSAT-XOR"
        } else {
            "SAT"
        }
    );
    writeln!(
        table,
        "{name}\t{n}\t{}\t{}\t{seed}\t{}\t{}\t{}",
        cnf.len(),
        extras.len(),
        r.status,
        r.rank,
        r.moves
    )
    .unwrap();
    let bits = r.solution.as_ref().map_or_else(
        || "-".to_string(),
        |x| x.iter().map(|bit| if *bit { '1' } else { '0' }).collect(),
    );
    writeln!(evidence, "{name}\t{n}\t{}\t{bits}", r.status).unwrap();
    r
}
fn experiments(
    table: &mut String,
    evidence: &mut String,
) -> (Vec<Clause>, Vec<Equation>, Vec<bool>) {
    let mut small = None;
    for n in [16usize, 32, 64, 128, 256, 512] {
        let (cnf, xor) = planted(n, (n as u64).wrapping_mul(0x517CC1B727220A95));
        let s = n as u64 * 9973;
        record("F1-planted", n, &cnf, &[], s, table, evidence);
        let mix = record("source-F1+F2-mixed", n, &cnf, &xor, s, table, evidence);
        if n == 16 {
            small = Some((cnf.clone(), xor.clone(), mix.solution.expect("n16 witness")))
        }
        let chain: Vec<_> = (0..n - 2)
            .flat_map(|i| xor_block([i, i + 1, i + 2], i % 3 == 0))
            .collect();
        record("F2-XOR3-CNF", n, &chain, &[], s, table, evidence);
        let nae: Vec<_> = (0..n)
            .flat_map(|i| {
                let k = if i % 2 == 0 { 1 } else { -1 };
                let c = [
                    k * (i + 1) as i32,
                    -k * (((i + 1) % n + 1) as i32),
                    -k * (((i + 2) % n + 1) as i32),
                ];
                [c, c.map(|l| -l)]
            })
            .collect();
        record("F3-antipodal", n, &nae, &[], s, table, evidence);
        let core = vec![(vec![0, 1], false), (vec![1, 2], false), (vec![0, 2], true)];
        assert_eq!(
            record("F4-XOR-core", n, &[], &core, s, table, evidence).status,
            "UNSAT-XOR"
        );
    }
    small.unwrap()
}
fn calibration() {
    let e = [0.02, 0.05, 0.11, 0.0, 0.09, 0.04, 0.08, 0.01];
    let m = 8f64;
    let mut err = 0f64;
    let mut degrees = 0f64;
    for b in [
        2.,
        std::f64::consts::E,
        10.,
        m.powi(2),
        m.powi(4),
        m.powi(8),
    ] {
        for c in [2., std::f64::consts::E, 10.] {
            let d = submitted::relative_dual_base_log(b, c, 4096.)
                / submitted::relative_dual_base_log(b, c, 16.);
            degrees = degrees.max((d - 3.).abs());
            let (v, p, f, _) = submitted::dual_base_softmax_and_gibbs(b, c, &e);
            err = err
                .max((v - f).abs())
                .max((p.iter().sum::<f64>() - 1.).abs());
            assert!(v >= 0.11 - 1e-14 && v - 0.11 <= m.ln() / b.ln() + 1e-14);
        }
    }
    assert!(err < 1e-14 && degrees < 1e-14);
    println!("R-01 18 base pairs; degree error={degrees:e}, Gibbs error={err:e}");
    let mut triggers = 0;
    let mut large = false;
    for q in 0..8 {
        let c = submitted::Clause3::new(
            0,
            if q & 1 == 0 { 1 } else { -1 },
            1,
            if q & 2 == 0 { 1 } else { -1 },
            2,
            if q & 4 == 0 { 1 } else { -1 },
        );
        for a in -4..=4 {
            for b in -4..=4 {
                for d in -4..=4 {
                    let x = [a as f64 / 4., b as f64 / 4., d as f64 / 4.];
                    let e = c.continuous_energy(&x);
                    if e < 0.125 {
                        triggers += 1;
                        assert!(c.is_satisfied_rounded(&x));
                        large |= 64. * e > 1.;
                    }
                }
            }
        }
    }
    assert!(large);
    println!("R-02 {triggers} strict-threshold triggers across 5832 sign/grid cases; L1>1 fixture verified");
    let pair = [
        submitted::Clause3::new(0, 1, 1, 1, 2, 1),
        submitted::Clause3::new(0, -1, 1, -1, 2, -1),
    ];
    let energy = |x: [f64; 3]| pair.iter().map(|c| c.continuous_energy(&x)).sum::<f64>();
    let mut trace = 0.;
    for i in 0..3 {
        let mut x = [0.; 3];
        x[i] = 1.;
        let up = energy(x);
        x[i] = -1.;
        trace += up + energy(x) - 2. * energy([0.; 3]);
    }
    let h = (energy([1., 1., 0.]) - energy([1., -1., 0.]) - energy([-1., 1., 0.])
        + energy([-1., -1., 0.]))
        / 4.;
    assert_eq!((trace, h), (0., 0.25));
    assert!(energy([0.5, -0.5, 0.]) < energy([0.; 3]));
    assert!(energy([0.5, 0.5, 0.]) > energy([0.; 3])); // the submitted same-sign kick can ascend
    let theta = 0.1_f64;
    let corner = submitted::Clause3::new(0, 1, 1, 1, 2, 1);
    assert!(
        corner.continuous_energy(&[-theta.cos(), -1., -1.]) < corner.continuous_energy(&[-1.; 3])
    );
    println!("R-03 measured NAE Hessian trace={trace}, H12={h}, negative direction and ascending heuristic direction checked");
    let primes = submitted::FIRST_15_PRIMES;
    let prod = primes.iter().map(|&p| p as u128).product::<u128>();
    assert_eq!(prod, submitted::PRIMORIAL_P15 as u128);
    let mut rng = Rng(49);
    for idx in 0..1024 {
        let k = match idx {
            0 => 0,
            1 => prod - 1,
            _ => rng.next() as u128 % prod,
        };
        let mut a = 0u128;
        for p in primes.map(u128::from) {
            let u = prod / p;
            let inv = (1..p).find(|z| u * z % p == 1).unwrap();
            a = (a + (k % p) * u * inv) % prod;
        }
        assert_eq!(a, k);
    }
    let gaps: Vec<_> = submitted::RH_ZERO_GAMMAS
        .windows(2)
        .map(|x| x[1] - x[0])
        .collect();
    assert!(gaps.iter().all(|g| *g > 0.));
    println!("R-04 1024 CRT reconstructions, 31 tabulated gaps, minimum={:.8}; GUE and recurrence untested",gaps.iter().copied().fold(f64::INFINITY,f64::min));
    let mut residual_max = 0f64;
    for s in 0..16 {
        let err: [f64; 4] = std::array::from_fn(|i| {
            if s & (1 << i) == 0 {
                1. / 16.
            } else {
                -1. / 16.
            }
        });
        let x = [0.5, -0.25, 0.75];
        let (a, b, c) = (
            x[0] * x[1] + err[0],
            x[1] * x[2] + err[1],
            x[0] * x[2] + err[2],
        );
        let t = x[0] * x[1] * x[2] + err[3];
        let lift = 1. - x.iter().sum::<f64>() + a + b + c - t;
        let true8 = x.iter().map(|y| 1. - y).product::<f64>();
        let diff = lift - true8;
        assert_eq!(diff, err[0] + err[1] + err[2] - err[3]);
        residual_max = residual_max.max(diff.abs());
    }
    assert_eq!(residual_max, 0.25);
    let mut pivots = vec![];
    for mut v in [[1., 1., 0.], [1., -1., 0.], [0., 0., 1.], [2., 2., 1.]] {
        for u in &pivots {
            let u: &[f64; 3] = u;
            let d: f64 = (0..3).map(|i| v[i] * u[i]).sum();
            let norm: f64 = u.iter().map(|x| x * x).sum();
            for i in 0..3 {
                v[i] -= d * u[i] / norm;
            }
        }
        if v.iter().any(|x| *x != 0.) {
            pivots.push(v)
        }
    }
    assert_eq!(pivots.len(), 3);
    println!("R-05 16 direct Segre residual patterns; max difference={residual_max}; independent directions=3");
    let gamma = 19 * 137 * 137 + 2310 * 421;
    let roots: Vec<u64> = (0..=(gamma / 19u64).isqrt())
        .filter(|x| (gamma - 19 * x * x) % 2310 == 0)
        .collect();
    assert_eq!(roots, vec![17, 137, 193]);
    println!("R-06 gamma={gamma}, candidates=265, roots={roots:?}; integer witnesses checked");
    let p = prod; // Coprime coefficients (p+1, p²), with all 15 filters active.
    let (alpha, beta, target) = (p + 1, p * p, 2 * p + 1);
    let candidates: Vec<u128> = (0..=(target / alpha).isqrt()).collect();
    assert_eq!(candidates, vec![0, 1]);
    let passed: Vec<_> = candidates
        .iter()
        .copied()
        .filter(|x| {
            primes
                .iter()
                .all(|&d| (alpha * x * x) % u128::from(d) == target % u128::from(d))
        })
        .collect();
    assert_eq!(passed, vec![1]);
    assert!(candidates
        .iter()
        .all(|x| (target - alpha * x * x) % beta != 0));
    println!("R-06 fixed-prime counterexample: both candidates are nonroots, one passes all 15 filters (50% rejected).");
}
fn receipt(cnf: &[Clause], xor: &[Equation], x: &[bool]) -> String {
    assert!(verified(x, cnf, xor));
    assert_eq!((cnf.len(), x.len()), (68, 16));
    let mut s = String::from("import Init\n\nset_option maxRecDepth 10000\n\n");
    s.push_str("theorem rust_receipt1_primorial_p15_fits_in_u64 :\n    (614889782588491410 : Nat) = 2*3*5*7*11*13*17*19*23*29*31*37*41*43*47 ∧ 614889782588491410 < (2:Nat)^64 := by decide\n\n");
    let gamma = 19 * 137u64.pow(2) + 2310 * 421;
    writeln!(s,"theorem rust_receipt2_manders_adleman_diophantine_witness_verified :\n    (19 : Nat)*137^2+2310*421={gamma} ∧ 2310 ∣ ({gamma}-19*137^2 : Nat) := by decide\n").unwrap();
    let mask = x
        .iter()
        .enumerate()
        .fold(0u64, |acc, (i, b)| acc | ((*b as u64) << i));
    writeln!(
        s,
        "def rust_witness_n16 (i : Fin 16) : Bool := ({mask} : Nat).testBit i.val\n"
    )
    .unwrap();
    let prop = cnf
        .iter()
        .map(|c| {
            format!(
                "({})",
                c.iter()
                    .map(|l| format!("(rust_witness_n16 {} == {})", l.unsigned_abs() - 1, *l > 0))
                    .collect::<Vec<_>>()
                    .join(" || ")
            )
        })
        .collect::<Vec<_>>()
        .join(" &&\n    ");
    writeln!(s,"theorem rust_receipt3_n16_critical_3sat_68_clauses_kernel_verified :\n    ({prop}) = true := by decide +kernel\n").unwrap();
    let eqs = xor
        .iter()
        .map(|(v, b)| {
            format!(
                "({} == {b})",
                v.iter()
                    .map(|i| format!("rust_witness_n16 {i}"))
                    .collect::<Vec<_>>()
                    .join(" ^^ ")
            )
        })
        .collect::<Vec<_>>()
        .join(" &&\n    ");
    writeln!(s,"theorem rust_receipt4_n16_supplied_xors_verified :\n    ({eqs}) = true := by decide +kernel").unwrap();
    for line in s
        .clone()
        .lines()
        .filter_map(|line| line.strip_prefix("theorem "))
    {
        writeln!(
            s,
            "#print axioms {}",
            line.split_whitespace().next().unwrap()
        )
        .unwrap();
    }
    s
}
fn counting_tests() {
    let mut rng = Rng(819);
    for n in 1..=8 {
        for _ in 0..45 {
            let mut base = Flat::new(n);
            let mut eq = vec![];
            for _ in 0..rng.pick(n + 1) {
                let v: Vec<_> = (0..rng.pick(5)).map(|_| rng.pick(n)).collect();
                let b = rng.pick(2) == 1;
                if base.insert(&v, b) {
                    eq.push((v, b));
                }
            }
            let cnf: Vec<Clause> = (0..rng.pick(10))
                .map(|_| {
                    std::array::from_fn(|_| {
                        let i = rng.pick(n) as i32 + 1;
                        if rng.next() & 1 == 0 {
                            i
                        } else {
                            -i
                        }
                    })
                })
                .collect();
            let brute = (0..1usize << n)
                .filter(|k| {
                    let x: Vec<_> = (0..n).map(|i| k >> i & 1 != 0).collect();
                    verified(&x, &cnf, &eq)
                })
                .count();
            let (ans, _) = count(&base, &cnf, 2048).unwrap();
            assert_eq!(component_count(n, &cnf, &eq, 2048).unwrap().0, ans);
            assert_eq!(ans.0, vec![brute as u64]);
            if let Some(x) = pair_witness(&base, &cnf) {
                assert!(brute > 0 && verified(&x, &cnf, &eq));
            }
            assert_eq!(separator_count(n, &cnf, &eq, &[0], 2048).unwrap(), ans);
            let model = counted_witness(&base, &cnf, 2048).unwrap();
            assert_eq!(model.is_some(), brute > 0);
            if let Some(x) = model {
                assert!(verified(&x, &cnf, &eq));
            }
        }
    }
    for n in [63, 64, 65, 127, 128, 129, 512] {
        let base = Flat::new(n);
        let (full, _) = count(&base, &[], 2).unwrap();
        assert_eq!(full.0[n / 64], 1u64 << (n % 64));
        let rows = vec![[1, 1, 1]; 1024];
        let (half, peak) = count(&base, &rows, 2).unwrap();
        assert_eq!(half.0[(n - 1) / 64], 1u64 << ((n - 1) % 64));
        assert_eq!(peak, 2);
    }
    for n in 1..=10 {
        let independent: Vec<Clause> = (1..=n as i32).map(|i| [i, i, i]).collect();
        let base = Flat::new(n);
        let (models, peak) = count(&base, &independent, 1 << n).unwrap();
        assert_eq!(models.0, vec![1]);
        assert_eq!(peak, 1 << n);
        assert!(count(&base, &independent, (1 << n) - 1).is_none());
    }
    let units: Vec<_> = (1..=512).map(|i| [i, i, i]).collect();
    let (answer, peak) = component_count(512, &units, &[], 2).unwrap();
    assert_eq!(answer.0[0], 1);
    assert!(answer.0[1..].iter().all(|w| *w == 0));
    assert_eq!(peak, 2);
    let (answer, _) = component_count(512, &[], &[], 1).unwrap();
    assert_eq!(answer.0[8], 1);
    assert!(answer.0[..8].iter().all(|w| *w == 0));
    println!("Component factorization: 512 independent unit clauses counted at peak 2 per component; 512 free bits returned exactly 2^512.");
    let large_petals: Vec<Clause> = (3..=514).map(|i| [1, 2, i]).collect();
    let total = separator_count(514, &large_petals, &[], &[0, 1], 2).unwrap();
    assert_eq!(total.0[8], 3);
    assert_eq!(total.0[0], 1);
    assert!(total.0[1..8].iter().all(|w| *w == 0));
    println!("Connected sunflower: 514 variables, 512 clauses, four branches on two shared variables, exact count 3 * 2^512 + 1, component key budget 2.");
    // Four pigeons must use three disjoint holes; this CNF contains no extracted parity.
    let mut pigeon: Vec<Clause> = (0..4).map(|p| [3 * p + 1, 3 * p + 2, 3 * p + 3]).collect();
    for h in 1..=3 {
        for a in 0..4 {
            for b in a + 1..4 {
                pigeon.push([-(3 * a + h), -(3 * b + h), -(3 * b + h)]);
            }
        }
    }
    assert!(extract(&pigeon).0.is_empty());
    let (all, peak) = component_count(12, &pigeon, &[], 100000).unwrap();
    assert!(!all.nonzero());
    pigeon.remove(3);
    let (short, _) = component_count(12, &pigeon, &[], 100000).unwrap();
    assert_eq!(short.0, vec![6]);
    let brute = (0..4096)
        .filter(|a| {
            verified(
                &(0..12).map(|i| (a >> i) & 1 == 1).collect::<Vec<_>>(),
                &pigeon,
                &[],
            )
        })
        .count();
    assert_eq!(brute, 6);
    println!("Pure CNF pigeonhole 4 into 3: 22 clauses, no extracted parities, zero models, peak {peak} keys; removing the fourth positive clause gives exactly six.");
    let triples: Vec<Clause> = (0..170)
        .map(|i| [3 * i + 1, 3 * i + 2, 3 * i + 3])
        .collect();
    let (models, peak) = component_count(510, &triples, &[], 2).unwrap();
    assert_eq!(peak, 2);
    println!(
        "Independent triples: 170 components, exact count limbs (little endian) {:?}.",
        models.0
    );
    let mut five = vec![];
    for i in 1..=5 {
        for j in i + 1..=5 {
            for k in j + 1..=5 {
                five.push([i, j, k]);
                five.push([-i, -j, -k]);
            }
        }
    }
    assert!(extract(&five).0.is_empty());
    assert!(!component_count(5, &five, &[], 1000).unwrap().0.nonzero());
    for j in 0..five.len() {
        let mut deletion = five.clone();
        deletion.remove(j);
        assert_eq!(
            component_count(5, &deletion, &[], 1000).unwrap().0 .0,
            vec![1]
        );
    }
    println!("Fable NAE-5: zero models with all 20 clauses, zero extracted parity rows, exactly one model after each of 20 single-clause deletions.");
    let petals: Vec<Clause> = (3..15).map(|i| [1, 2, i]).collect();
    let base = Flat::new(14);
    let witness = pair_witness(&base, &petals).expect("positive forest bound");
    assert!(verified(&witness, &petals, &[]));
    println!("Pair-overlap certificate: 12 petals, ordinary union bound 12/8, certified model fraction >= 3/16. Independent unit failures: 2^n retained keys through n=10.");
    // Source XORs constrain a mixed formula even when there are no pinned bits.
    let eq = vec![(vec![0, 1], true)];
    let bad = (0..64)
        .find(|&s| {
            let raw = submitted::solve_unified_project_c(2, &[], &[(vec![0, 1], 1)], 2, s);
            let x: Vec<_> = raw.witness.iter().map(|&v| v == 1).collect();
            raw.solved && !verified(&x, &[], &eq)
        })
        .expect("negative control");
    println!("Mixed-XOR negative control: submitted solver reports invalid SAT at seed {bad}");
    println!("Exact affine counting: 360 model-count and witness comparisons; 7 multiword cases through n=512, 1024 duplicate clauses, peak=2.");
}
fn main() -> io::Result<()> {
    let out = std::env::args().nth(1).unwrap_or_else(|| ".".into());
    let dir = Path::new(&out);
    fs::create_dir_all(dir)?;
    calibration();
    counting_tests();
    let mut table =
        String::from("family\tn\tclauses\tsupplied_xors\tseed\tstatus\trank\taffine_walk_moves\n");
    let mut evidence = String::from("family\tn\tstatus\tbits_in_variable_order\n");
    let (cnf, xor, x) = experiments(&mut table, &mut evidence);
    fs::write(dir.join("witnesses.tsv"), evidence)?;
    print!("R-07\n{table}");
    let mut growth = String::from("family\tn\t2n\twalk_moves_n\twalk_moves_2n\tlog2_move_ratio\n");
    let mut prev = std::collections::BTreeMap::new();
    for row in table.lines().skip(1) {
        let fields: Vec<_> = row.split('\t').collect();
        let family = fields[0];
        let n: usize = fields[1].parse().unwrap();
        let moves: usize = fields[7].parse().unwrap();
        if let Some((old, steps)) = prev.insert(family, (n, moves)) {
            let slope = if steps > 0 && moves > 0 {
                format!("{:.8}", (moves as f64 / steps as f64).log2())
            } else {
                "NA".into()
            };
            writeln!(growth, "{family}\t{old}\t{n}\t{steps}\t{moves}\t{slope}").unwrap();
        }
    }
    fs::write(dir.join("growth.tsv"), growth)?;
    let xor_text = xor
        .iter()
        .map(|(vs, b)| {
            format!(
                "{} = {}",
                vs.iter()
                    .map(|i| (i + 1).to_string())
                    .collect::<Vec<_>>()
                    .join(" "),
                *b as u8
            )
        })
        .collect::<Vec<_>>()
        .join("\n");
    fs::write(dir.join("witness-input.xor"), format!("{xor_text}\n"))?;
    fs::write(dir.join("runs.tsv"), &table)?;
    fs::write(
        dir.join("EmpiricalPNPReceipts.lean"),
        receipt(&cnf, &xor, &x),
    )?;
    let mut input = String::from("p cnf 16 68\n");
    for c in cnf {
        writeln!(input, "{} {} {} 0", c[0], c[1], c[2]).unwrap();
    }
    fs::write(dir.join("witness-input.cnf"), input)?;
    let unknown = table.lines().filter(|r| r.contains("\tUNKNOWN\t")).count();
    println!("Generated kernel receipt; unknown runs={unknown}");
    Ok(())
}
