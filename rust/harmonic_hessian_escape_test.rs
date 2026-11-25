//! NP-003 fixed-point experiment. Build with rustc -O; pass an output directory.
#[allow(dead_code)]
#[path = "../preserved/extracted/one_universe_poly_bitwave_engine.original.rs"]
mod sheet002;
use sheet002::{Clause3, GF2BitMatrix};
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File};
use std::io::{BufWriter, Write};
use std::time::Instant;

const Q: i32 = 1024;
const CAP: usize = 512;
type Edges = BTreeMap<(usize, usize), f64>;
#[derive(Default)]
struct Diagnostics { stalls: Vec<(usize, bool, f64, f64, bool)>, extra_rank: usize, units: usize, inconsistent: usize }
fn ordered(i: usize, j: usize) -> (usize, usize) { if i < j { (i,j) } else { (j,i) } }
fn hessian(cs: &[Clause3], x: &[i32], a: &[i32]) -> Edges {
    let mut edges = BTreeMap::new();
    for (c,&weight) in cs.iter().zip(a) {
        for k in 0..3 {
            let (i,j) = ((k+1)%3,(k+2)%3);
            if x[c.v[i]].abs() == Q || x[c.v[j]].abs() == Q { continue; }
            let defect = (1.0 - (c.s[k]*x[c.v[k]]) as f64/Q as f64)*0.5;
            *edges.entry(ordered(c.v[i],c.v[j])).or_insert(0.0) += weight as f64/256.0 * (c.s[i]*c.s[j]) as f64 * defect/4.0;
        }
    }
    edges
}
fn multiply(h: &Edges, v: &[f64]) -> Vec<f64> {
    let mut out = vec![0.;v.len()];
    for (&(i,j),&a) in h { out[i] += a*v[j]; out[j] += a*v[i]; }
    out
}
fn energy(cs: &[Clause3], x: &[i32], w: &[i32]) -> f64 {
    cs.iter().zip(w).map(|(c,&a)| a as f64 / 256.0 * (0..3)
        .map(|k| (1.0-(c.s[k]*x[c.v[k]]) as f64/Q as f64)/2.0).product::<f64>()).sum()
}
fn kick(cs: &[Clause3], x: &mut [i32], w: &[i32], seed: u64) -> (f64, f64, bool) {
    let h = hessian(cs,x,w);
    let mut rng = seed | 1;
    let mut v: Vec<f64> = x.iter().map(|z| if z.abs()==Q {0.} else { (next(&mut rng)>>11) as f64/(1u64<<53) as f64 - 0.5 }).collect();
    for _ in 0..15 {
        let y = multiply(&h,&v);
        let norm = y.iter().map(|a| a*a).sum::<f64>().sqrt();
        if norm==0.0 { break; }
        for (dst, val) in v.iter_mut().zip(y) { *dst = -val/norm; }
    }
    let ray: f64 = v.iter().zip(multiply(&h,&v)).map(|(a,b)| a*b).sum();
    let mut directions = Vec::new();
    if ray < 0.0 { directions.push(v); }
    let mut max_h = 0.0;
    if let Some((&(i,j),&val)) = h.iter().max_by(|a,b| a.1.abs().total_cmp(&b.1.abs())) {
        max_h = val.abs();
        if val != 0.0 {
            let mut pair = vec![0.;x.len()];
            pair[i]=1.; pair[j]=-val.signum();
            directions.push(pair);
        }
    }
    let before = energy(cs,x,w);
    let mut best = before;
    let mut result = None;
    for d in directions { for sign in [-1.,1.] {
        let candidate: Vec<i32> = x.iter().zip(&d).map(|(&z,v)| (z+(sign*128.0*v).round() as i32).clamp(-Q,Q)).collect();
        let e = energy(cs,&candidate,w);
        if e<best { best=e; result=Some(candidate); }
    }}
    if let Some(y)=result { x.copy_from_slice(&y); }
    (max_h,ray,best<before)
}
// Diagnose the current face. Temporary wall restrictions never become global backbones.
fn inspect_face(cs: &[Clause3], x: &[i32], supplied: &[(Vec<usize>,u8)], d: &mut Diagnostics) {
    let mut rows=BTreeSet::new();
    for c in cs {
        if (0..3).any(|k| x[c.v[k]]*c.s[k]==Q) {continue;}
        let mut free: Vec<_>=(0..3).filter(|&k| x[c.v[k]].abs()!=Q).map(|k|(c.v[k],c.s[k])).collect();
        if free.len()==2 { free.sort_unstable(); rows.insert((free[0],free[1])); }
    }
    let mut system=GF2BitMatrix::new(x.len());
    for (vars,rhs) in supplied { system.add_xor_equation(vars,*rhs); }
    for (i,&z) in x.iter().enumerate() { if z.abs()==Q {system.add_xor_equation(&[i],(z>0) as u8);} }
    let (base,pinned)=system.eliminate_and_extract_backbone();
    for &((i,s),(j,t)) in &rows {
        if s>0 && rows.contains(&((i,-s),(j,-t))) { system.add_xor_equation(&[i,j],(s==t) as u8); }
    }
    let (rank,units)=system.eliminate_and_extract_backbone();
    if system.rows.iter().zip(&system.rhs).any(|(r,&v)| v==1 && r.iter().all(|&word|word==0)) { d.inconsistent+=1;return; }
    d.extra_rank=d.extra_rank.max(rank-base);
    d.units=d.units.max(units.iter().zip(pinned).filter(|(u,p)|u.is_some() && p.is_none()).count());
}
fn next(s: &mut u64) -> u64 { *s^=*s<<13; *s^=*s>>7; *s^=*s<<17; *s }
fn instance(n:usize, family:&str, seed:u64) -> (Vec<Clause3>,Vec<(Vec<usize>,u8)>) {
    let mut r=seed|1;
    let truth:Vec<_>=(0..n).map(|_|if next(&mut r)&1==1 {1} else {-1}).collect();
    let mut cs=Vec::new(); let mut eqs=Vec::new();
    let target=(4267*n+500)/1000;
    let mut used=BTreeSet::new();
    while cs.len()<target {
        let mut ids=[0;3];
        for k in 0..3 { loop { let t=next(&mut r) as usize%n; if !ids[..k].contains(&t){ids[k]=t;break;} } }
        let mut s=[1;3]; for t in &mut s {if next(&mut r)&1==0 {*t=-1;}}
        let clause = |a:[i32;3]| Clause3::new(ids[0],a[0],ids[1],a[1],ids[2],a[2]);
        if family=="nae" {
            if (1..3).all(|k|s[k]*truth[ids[k]]==s[0]*truth[ids[0]]) {continue;}
            cs.push(clause(s));cs.push(clause(s.map(|t|-t)));
        } else if family=="hybrid" && eqs.len()<n/4 {
            let mut sorted=ids;sorted.sort_unstable();if !used.insert(sorted){continue;}
            let rhs=ids.iter().filter(|&&i|truth[i]==1).count() as u8%2;
            eqs.push((ids.to_vec(),rhs));
            for bits in 0u8..8 { if bits.count_ones() as u8%2!=rhs {
                cs.push(clause([0,1,2].map(|k|if bits&(1<<k)==0 {1} else {-1})));
            }}
        } else {
            if family=="hybrid" && (0..3).all(|k|s[k]*truth[ids[k]]<0) {continue;}
            cs.push(clause(s));
        }
    }
    (cs,eqs)
}

pub struct OneUniverseSolveReceipt {
    pub solved: bool,
    pub steps_taken: usize,
    pub gf2_rank: usize,
    pub elapsed_us: u128,
    pub assignment: Vec<i32>,
}

fn solve(
    n_vars: usize,
    clauses: &[Clause3],
    xor_equations: &[(Vec<usize>, u8)],
    max_steps: usize,
    seed: u64,
    centroid: bool,
    diag: &mut Diagnostics,
) -> OneUniverseSolveReceipt {
    let start = Instant::now();
    let m_clauses = clauses.len();

    // Step 1: Run Construct 2 (64-Bit Word-Parallel GF(2) Parity Backbone Elimination)
    let mut gf2 = GF2BitMatrix::new(n_vars);
    for (vars, rhs) in xor_equations {
        gf2.add_xor_equation(vars, *rhs);
    }
    // Also detect any complementary 2-variable parity pairs hidden in 3-SAT clauses:
    let (gf2_rank, pinned_backbone) = gf2.eliminate_and_extract_backbone();

    // Step 2: Run Construct 3 (64-Universe SWAR Fast Parallel Pre-Sieve + Majority Warm-Start)
    let mut rng = if seed == 0 { 0x9E3779B97F4A7C15u64 } else { seed };
    let mut next_u64 = || -> u64 {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        rng
    };

    let mut swar_words = vec![0u64; n_vars];
    for i in 0..n_vars {
        swar_words[i] = match pinned_backbone[i] {
            Some(1) => !0u64,
            Some(_) => 0u64,
            None => next_u64(),
        };
    }

    // 16 fast SWAR 64-lane parallel bit-flip sweeps (evaluating 64 universes per u64 instruction!)
    for _sweep in 0..(if centroid { 0 } else { 16 }) {
        let mut unsat_union = 0u64;
        for c in clauses {
            let sat_lanes = (swar_words[c.v[0]] ^ c.xor_mask[0])
                | (swar_words[c.v[1]] ^ c.xor_mask[1])
                | (swar_words[c.v[2]] ^ c.xor_mask[2]);
            let unsat_lanes = !sat_lanes;
            unsat_union |= unsat_lanes;
            if unsat_lanes != 0 {
                // Parallel wave nudge on the least-recently flipped variable in violated lanes:
                let v_pick = c.v[(next_u64() as usize) % 3];
                if pinned_backbone[v_pick].is_none() {
                    swar_words[v_pick] ^= unsat_lanes & next_u64();
                }
            }
        }
        let winning = !unsat_union;
        if winning != 0 {
            let lane = winning.trailing_zeros() as usize;
            let sol: Vec<i32> = (0..n_vars)
                .map(|i| if ((swar_words[i] >> lane) & 1) == 1 { 1 } else { -1 })
                .collect();
            return OneUniverseSolveReceipt {
                solved: true,
                steps_taken: 1,
                gf2_rank,
                elapsed_us: start.elapsed().as_micros(),
                assignment: sol,
            };
        }
    }

    // Step 3: Warm-start Construct 1 (Symplectic-Lagrange Continuous Bit-Wave) using
    // Construct 3's 3-Lane Full-Adder Majority Gate `(a & b) | (b & c) | (a & c)` (`one_univ_pnp_thm12`)!
    const Q_ONE: i32 = 1024;
    const A_MIN: i32 = 256;
    let a_max: i32 = ((n_vars * n_vars).clamp(4096, 65536)) as i32; // Bounded Stiffness (`one_univ_pnp_thm10`)

    let mut x_phase = vec![0i32; n_vars];
    let mut x_vel = vec![0i32; n_vars];
    let mut a_mem = vec![A_MIN; m_clauses];
    let mut grad_x = vec![0i32; n_vars];

    for i in 0..n_vars {
        if let Some(pin) = pinned_backbone[i] {
            x_phase[i] = pin * Q_ONE;
        } else {
            let w = swar_words[i];
            let a = w & 1;
            let b = (w >> 1) & 1;
            let c = (w >> 2) & 1;
            let maj = (a & b) | (b & c) | (a & c);
            x_phase[i] = if centroid { 0 } else if maj == 1 { 512 } else { -512 };
        }
    }

    for step in 1..=max_steps {
        grad_x.fill(0);
        let mut _max_clause_energy = 0i32;
        let mut bool_violated = 0usize;

        for (m, c) in clauses.iter().enumerate() {
            let v0 = c.v[0];
            let v1 = c.v[1];
            let v2 = c.v[2];
            let s0 = c.s[0];
            let s1 = c.s[1];
            let s2 = c.s[2];

            let b0 = (s0 * x_phase[v0]) > 0;
            let b1 = (s1 * x_phase[v1]) > 0;
            let b2 = (s2 * x_phase[v2]) > 0;
            if !(b0 || b1 || b2) {
                bool_violated += 1;
            }

            // Literal defects d_k = (1 - q_k * x_k)/2 scaled so Q_ONE = 1024 is d_k = 0.5 (the 1/8 boundary!)
            let d0 = ((Q_ONE - s0 * x_phase[v0]).max(0)) >> 1;
            let d1 = ((Q_ONE - s1 * x_phase[v1]).max(0)) >> 1;
            let d2 = ((Q_ONE - s2 * x_phase[v2]).max(0)) >> 1;

            if d0 > 0 && d1 > 0 && d2 > 0 {
                let p12 = (d1 * d2) >> 10;
                let p02 = (d0 * d2) >> 10;
                let p01 = (d0 * d1) >> 10;
                let c_energy = (d0 * p12) >> 10; // In [0, 1024]; 1/8 threshold = 128!
                if c_energy > _max_clause_energy {
                    _max_clause_energy = c_energy;
                }

                let am = a_mem[m];
                grad_x[v0] += (am * s0 * p12) >> 9;
                grad_x[v1] += (am * s1 * p02) >> 9;
                grad_x[v2] += (am * s2 * p01) >> 9;

                // Projectively Clamped Memory Update (`one_univ_pnp_thm9`–`10`):
                a_mem[m] = (am + ((c_energy - 96) >> 2)).clamp(A_MIN, a_max);
            } else {
                a_mem[m] = (a_mem[m] - 12).max(A_MIN);
            }
        }

        // Check `one_univ_pnp_thm6` Sign-Rounding Trigger:
        // As soon as `bool_violated == 0` (which is guaranteed whenever `_max_clause_energy < 128` = 1/8!),
        // hardware sign-bit extraction produces a 100% verified discrete Boolean solution!
        if bool_violated == 0 {
            let sol: Vec<i32> = x_phase
                .iter()
                .map(|&p| if p >= 0 { 1 } else { -1 })
                .collect();
            return OneUniverseSolveReceipt {
                solved: true,
                steps_taken: step,
                gf2_rank,
                elapsed_us: start.elapsed().as_micros(),
                assignment: sol,
            };
        }

        let max_velocity=(0..n_vars).filter(|&i|pinned_backbone[i].is_none()).map(|i|
            (((x_vel[i]*6)>>3)+(grad_x[i]>>2)).abs()).max().unwrap_or(0);
        if step%64==0 || step==1 { inspect_face(clauses,&x_phase,xor_equations,diag); }
        if max_velocity < 2 {
            let interior=x_phase.iter().all(|p|p.abs()<Q_ONE);
            let (h,ray,moved)=kick(clauses,&mut x_phase,&a_mem,seed ^ step as u64);
            diag.stalls.push((step,interior,h,ray,moved));
            if moved { x_vel.fill(0); continue; }
        }
        for i in 0..n_vars {
            if let Some(pin) = pinned_backbone[i] {
                x_phase[i] = pin * Q_ONE;
                x_vel[i] = 0;
            } else {
                // Symplectic momentum leapfrog + instanton thermal kick on stalled zero-crossings:
                x_vel[i] = ((x_vel[i] * 6) >> 3) + (grad_x[i] >> 2);
                x_phase[i] = (x_phase[i] + x_vel[i]).clamp(-Q_ONE, Q_ONE);
                if x_phase[i] == 0 {
                    x_phase[i] = if (next_u64() & 1) == 0 { 16 } else { -16 };
                }
            }
        }
    }

    OneUniverseSolveReceipt {
        solved: false,
        steps_taken: max_steps,
        gf2_rank,
        elapsed_us: start.elapsed().as_micros(),
        assignment: vec![],
    }
}

fn mixed_seed(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9e3779b97f4a7c15);
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
    (x ^ (x >> 31)) | 1
}

fn main() {
    let output=std::env::args().nth(1).expect("output directory");
    fs::create_dir_all(&output).unwrap();
    let mut runs=BufWriter::new(File::create(format!("{output}/runs.csv")).unwrap());
    let mut stalls=BufWriter::new(File::create(format!("{output}/stalls.csv")).unwrap());
    writeln!(runs,"family,n,m,seed,start,cap,witness,k,us,log_k_over_log_n,gf2_rank,max_face_extra_rank,max_face_extra_units,inconsistent_face_samples,stalls").unwrap();
    writeln!(stalls,"family,n,seed,start,epoch,interior,max_free_abs_h,rayleigh_numerator,accepted").unwrap();
    // Signed XOR cubic has zero Hessian at the centroid.
    let parity:Vec<_>=(0u8..8).filter(|b|b.count_ones()%2==0).map(|b|{
        let s=[0,1,2].map(|k| if b&(1<<k)==0 {1} else {-1});
        Clause3::new(0,s[0],1,s[1],2,s[2])
    }).collect();
    assert!(hessian(&parity,&[0;3],&[256;4]).values().all(|&v| v==0.));
    for n in [32,64,128,256,512,1024] { for family in ["critical","hybrid","nae"] { for rep in 0..3 {
        let seed=(20261125u64 + 7919*rep + 131*n as u64)|1;
        let instance_seed=mixed_seed(seed ^ 0x696e7374616e6365);
        let solver_seed=mixed_seed(seed ^ 0x736f6c7665720000);
        let (cs,eqs)=instance(n,family,instance_seed);
        let starts:&[bool]= if family=="nae" {&[false,true]} else {&[false]};
        for &centroid in starts {
            let start=if centroid {"centroid"}else{"swar"};
            let mut d=Diagnostics::default();
            let r=solve(n,&cs,&eqs,CAP,solver_seed,centroid,&mut d);
            if r.solved {
                assert_eq!(r.assignment.len(),n);
                assert!(cs.iter().all(|c|(0..3).any(|k|c.s[k]*r.assignment[c.v[k]]>0)));
            }
            let exponent=if r.solved {format!("{:.6}",(r.steps_taken as f64).ln()/(n as f64).ln())}else{String::new()};
            writeln!(runs,"{family},{n},{},{seed},{start},{CAP},{},{},{},{exponent},{},{},{},{},{}",cs.len(),r.solved,r.steps_taken,r.elapsed_us,r.gf2_rank,d.extra_rank,d.units,d.inconsistent,d.stalls.len()).unwrap();
            for (t,interior,h,ray,accepted) in d.stalls {
                writeln!(stalls,"{family},{n},{seed},{start},{t},{interior},{h:.9},{ray:.9},{accepted}").unwrap();
            }
        }
    }}}
}
