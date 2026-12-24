// faldec v17 - DOES THE PROMISE CLASS CONTAIN A GROWING MINIMALLY-UNSATISFIABLE FAMILY?
// Lean frame: Fable §310 (minimality is required), §318 (designs are excluded as too easy).
//
// This is the hinge.  §310 proved glue-based towers cannot test degree growth.  §318 proved the
// real leg's domain is the 2-designs, which are far from satisfiable and so not the hard case.
// Steiner systems cap at v = 9 under degree four.  So every family the project can currently test
// is either reducible or extremal, and axis 6 is UNTESTABLE until an in-class growing minimal
// family is exhibited or ruled out.
//
// Minimally unsatisfiable: UNSAT, and every proper subset of the clauses is satisfiable.
// Counting: minimal UNSAT needs m > n; degree four caps m <= 4n/3; so the window is n < m <= 4n/3.
use std::io::Write;

struct Rng(u64);
impl Rng { fn next(&mut self)->u64{let mut x=self.0;x^=x<<13;x^=x>>7;x^=x<<17;self.0=x;x}
           fn below(&mut self,n:usize)->usize{(self.next()%(n as u64)) as usize} }

fn is_sat(n: usize, cls: &[[usize;3]]) -> bool {
    (0u32..(1u32<<n)).any(|x| cls.iter().all(|cl| {
        let (p,q,r)=((x>>cl[0])&1,(x>>cl[1])&1,(x>>cl[2])&1); !(p==q&&q==r) }))
}

/// Minimal: UNSAT and every single-clause deletion is SAT.
fn is_minimal_unsat(n: usize, cls: &[[usize;3]]) -> bool {
    if is_sat(n, cls) { return false; }
    for i in 0..cls.len() {
        let sub: Vec<[usize;3]> = cls.iter().enumerate()
            .filter(|(j,_)| *j != i).map(|(_,c)| *c).collect();
        if !is_sat(n, &sub) { return false; }
    }
    true
}

/// Generate a proper-linear instance with max degree 4 and exactly m clauses.
fn gen(n: usize, m: usize, rng: &mut Rng) -> Option<Vec<[usize;3]>> {
    let mut cls: Vec<[usize;3]> = Vec::new();
    let mut deg = vec![0usize; n];
    let mut used = vec![false; n*n];
    let mut tries = 0;
    while cls.len() < m {
        tries += 1; if tries > 20000 { return None; }
        let (x,y,z) = (rng.below(n), rng.below(n), rng.below(n));
        if x==y||y==z||x==z { continue; }
        if deg[x]>=4||deg[y]>=4||deg[z]>=4 { continue; }
        let mut v=[x,y,z]; v.sort(); let (a,b,c)=(v[0],v[1],v[2]);
        if used[a*n+b]||used[b*n+c]||used[a*n+c] { continue; }
        used[a*n+b]=true; used[b*n+c]=true; used[a*n+c]=true;
        deg[a]+=1; deg[b]+=1; deg[c]+=1; cls.push([a,b,c]);
    }
    Some(cls)
}

fn stats(n: usize, cls: &[[usize;3]]) -> (usize, f64) {
    let mut deg = vec![0usize; n];
    let mut mult = vec![0usize; n*n];
    for cl in cls { for i in 0..3 { deg[cl[i]] += 1;
        for j in (i+1)..3 { let (a,b)=(cl[i].min(cl[j]), cl[i].max(cl[j])); mult[a*n+b]+=1; } } }
    let vals: Vec<f64> = (0..n).flat_map(|x| ((x+1)..n).map(move |y| (x,y)))
        .map(|(x,y)| mult[x*n+y] as f64).collect();
    let mean = vals.iter().sum::<f64>()/vals.len() as f64;
    let var = vals.iter().map(|v| (v-mean)*(v-mean)).sum::<f64>()/vals.len() as f64;
    (*deg.iter().max().unwrap(), var)
}

fn fano()->Vec<[usize;3]>{vec![[0,1,2],[0,3,4],[0,5,6],[1,3,5],[1,4,6],[2,3,6],[2,4,5]]}
fn ag23()->Vec<[usize;3]>{vec![[0,1,2],[3,4,5],[6,7,8],[0,3,6],[1,4,7],[2,5,8],
                               [0,4,8],[1,5,6],[2,3,7],[0,5,7],[1,3,8],[2,4,6]]}

fn main() {
    println!("faldec v17 - IN-CLASS MINIMALLY-UNSATISFIABLE FAMILY: does one grow? (§310, §318)\n");
    println!("  Window from counting: minimal UNSAT needs m > n; degree four caps m <= 4n/3.");
    println!("  Known in-class minimal instances: Fano (n=7, m=7) and AG(2,3) (n=9, m=12).\n");
    println!("  === baseline: are the known ones actually minimal? ===");
    for (nm, n, cls) in [("Fano", 7usize, fano()), ("AG(2,3)", 9usize, ag23())] {
        let (md, var) = stats(n, &cls);
        println!("  {:<9} n={:>2} m={:>2} maxdeg={} var={:.3}  UNSAT={}  MINIMAL={}",
            nm, n, cls.len(), md, var, !is_sat(n,&cls), is_minimal_unsat(n,&cls));
        std::io::stdout().flush().ok();
    }
    println!("\n  === search: random proper-linear max-degree-4, m in (n, 4n/3] ===");
    println!("   n   m   generated   UNSAT   MINIMAL   example maxdeg / pair-var");
    println!("  --  --   ---------   -----   -------   ------------------------");
    let mut rng = Rng(0x1234_5678_9ABC);
    for n in 7..=15usize {
        let mlo = n + 1;
        let mhi = std::cmp::min((4*n)/3, (n*(n-1))/6);
        if mhi < mlo { println!("  {:>2}  --   window empty ({} > {})", n, mlo, mhi); continue; }
        for m in mlo..=mhi {
            let (mut gen_ct, mut unsat_ct, mut min_ct) = (0usize, 0usize, 0usize);
            let mut example: Option<Vec<[usize;3]>> = None;
            let mut fails = 0;
            while gen_ct < 3000 && fails < 60000 {
                let cls = match gen(n, m, &mut rng) { Some(c)=>c, None=>{fails+=1; continue} };
                gen_ct += 1;
                if is_sat(n, &cls) { continue; }
                unsat_ct += 1;
                if is_minimal_unsat(n, &cls) {
                    min_ct += 1;
                    if example.is_none() { example = Some(cls); }
                }
            }
            let ex = match &example {
                Some(c) => { let (md,var) = stats(n, c); format!("maxdeg {} / var {:.3}", md, var) }
                None => "-".to_string() };
            println!("  {:>2}  {:>2}   {:>9}   {:>5}   {:>7}   {}", n, m, gen_ct, unsat_ct, min_ct, ex);
            std::io::stdout().flush().ok();
        }
    }
    println!("\nReading.  A nonempty MINIMAL column at growing n is the family §310 asked for and the");
    println!("thing axis 6 cannot be tested without.  An empty column at every n in the window, with");
    println!("the window itself nonempty, is evidence the class has no growing minimal family -- which");
    println!("would be a structural fact about the promise class worth proving outright.");
}
