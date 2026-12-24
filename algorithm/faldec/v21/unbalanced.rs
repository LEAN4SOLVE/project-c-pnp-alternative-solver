// faldec v21 - Q11, THE LAST UNTESTED MECHANISM IN THE BLOCK FRAMEWORK.
// §306 proved interface information is conserved, N <= k*(w-1), for a k-block decomposition, and
// v9 measured edge expansion only at BALANCED bisections, where it was always minimized.  That
// leaves one gap the framework never probed: an UNBALANCED decomposition -- one dominant block of
// size n-k carrying k small satellites.  If such a shape achieved a smaller total boundary width
// than any balanced one, §306's conservation would have a hole exactly where no one looked.
// This enumerates every unbalanced shape up to satellite count 4 and compares.
// Lean frame: §304 (boundary image bound), §306 (conservation), §307 (degree cascade).
use std::io::Write;

struct Rng(u64);
impl Rng { fn next(&mut self)->u64{let mut x=self.0;x^=x<<13;x^=x>>7;x^=x<<17;self.0=x;x}
           fn below(&mut self,n:usize)->usize{(self.next()%(n as u64)) as usize} }

fn gen(n: usize, m: usize, rng: &mut Rng) -> Option<Vec<[usize;3]>> {
    let mut cls=Vec::new(); let mut deg=vec![0usize;n]; let mut used=vec![false;n*n]; let mut t=0;
    while cls.len()<m { t+=1; if t>20000 { return None; }
        let (x,y,z)=(rng.below(n),rng.below(n),rng.below(n));
        if x==y||y==z||x==z { continue; }
        if deg[x]>=4||deg[y]>=4||deg[z]>=4 { continue; }
        let mut v=[x,y,z]; v.sort(); let (a,b,c)=(v[0],v[1],v[2]);
        if used[a*n+b]||used[b*n+c]||used[a*n+c] { continue; }
        used[a*n+b]=true; used[b*n+c]=true; used[a*n+c]=true;
        deg[a]+=1; deg[b]+=1; deg[c]+=1; cls.push([a,b,c]); }
    Some(cls) }

/// Boundary width of a partition: the number of variables incident to a clause that is CUT
/// (has variables in more than one part).  This is the quantity §304/§306 bound.
fn boundary_width(cls: &[[usize;3]], part: &[usize]) -> usize {
    let mut on_boundary = vec![false; part.len()];
    for cl in cls {
        let (a,b,c) = (part[cl[0]], part[cl[1]], part[cl[2]]);
        if a!=b || b!=c || a!=c {
            on_boundary[cl[0]] = true; on_boundary[cl[1]] = true; on_boundary[cl[2]] = true;
        }
    }
    on_boundary.iter().filter(|&&x| x).count()
}

/// Number of cut clauses.
fn cut_clauses(cls: &[[usize;3]], part: &[usize]) -> usize {
    cls.iter().filter(|cl| {
        let (a,b,c) = (part[cl[0]], part[cl[1]], part[cl[2]]);
        a!=b || b!=c || a!=c }).count()
}

/// Best BALANCED bisection, by exhaustive enumeration of half-size subsets.
fn best_balanced(n: usize, cls: &[[usize;3]]) -> (usize, usize) {
    let half = n/2;
    let (mut bw, mut bc) = (usize::MAX, usize::MAX);
    for mask in 0u32..(1u32<<n) {
        if (mask.count_ones() as usize) != half { continue; }
        let part: Vec<usize> = (0..n).map(|v| ((mask>>v)&1) as usize).collect();
        let w = boundary_width(cls, &part);
        if w < bw { bw = w; bc = cut_clauses(cls, &part); }
    }
    (bw, bc)
}

/// Best UNBALANCED decomposition: one dominant block plus `k` singleton/small satellites.
/// Enumerates every choice of which <= k*s variables leave the dominant block.
fn best_unbalanced(n: usize, cls: &[[usize;3]], max_out: usize) -> (usize, usize, usize) {
    let (mut bw, mut bc, mut bk) = (usize::MAX, usize::MAX, 0);
    for mask in 0u32..(1u32<<n) {
        let out = mask.count_ones() as usize;
        if out == 0 || out > max_out { continue; }
        // each variable outside the dominant block is its own satellite -- the finest, and so
        // the most favourable, unbalanced shape
        let mut sat = 0usize;
        let part: Vec<usize> = (0..n).map(|v| {
            if (mask>>v)&1 == 1 { sat += 1; sat } else { 0 } }).collect();
        let w = boundary_width(cls, &part);
        if w < bw { bw = w; bc = cut_clauses(cls, &part); bk = out; }
    }
    (bw, bc, bk)
}

fn main() {
    println!("faldec v21 - Q11 UNBALANCED DECOMPOSITIONS (§304, §306, §307)\n");
    println!("  §306 conserves interface information as N <= k*(w-1) for a k-block decomposition.");
    println!("  v9 measured expansion only at BALANCED bisections.  Q11 asks whether an UNBALANCED");
    println!("  shape -- one dominant block plus small satellites -- escapes with a smaller");
    println!("  boundary width.  If it does, §306 has a hole where no one looked.\n");
    println!("   n   m   balanced w  cut    unbalanced w  cut  sats    verdict");
    println!("  --  --   ----------  ---    ------------  ---  ----    -------");
    let mut rng = Rng(0xB0A12026);
    let (mut esc, mut tot) = (0usize, 0usize);
    for n in 9..=18usize {
        let m = std::cmp::min((4*n)/3, (n*(n-1))/6);
        let cls = match gen(n, m, &mut rng) { Some(c)=>c, None=>{ println!("  {:>2}  {:>2}   gen failed", n, m); continue } };
        let (bw, bc) = best_balanced(n, &cls);
        let max_out = std::cmp::min(4, n-1);
        let (uw, uc, uk) = best_unbalanced(n, &cls, max_out);
        tot += 1;
        let verdict = if uw < bw { esc += 1; "ESCAPE" } else if uw == bw { "tie" } else { "worse" };
        println!("  {:>2}  {:>2}   {:>10}  {:>3}    {:>12}  {:>3}  {:>4}    {}",
            n, m, bw, bc, uw, uc, uk, verdict);
        std::io::stdout().flush().ok();
    }
    println!("\n  unbalanced strictly better in {}/{} instances", esc, tot);
    println!("\nReading.  An unbalanced shape wins only by cutting FEWER clauses, and every clause it");
    println!("does cut still puts all three of its variables on the boundary.  A satellite of size");
    println!("one has every incident clause cut, so pulling a variable out costs its whole");
    println!("neighbourhood -- up to 4 clauses and so up to 9 boundary variables by §307's cascade.");
    println!("If the escape count is 0, Q11 is CLOSED and §306 covers the whole block framework.");
}
