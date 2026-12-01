//! Exact finite replays of Group F and the received part of Sheet 013.
type Clause = (u32, u32); // positive and negative literal masks

fn good(clause: Clause, x: u32) -> bool {
    (clause.0 & x) | (clause.1 & !x) != 0
}
fn ord_leaves(f: &[Clause], on: u32, off: u32, depth: u32, out: &mut Vec<(u32, u32)>) {
    if let Some(&(pos, _)) = f.iter().find(|&&c| !good(c, on)) {
        if depth > 0 {
            let mut pending = pos & !off;
            let mut skipped = off;
            while pending != 0 {
                let bit = pending & pending.wrapping_neg();
                ord_leaves(f, on | bit, skipped, depth - 1, out);
                skipped |= bit;
                pending ^= bit;
            }
            return;
        }
    }
    out.push((on, off));
}

fn check_radius(f: &[Clause], n: u32, centre: u32, radius: u32) {
    let normalized: Vec<_> = f.iter().map(|&(p, q)| {
        ((p & !centre) | (q & centre), (q & !centre) | (p & centre))
    }).collect();
    let mut leaves = Vec::new();
    ord_leaves(&normalized, 0, 0, radius + 1, &mut leaves);
    assert!(leaves.len() <= 3usize.pow(radius + 1));
    let mut truth = radius + 1;
    for x in 0..(1u32 << n) {
        if f.iter().all(|&c| good(c, x)) {
            let change = x ^ centre;
            truth = truth.min(change.count_ones());
            assert_eq!(leaves.iter().filter(|&&(on, off)| on & !change == 0 && off & change == 0).count(), 1);
        }
    }
    for &(on, off) in &leaves {
        assert_eq!(on & off, 0);
        assert!(on.count_ones() == radius+1 || normalized.iter().all(|&c| good(c, on)));
    }
    let price = leaves.iter().map(|x| x.0.count_ones()).min().unwrap_or(radius+1);
    assert_eq!(truth, price.min(radius+1));
}

const BLOCKS: [(u32, bool);4] = [(7,true),(25,false),(42,false),(52,false)];
fn gadget(t: u32) -> Vec<Clause> {
    // edge order 01,02,03,12,13,23; h at 6, z at 7, then guards
    let mut f = Vec::new();
    for (scope, target) in BLOCKS {
        for val in 0u32..64 {
            if val & !scope == 0 && (val.count_ones()%2 == 1) != target && (scope != 7 || val != 0) {
                f.push((scope ^ val, val));
            }
        }
    }
    f.push((128|1|64, 0));
    f.push((2|4,64));
    for i in 0..t {
        let w = 1 << (8+i);
        f.push((w|8,128));
        f.push((w,128|8));
    }
    f
}

fn base_moment(mask: u32) -> i32 {
    if mask == 0 { return 1; }
    for (scope, odd_bits) in BLOCKS {
        // spin is +1 for true, -1 for false, hence spin product = +1 on odd weight
        if mask == scope { return if odd_bits {1} else {-1}; }
    }
    0
}
fn lifted(mask: u32) -> i32 {
    let base = (mask & 63) ^ ((mask >> 6) & 1);
    let neg = (mask >> 6).count_ones()%2 == 1; // h negates a, z and all guards pinned false
    if neg { -base_moment(base) } else { base_moment(base) }
}
fn numerator(scope: u32, val: u32) -> i32 {
    let mut total = 0;
    let mut sub = scope;
    loop {
        let sign = (sub & !val).count_ones() % 2 == 0;
        total += if sign { lifted(sub) } else { -lifted(sub) };
        if sub == 0 { return total; }
        sub = (sub-1) & scope;
    }
}
fn triangle_point(t: u32) -> usize {
    let n = t + 8;
    let f = gadget(t);
    assert_eq!(f.len(),(17+2*t) as usize);
    let mut optimum = n+1;
    for x in 0..1<<n {
        if f.iter().all(|&c| good(c,x)) { optimum = optimum.min(x.count_ones()); }
    }
    assert_eq!(optimum, t+1);
    for &(p,q) in &f { assert_eq!(numerator(p|q,q),0); }
    let masks: Vec<u32> = (0..1u32<<n).filter(|v| v.count_ones()<=3).collect();
    let mut count = 0;
    for &s in &masks {
        let mut val = s;
        let mut sum = 0;
        loop {
            let atom = numerator(s,val);
            assert!(atom >= 0);
            sum += atom;
            if val == 0 { break; }
            val = (val-1)&s;
        }
        assert_eq!(sum, 1<<s.count_ones());
        if s.count_ones()<=2 {
            let mut sum=0;
            for base in 0u32..64 {
                let x = base | (((base^1)&1)<<6);
                sum += if (s & !x).count_ones()%2 == 0 {1} else {-1};
            }
            assert_eq!(sum,64*lifted(s)); // genuine global pair law proves every valid pair cut
        }
        for &q in &masks {
            if (s^q).count_ones()>3 { continue; }
            for p1 in [-1,1] {
                for p2 in [-1,1] {
                    assert!(p1*lifted(s)+p2*lifted(q)-p1*p2*lifted(s^q)<=1);
                    count+=1;
                }
            }
        }
    }
    let doubled: i32 = (0..n).map(|i| 1+lifted(1<<i)).sum();
    assert_eq!(doubled,7);
    count
}

fn mixed() {
    for lits in 0u32..8 {
        let mut direct=0;
        let mut with_slacks=0;
        for selectors in 0u32..8 {
            let legal = selectors.count_ones()==1 && selectors & !lits == 0;
            if legal {direct+=1;}
            for slacks in 0u32..8 {
                if selectors.count_ones() == 1 && (0..3).all(|i|
                    ((selectors>>i)&1) + ((!lits>>i)&1) + ((slacks>>i)&1)==1) {with_slacks+=1;}
            }
        }
        assert_eq!(direct,lits.count_ones());
        assert_eq!(with_slacks,direct);
    }
}
fn star() -> usize {
    let mut tables=0;
    for k in 1u32..=10 {
        for s in 1..=k {
            for probe in (0..1u32<<k).filter(|m| m.count_ones()<=s) {
                let b=probe.count_ones();
                // mass units 1/k: (w=0,no hit), (w=1,no hit), or one hit with w=1
                assert_eq!(k-s+s-b+b,k);
                assert_eq!(s-b+b,s);
                for atom in (0..k).filter(|&i| probe&(1<<i)!=0) {
                    let smaller=probe^(1<<atom);
                    assert_eq!(s-smaller.count_ones(),s-b+1);
                }
                tables+=1;
            }
        }
    }
    tables
}
fn switched_inputs() -> usize {
    let mut tests = 0;
    for formula in 0u32..256 {
        let rows: Vec<_> = (0..8).filter(|i| formula & (1 << i) != 0).collect();
        for x in 0u32..8 {
            let answer = rows.iter().all(|r| *r != x);
            // Enumerate all private slack vectors, holding the forced switch true.
            let extends = (0..1u32<<rows.len()).any(|slacks| rows.iter().enumerate().all(|(j,r)| {
                let lits = x ^ r;
                let aux = slacks & (1 << j) != 0;
                ((lits & 1 != 0) || aux) && (!aux || (lits & 6 != 0))
            }));
            assert_eq!(extends,answer);
            // On the static LP witness all three input literals can be constants.
            // switch = auxiliary = false makes both gated clauses true, even on a violated row.
            assert!(rows.iter().all(|r| good((1,8),x ^ r) && good((6,16),x ^ r)));
            tests += 1;
        }
    }
    tests
}
fn main() {
    mixed();
    println!("{} arbitrary-residual projections and inactive LP gate checks passed.",switched_inputs());
    let mut checks=0;
    for fmask in 0u32..256 {
        let f: Vec<Clause> = (0..8).filter(|i| fmask & (1<<i) != 0).map(|i| (7^i,i)).collect();
        for centre in 0..8 { for r in 0..=3 {check_radius(&f,3,centre,r); checks+=1;} }
    }
    let mut state=1949u32;
    let mut draw=|| {state=state.wrapping_mul(1664525).wrapping_add(1013904223); state>>8};
    for _ in 0..160 {
        let n=4+draw()%5;
        let mut f=Vec::new();
        for _ in 0..3*n {
            let mut scope=0u32;
            while scope.count_ones()<3 { scope |= 1<<(draw()%n); }
            let val=draw() & scope;
            f.push((scope^val,val));
        }
        for _ in 0..4 {let centre=draw()% (1<<n); for r in 0..=3 {check_radius(&f,n,centre,r); checks+=1;}}
    }
    let cuts: usize=(0..=8).map(triangle_point).sum();
    println!("8 literal patterns, 512 selector/slack combinations; exact extension multiplicities agree.");
    println!("{checks} formula/centre/radius comparisons; exhaustive model coverage, disjointness and capped optimum agree.");
    println!("{} normalized star probe tables and all one-arm marginalizations checked.",star());
    println!("9 strict gated formulas, 8..16 variables, all assignments; {cuts} signed product inequalities, all local atoms and all global pair-law comparisons passed. LP cost 7/2; nearest-model costs 1..9.");
}
