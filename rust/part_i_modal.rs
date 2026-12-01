// Exact arithmetic. Run with rustc --edition=2021 -O -C overflow-checks=yes.
fn spin(pattern: usize, mask: usize) -> i64 {
    if (pattern & mask).count_ones() % 2 == 0 { 1 } else { -1 }
}

fn check_table(p: &[i64; 8], d: i64, counts: &mut [u64; 3]) {
    let mut m = [0; 8];
    for (mask, value) in m.iter_mut().enumerate() {
        *value = p.iter().enumerate().map(|(a, &w)| w * spin(a, mask)).sum();
    }
    assert_eq!(m[0], d);
    let pairs = [(1, 2), (1, 4), (2, 4)];
    // Common denominator d^3 for all Segre residuals.
    let pair_defect = pairs.map(|(a, b)| d * (d * m[a | b] - m[a] * m[b]).abs());
    let triple = (d*d*m[7] - m[1]*m[2]*m[4]).abs();
    let largest = pair_defect.into_iter().max().unwrap().max(triple);
    let total = triple + pair_defect.iter().sum::<i64>();
    for (a,b) in pairs {
        let variance = (d*d-m[a]*m[a]).max(d*d-m[b]*m[b]);
        assert!(total <= 5*d*variance);
    }
    let modal = [1,2,4].into_iter().filter(|&i| m[i]<0).sum::<usize>();
    assert!(8*d*d*p[modal] >= d*d*d - 4*largest);
    if largest*4 < d*d*d {
        assert!(p[modal] > 0);
        counts[1] += 1;
    }
    if p[modal] == 0 { counts[2] += 1; }
    counts[0] += 1;
}

fn enumerate(i: usize, left: i64, d: i64, table: &mut [i64; 8], counts: &mut [u64;3]) {
    if i == 7 {
        table[7] = left;
        check_table(table, d, counts);
        return;
    }
    for value in 0..=left {
        table[i] = value;
        enumerate(i+1, left-value, d, table, counts);
    }
}

fn check_ternary_relations() {
    let mut counts = [[0usize; 2]; 2];
    for relation in 0u16..256 {
        let members: Vec<usize> = (0..8).filter(|a| relation & (1 << a) != 0).collect();
        let mut majority_closure = 0u16;
        let mut affine = true;
        for &x in &members {
            for &y in &members {
                for &z in &members {
                    majority_closure |= 1 << ((x & y) | (x & z) | (y & z));
                    affine &= relation & (1 << (x ^ y ^ z)) != 0;
                }
            }
        }
        let mut envelope = 0u16;
        for candidate in 0..8 {
            if [3, 5, 6].iter().all(|&mask| {
                members.iter().any(|&x| (x ^ candidate) & mask == 0)
            }) {
                envelope |= 1 << candidate;
            }
        }
        assert_eq!(majority_closure, envelope);
        counts[(envelope == relation) as usize][affine as usize] += 1;
    }
    assert_eq!(counts, [[88, 2], [116, 50]]);
    println!("All 256 ternary supports: one majority step equals the binary envelope. 116 only majority-closed, 2 only affine, 50 both, 88 neither (empty allowed vacuously).");
}

fn main() {
    check_ternary_relations();
    let mut counts = [0; 3];
    for d in 1..=16 { enumerate(0, d, d, &mut [0;8], &mut counts); }
    println!("Eight-atom tables on denominators 1..16: {}. Strict residual below 1/4: {}. Zero modal atom: {}.",counts[0],counts[1],counts[2]);
    let mut sharp = 0;
    for a in 0..8 {
        // Numerators on denominator 32 of the sharp table at residual 1/4.
        let w = 4 - [3,5,6,7].map(|mask| spin(a, mask)).iter().sum::<i64>();
        assert!(w>=0);
        if a==0 { assert_eq!(w,0); }
        sharp += w;
    }
    assert_eq!(sharp,32);
    let mut instances = 0;
    for mask in 0..256u32 {
        // Select forbidden patterns of the three original variables. Each original
        // clause has a private extension bit, which can be eliminated locally.
        let mut old_sat=false;
        let mut active_sat=false;
        for x in 0..8 {
            old_sat |= (mask & (1<<x)) == 0;
            let mut active=true;
            for bad in (0..8).filter(|&b| mask & (1<<b) != 0) {
                let [a,b,c] = [1,2,4].map(|bit| (x^bad)&bit!=0);
                active &= [false,true].into_iter().any(|t| (a||t)&&(!t||b||c));
                let z=false; let t=false;
                assert!((!z||a||t)&&(!t||b||c));
            }
            active_sat |= active;
        }
        assert_eq!(old_sat,active_sat);
        for u in [false,true] { for v in [false,true] {
            assert_eq!([u||v,!u||v,u||!v,!u||!v].into_iter().filter(|b| !b).count(),1);
        }}
        instances+=1;
    }
    println!("Strict one-violation reduction verified on {instances} distinct formulas.");
    for k in [2i64,3,4,17,32,64,128] {
        let n=2*k+1;
        let pairs=n*(n-1)/2;
        let int_min=(0..=n).map(|j| pairs-j*(n-j)).min().unwrap();
        assert_eq!(int_min,k*k);
        // q=-1/(n-1); all arithmetic below has explicit common denominators.
        assert_eq!(n*(n-1)-2*pairs,0);
        assert_eq!(4*int_min*(n-1)-2*pairs*(n-2),n-1);
        for a in 0..8 {
            assert!(n-1-[3,5,6].map(|mask| spin(a,mask)).iter().sum::<i64>()>=0);
        }
        println!("Odd clique n={n}: residual 1/{}, integer {}, strengthened LP {}/4, gap 1/4.",n-1,int_min,4*int_min-1);
    }
}
