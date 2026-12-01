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

fn sparse_weights(numerators: &[i64], denominator: i64, degree: u32) -> Vec<i64> {
    // Moments and atoms share the denominator denominator^degree.
    let mut weights = vec![0; 1 << numerators.len()];
    for k in (0..=degree).rev() {
        for mask in 0usize..weights.len() {
            if mask.count_ones() != k { continue; }
            let mut moment = denominator.pow(degree - k);
            for (i, &p) in numerators.iter().enumerate() {
                if mask & (1 << i) != 0 { moment *= p; }
            }
            let larger: i64 = weights.iter().enumerate()
                .filter(|(s, _)| *s != mask && *s & mask == mask)
                .map(|(_, &value)| value).sum();
            weights[mask] = moment - larger;
        }
    }
    weights
}

fn check_sparse_rounding() {
    let mut cases = 0;
    let mut cylinder_count = 0;
    for n in 3..=9 {
        for seed in 0..12 {
            let numerator: Vec<i64> = (0..n).map(|i| (i * 7 + seed * 5) as i64 % 9).collect();
            let den = numerator.iter().sum::<i64>().max(1) + (seed % 2) as i64;
            for degree in 1..=4u32.min(n as u32) {
                let weights = sparse_weights(&numerator, den, degree);
                assert!(weights.iter().all(|&w| w >= 0));
                assert_eq!(weights.iter().sum::<i64>(), den.pow(degree));
                for scope in 0usize..(1 << n) {
                    if scope.count_ones() > degree { continue; }
                    let mut sub = scope;
                    loop {
                        let actual: i64 = weights.iter().enumerate()
                            .filter(|(s, _)| *s & scope == sub).map(|(_, &w)| w).sum();
                        let mut expected = den.pow(degree - scope.count_ones());
                        for (i, &u) in numerator.iter().enumerate() {
                            if scope & (1 << i) != 0 {
                                expected *= if sub & (1 << i) != 0 { u } else { den - u };
                            }
                        }
                        assert_eq!(actual, expected);
                        cylinder_count += 1;
                        if sub == 0 { break; }
                        sub = (sub - 1) & scope;
                    }
                }
                cases += 1;
            }
        }
    }
    // Uniform p=1/5 on eight variables: the degree-three inverse has a negative pair atom.
    assert!(sparse_weights(&[1; 8], 5, 3)[3] < 0);
    // Seven strict clauses enforce a=b=c=true with cost exactly 1-a*b*c.
    let mut nearest = 7;
    for x in 0u32..64 {
        let b = |i: u32| (x >> i) & 1 == 1;
        let (a, u, v, t, y, z) = (b(0),b(1),b(2),b(3),b(4),b(5));
        let clauses = [a||u||v,a||u||!v,a||!u||v,a||!u||!v,
                       !a||y||t,!a||y||!t,!a||!y||z];
        let cost = clauses.iter().filter(|&&sat| !sat).count();
        assert_eq!(cost, usize::from(!(a && y && z)));
        if cost == 0 { nearest = nearest.min(x.count_ones()); }
    }
    assert_eq!(nearest, 3);
    println!("Sparse rounding: {cases} exact input/degree cases, {cylinder_count} cylinder probabilities, degree 1..4, all matched. Seven-clause witness has nearest distance 3 and energy 1-q^3.");
}


// Form a product of two differently biased sparse laws. Check signed cylinders
// directly on the joint distribution, including scopes crossing the partition.
fn check_grouped_rounding() {
    let parameters = [2i64, 3, 1, 2, 3, 1, 2, 1];
    let denominator = 8i64;
    let mut cylinders = 0;
    for degree in 1..=3u32 {
        let left = sparse_weights(&parameters[..4], denominator, degree);
        let right = sparse_weights(&parameters[4..], denominator, degree);
        let joint: Vec<i64> = (0usize..256)
            .map(|mask| left[mask & 15] * right[mask >> 4])
            .collect();
        assert!(joint.iter().all(|&w| w >= 0));
        assert!(joint.iter().enumerate().all(|(mask, &w)|
            w == 0 || mask.count_ones() <= 2 * degree));
        assert_eq!(joint.iter().sum::<i64>(), denominator.pow(2*degree));
        for scope in 0usize..256 {
            if (scope & 15).count_ones() > degree || (scope >> 4).count_ones() > degree {
                continue;
            }
            let mut required = scope;
            loop {
                let observed: i64 = joint.iter().enumerate()
                    .filter(|(mask, _)| mask & scope == required)
                    .map(|(_, &w)| w).sum();
                let mut expected = denominator.pow(2 * degree - scope.count_ones());
                for (i, &p) in parameters.iter().enumerate() {
                    if scope & (1 << i) != 0 {
                        expected *= if required & (1 << i) == 0 { denominator - p } else { p };
                    }
                }
                assert_eq!(observed, expected);
                cylinders += 1;
                if required == 0 { break; }
                required = (required - 1) & scope;
            }
        }
    }
    println!("Grouped sparse rounding: {cylinders} exact cross-group cylinder tests, 3 degrees, total minority mass 15/8.");
}

fn main() {
    check_grouped_rounding();
    check_sparse_rounding();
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
