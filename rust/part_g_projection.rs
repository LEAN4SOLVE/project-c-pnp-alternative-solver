//! Exact checks of boundary projection for mixed parity and ordinary clauses.
#[derive(Clone)]
struct Components(Vec<usize>);
impl Components {
    fn root(&mut self, i: usize) -> usize {
        if self.0[i] != i { self.0[i] = self.root(self.0[i]); }
        self.0[i]
    }
    fn join(&mut self, i: usize, j: usize) {
        let (a, b) = (self.root(i), self.root(j));
        self.0[a] = b;
    }
}

struct Random(u64);
impl Random {
    fn next(&mut self, bound: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % bound as u64) as usize
    }
}

fn incidence(edges: &[(usize, usize)], x: usize) -> usize {
    let mut q = 0;
    for (i, &(a, b)) in edges.iter().enumerate() {
        if x >> i & 1 != 0 { q ^= (1 << a) ^ (1 << b); }
    }
    q
}

fn check(n: usize, edges: &[(usize, usize)], boundary_size: usize, rng: &mut Random) -> usize {
    // Boundary edges are first. The remaining edges can be eliminated in either order.
    let e = edges.len();
    let size = 1 << boundary_size;
    let mut truth = vec![0u32; (1 << n) * size];
    for x in 0..(1 << e) {
        truth[incidence(edges, x) * size + (x & (size - 1))] += 1;
    }
    let mut components = Components((0..n).collect());
    for &(a, b) in &edges[boundary_size..] { components.join(a, b); }
    let indices: Vec<_> = (0..n).map(|i| components.root(i)).collect();
    let c = (0..n).filter(|&i| indices[i] == i).count();
    let extensions = 1u32 << (e - boundary_size + c - n);
    let ordinary = if boundary_size == 0 { vec![] } else {
        (0..3).map(|_| std::array::from_fn::<_, 3, _>(|_| (rng.next(boundary_size),rng.next(2)))).collect()
    };
    for q in 0..(1 << n) {
        let mut projected = 0;
        let mut raw = 0;
        for y in 0..size {
            let residual = q ^ incidence(&edges[..boundary_size], y);
            let folded = indices.iter().enumerate().fold(0usize, |s, (i, &c)| s ^ ((residual >> i & 1) << c));
            let count = if folded == 0 { extensions } else { 0 };
            assert_eq!(count, truth[q * size + y]);
            if ordinary.iter().all(|cl| cl.iter().any(|&(i, b)| y >> i & 1 == b)) {
                projected += count;
                raw += truth[q * size + y];
            }
        }
        assert_eq!(projected, raw);
    }
    (1 << n) * size
}

fn main() {
    let mut rng = Random(0xc8fe441);
    let mut cells = 0;
    for _ in 0..1200 {
        let n = 1 + rng.next(7);
        let e = rng.next(13);
        let edges: Vec<_> = (0..e).map(|_| (rng.next(n), rng.next(n))).collect();
        let b = rng.next(1 + e.min(7));
        cells += check(n, &edges, b, &mut rng);
    }
    println!("1200 multigraph interfaces, {cells} charge/boundary cells; all counts and ordinary-clause restrictions agree with enumeration");
    for m in 1u32..=60 {
        let (mut equal, mut unequal) = (1u128, 0u128);
        for _ in 0..m {
            (equal, unequal) = (3*equal + unequal, equal + 3*unequal);
        }
        let (bulk, bias) = (4u128.pow(m), 2u128.pow(m));
        assert_eq!((2*equal, 2*unequal), (bulk+bias, bulk-bias));
    }
    println!("60 cyclic AND systems × two charges: independent two-state dynamic program agrees with the Walsh count");
}
