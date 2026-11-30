//! Exact counting of CNF over an affine Boolean space. Packed rows are in
//! reduced echelon form so equal nonempty intersections have identical keys.
use std::collections::BTreeMap;
pub type Clause = [i32; 3];
pub type Equation = (Vec<usize>, bool);
pub fn value(bits: &[bool], lit: i32) -> bool {
    bits[lit.unsigned_abs() as usize - 1] == (lit > 0)
}
pub fn verified(bits: &[bool], cnf: &[Clause], xor: &[Equation]) -> bool {
    cnf.iter().all(|c| c.iter().any(|&l| value(bits, l)))
        && xor
            .iter()
            .all(|(row, b)| row.iter().fold(false, |s, &i| s ^ bits[i]) == *b)
}
fn bit(a: &[u64], i: usize) -> bool {
    a[i / 64] & (1u64 << (i % 64)) != 0
}
fn add(a: &mut [u64], b: &[u64]) {
    for (x, y) in a.iter_mut().zip(b) {
        *x ^= *y;
    }
}

#[derive(Clone, Ord, PartialOrd, Eq, PartialEq, Debug)]
pub struct Flat {
    pub n: usize,
    rows: Vec<(usize, Vec<u64>, bool)>,
}
impl Flat {
    pub fn new(n: usize) -> Self {
        Self { n, rows: vec![] }
    }
    pub fn rank(&self) -> usize {
        self.rows.len()
    }
    pub fn insert(&mut self, vars: &[usize], mut rhs: bool) -> bool {
        let mut row = vec![0; self.n.div_ceil(64)];
        for &i in vars {
            assert!(i < self.n);
            row[i / 64] ^= 1 << (i % 64);
        }
        for (p, r, b) in &self.rows {
            if bit(&row, *p) {
                add(&mut row, r);
                rhs ^= b;
            }
        }
        let Some((w, word)) = row.iter().enumerate().find(|(_, v)| **v != 0) else {
            return !rhs;
        };
        let p = 64 * w + word.trailing_zeros() as usize;
        for (_, r, b) in &mut self.rows {
            if bit(r, p) {
                add(r, &row);
                *b ^= rhs;
            }
        }
        let at = self.rows.partition_point(|(i, _, _)| *i < p);
        self.rows.insert(at, (p, row, rhs));
        true
    }
    pub fn model(&self) -> Vec<bool> {
        let mut x = vec![false; self.n];
        for (p, _, b) in &self.rows {
            x[*p] = *b;
        }
        x
    }
    pub fn moves(&self) -> Vec<Vec<usize>> {
        (0..self.n)
            .filter(|&i| self.rows.binary_search_by_key(&i, |r| r.0).is_err())
            .map(|i| {
                let mut g = vec![i];
                for (p, r, _) in &self.rows {
                    if bit(r, i) {
                        g.push(*p);
                    }
                }
                g
            })
            .collect()
    }
    fn fail(&self, c: &Clause) -> Option<Self> {
        let mut f = self.clone();
        for &l in c {
            if !f.insert(&[l.unsigned_abs() as usize - 1], l < 0) {
                return None;
            }
        }
        Some(f)
    }
}

// A coefficient modulo 2^(n+1). Only its low n+1 bits can affect an answer.
// The actual model count lies in [0,2^n], so its canonical residue is exact.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Word(pub Vec<u64>);
impl Word {
    pub(crate) fn zero(n: usize) -> Self {
        Self(vec![0; (n + 1).div_ceil(64)])
    }
    pub(crate) fn one(n: usize) -> Self {
        let mut a = Self::zero(n);
        a.0[0] = 1;
        a
    }
    pub fn nonzero(&self) -> bool {
        self.0.iter().any(|x| *x != 0)
    }
    pub(crate) fn accum(&mut self, b: &Self, sub: bool, n: usize) {
        let mut carry = sub as u128;
        for (x, y) in self.0.iter_mut().zip(&b.0) {
            let z = *x as u128 + (if sub { !*y } else { *y }) as u128 + carry;
            *x = z as u64;
            carry = z >> 64;
        }
        let tail = (n + 1) % 64;
        if tail != 0 {
            *self.0.last_mut().unwrap() &= (1 << tail) - 1;
        }
    }
    pub(crate) fn shifted(&self, k: usize) -> Self {
        let mut out = Self(vec![0; self.0.len()]);
        for (i, &w) in self.0.iter().enumerate() {
            let at = i + k / 64;
            if at < out.0.len() {
                out.0[at] |= w << (k % 64);
            }
            if k % 64 != 0 && at + 1 < out.0.len() {
                out.0[at + 1] |= w >> (64 - k % 64);
            }
        }
        out
    }
}
pub fn count(base: &Flat, cnf: &[Clause], cap: usize) -> Option<(Word, usize)> {
    if cap == 0 {
        return None;
    }
    let n = base.n;
    let mut pool = BTreeMap::from([(base.clone(), Word::one(n))]);
    let mut peak = 1;
    for c in cnf {
        let mut next = pool.clone();
        for (f, w) in &pool {
            if let Some(hit) = f.fail(c) {
                next.entry(hit)
                    .or_insert_with(|| Word::zero(n))
                    .accum(w, true, n);
            }
        }
        next.retain(|_, w| w.nonzero());
        peak = peak.max(next.len());
        if peak > cap {
            return None;
        }
        pool = next;
    }
    let mut total = Word::zero(n);
    for (f, w) in pool {
        total.accum(&w.shifted(n - f.rank()), false, n);
    }
    Some((total, peak))
}
pub fn counted_witness(base: &Flat, cnf: &[Clause], cap: usize) -> Option<Option<Vec<bool>>> {
    let (total, _) = count(base, cnf, cap)?;
    if !total.nonzero() {
        return Some(None);
    }
    let mut f = base.clone();
    for i in 0..f.n {
        let mut trial = f.clone();
        if trial.insert(&[i], false) && count(&trial, cnf, cap)?.0.nonzero() {
            f = trial
        } else {
            assert!(f.insert(&[i], true));
        }
    }
    Some(Some(f.model()))
}
pub fn xor_block(ids: [usize; 3], rhs: bool) -> Vec<Clause> {
    (0..8u32)
        .filter(|x| (x.count_ones() % 2 != 0) != rhs)
        .map(|x| {
            std::array::from_fn(|k| {
                let v = ids[k] as i32 + 1;
                if x >> k & 1 == 0 {
                    v
                } else {
                    -v
                }
            })
        })
        .collect()
}
/// Extract only parity equations justified by all four original forbidden patterns.
pub fn extract(cnf: &[Clause]) -> (Vec<Equation>, Vec<Clause>) {
    let mut groups = BTreeMap::<[usize; 3], u8>::new();
    fn key(c: &Clause) -> ([usize; 3], u8) {
        let mut v = *c;
        v.sort_by_key(|x| x.unsigned_abs());
        (
            v.map(|x| x.unsigned_abs() as usize - 1),
            v.iter()
                .enumerate()
                .fold(0, |s, (k, &l)| s | (((l < 0) as u8) << k)),
        )
    }
    for c in cnf {
        let (ids, k) = key(c);
        if ids[0] != ids[1] && ids[1] != ids[2] {
            *groups.entry(ids).or_default() |= 1 << k;
        }
    }
    let mut used = BTreeMap::<[usize; 3], u8>::new();
    let mut eqs = vec![];
    for (ids, mask) in groups {
        for rhs in [false, true] {
            let pat = xor_block(ids, rhs)
                .iter()
                .fold(0, |a, c| a | (1 << key(c).1));
            if mask & pat == pat {
                eqs.push((ids.to_vec(), rhs));
                *used.entry(ids).or_default() |= pat;
            }
        }
    }
    let rest = cnf
        .iter()
        .copied()
        .filter(|c| {
            let (ids, k) = key(c);
            used.get(&ids).copied().unwrap_or(0) & (1 << k) == 0
        })
        .collect();
    (eqs, rest)
}

/// Freeze one earlier parent per failure event. The first failed clause is
/// always charged. All volumes below require at most six literal pins.
fn overlap_parents(base: &Flat, cnf: &[Clause]) -> Vec<Option<usize>> {
    cnf.iter()
        .enumerate()
        .map(|(j, c)| {
            let event = base.fail(c)?;
            (0..j)
                .filter_map(|i| event.fail(&cnf[i]).map(|f| (f.rank(), i)))
                .min()
                .map(|(_, i)| i)
        })
        .collect()
}
fn positive_score(base: &Flat, cnf: &[Clause], parents: &[Option<usize>]) -> bool {
    let width = base.n + (usize::BITS - cnf.len().leading_zeros()) as usize + 1;
    let volume = |f: &Flat| Word::one(width).shifted(base.n - f.rank());
    let mut charge = Word::zero(width);
    for (j, c) in cnf.iter().enumerate() {
        if let Some(event) = base.fail(c) {
            charge.accum(&volume(&event), false, width);
            if let Some(overlap) = parents[j].and_then(|i| event.fail(&cnf[i])) {
                charge.accum(&volume(&overlap), true, width);
            }
        }
    }
    charge
        .0
        .iter()
        .rev()
        .cmp(volume(base).0.iter().rev())
        .is_lt()
}
/// A positive lower bound gives a deterministic model by splitting on bits.
pub fn pair_witness(base: &Flat, cnf: &[Clause]) -> Option<Vec<bool>> {
    let parents = overlap_parents(base, cnf);
    if !positive_score(base, cnf, &parents) {
        return None;
    }
    let mut f = base.clone();
    for i in 0..base.n {
        let mut zero = f.clone();
        if zero.insert(&[i], false) && positive_score(&zero, cnf, &parents) {
            f = zero;
        } else {
            assert!(f.insert(&[i], true));
        }
    }
    Some(f.model())
}

/// Multiply model counts in the same n+1 bit ring used by the signed counter.
fn multiply_counts(a: &Word, b: &Word, n: usize) -> Word {
    let mut output = Word::zero(n);
    for (i, &x) in a.0.iter().enumerate() {
        let mut carry = 0u128;
        for (j, y) in b.0.iter().copied().chain(std::iter::repeat(0)).enumerate() {
            if i + j >= output.0.len() {
                break;
            }
            let cell = &mut output.0[i + j];
            let accum = x as u128 * y as u128 + *cell as u128 + carry;
            *cell = accum as u64;
            carry = accum >> 64;
        }
    }
    if (n + 1) % 64 != 0 {
        *output.0.last_mut().unwrap() &= (1u64 << ((n + 1) % 64)) - 1;
    }
    output
}
struct Components(Vec<usize>);
impl Components {
    fn root(&mut self, mut i: usize) -> usize {
        while self.0[i] != i {
            self.0[i] = self.0[self.0[i]];
            i = self.0[i];
        }
        i
    }
    fn join(&mut self, ids: &[usize]) {
        if let Some((&first, rest)) = ids.split_first() {
            let root = self.root(first);
            for &i in rest {
                let r = self.root(i);
                self.0[r] = root;
            }
        }
    }
}
#[derive(Default)]
struct LocalProblem {
    size: usize,
    cnf: Vec<Clause>,
    xor: Vec<Equation>,
}
/// Factor every connected component of the clause / parity incidence relation.
/// A budget limit means unknown. An inconsistent affine subsystem certifies zero.
pub fn component_count(
    n: usize,
    cnf: &[Clause],
    eq: &[Equation],
    cap: usize,
) -> Option<(Word, usize)> {
    let mut cc = Components((0..n).collect());
    for c in cnf {
        cc.join(&c.map(|l| l.unsigned_abs() as usize - 1));
    }
    for (ids, b) in eq {
        if ids.is_empty() && *b {
            return Some((Word::zero(n), 0));
        }
        cc.join(ids);
    }
    let mut groups = BTreeMap::<usize, LocalProblem>::new();
    let mut local = Vec::with_capacity(n);
    for i in 0..n {
        let g = groups.entry(cc.root(i)).or_default();
        local.push(g.size);
        g.size += 1;
    }
    for c in cnf {
        let g = groups
            .get_mut(&cc.root(c[0].unsigned_abs() as usize - 1))
            .unwrap();
        g.cnf
            .push(c.map(|l| l.signum() * (1 + local[l.unsigned_abs() as usize - 1] as i32)));
    }
    for (ids, b) in eq {
        if let Some(&i) = ids.first() {
            let g = groups.get_mut(&cc.root(i)).unwrap();
            g.xor.push((ids.iter().map(|i| local[*i]).collect(), *b));
        }
    }
    let mut result = Word::one(n);
    let mut peak = 0;
    for g in groups.into_values() {
        let mut f = Flat::new(g.size);
        for (ids, b) in g.xor {
            if !f.insert(&ids, b) {
                return Some((Word::zero(n), peak));
            }
        }
        let (part, size) = count(&f, &g.cnf, cap)?;
        if !part.nonzero() {
            return Some((Word::zero(n), peak.max(size)));
        }
        result = multiply_counts(&result, &part, n);
        peak = peak.max(size);
    }
    Some((result, peak))
}

/// Fix a supplied set of separator variables. At each leaf simplify all
/// original constraints and factor the remaining incidence components.
pub fn separator_count(
    n: usize,
    cnf: &[Clause],
    eq: &[Equation],
    separator: &[usize],
    cap: usize,
) -> Option<Word> {
    let mut pins = vec![None; n];
    fn visit(
        pins: &mut [Option<bool>],
        remaining: &[usize],
        cnf: &[Clause],
        eq: &[Equation],
        cap: usize,
    ) -> Option<Word> {
        let n = pins.len();
        if let Some((&i, rest)) = remaining.split_first() {
            assert!(
                i < n && pins[i].is_none(),
                "distinct separator coordinates required"
            );
            pins[i] = Some(false);
            let mut total = visit(pins, rest, cnf, eq, cap)?;
            pins[i] = Some(true);
            let right = visit(pins, rest, cnf, eq, cap)?;
            pins[i] = None;
            total.accum(&right, false, n);
            return Some(total);
        }
        let mut residual = Vec::new();
        for c in cnf {
            if c.iter()
                .any(|l| pins[l.unsigned_abs() as usize - 1] == Some(*l > 0))
            {
                continue;
            }
            let live: Vec<_> = c
                .iter()
                .copied()
                .filter(|l| pins[l.unsigned_abs() as usize - 1].is_none())
                .collect();
            if live.is_empty() {
                return Some(Word::zero(n));
            }
            residual.push(std::array::from_fn(|j| live[j.min(live.len() - 1)]));
        }
        let mut linear: Vec<Equation> = pins
            .iter()
            .enumerate()
            .filter_map(|(i, p)| p.map(|b| (vec![i], b)))
            .collect();
        for (ids, rhs) in eq {
            let mut rhs = *rhs;
            let mut free = vec![];
            for &i in ids {
                match pins[i] {
                    Some(b) => rhs ^= b,
                    None => free.push(i),
                }
            }
            linear.push((free, rhs));
        }
        Some(component_count(n, &residual, &linear, cap)?.0)
    }
    visit(&mut pins, separator, cnf, eq, cap)
}
