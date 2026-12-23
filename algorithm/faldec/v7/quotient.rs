// faldec v7 - the CORRECTED block-state quotient, replacing the ASI's unsound Phase 2.
// Lean frame: Fable §299.  The ASI's rule "delete every crossing clause between strong blocks" is
// false (counterexample: B={x}, x=y=z=0, u=v=1 -- flipping B repairs NAE(x,y,z) and breaks NAE(x,u,v)).
// The correct object assigns each block a flip bit and classifies every clause:
//   one block   -> invariant, discard
//   two blocks  -> tautology (if the same-block pair already disagrees) or an XOR equation
//   three blocks-> residual signed NAE on three flip bits
// One- and two-block crossings therefore reduce to parity union-find; the residue is exactly the
// three-block crossing hypergraph, which nothing here removes.
use std::collections::HashMap;

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Kind { Invariant, Tautology, Xor, Residual }

pub struct Dsu { p: Vec<usize>, r: Vec<u8> } // union-find with parity to the root
pub struct Par { pub dsu: Dsu, pub par: Vec<u8> }

impl Par {
    pub fn new(n: usize) -> Self { Par { dsu: Dsu { p: (0..n).collect(), r: vec![0; n] }, par: vec![0; n] } }
    /// find with path compression, returning (root, parity from x to root)
    pub fn find(&mut self, x: usize) -> (usize, u8) {
        if self.dsu.p[x] == x { return (x, 0); }
        let (r, pr) = self.find(self.dsu.p[x]);
        self.dsu.p[x] = r;
        self.par[x] ^= pr;
        (r, self.par[x])
    }
    /// assert parity(x) ^ parity(y) == d.  Returns false on contradiction.
    pub fn union(&mut self, x: usize, y: usize, d: u8) -> bool {
        let (rx, px) = self.find(x);
        let (ry, py) = self.find(y);
        if rx == ry { return (px ^ py) == d; }
        let (rx, ry, flip) = if self.dsu.r[rx] < self.dsu.r[ry] { (ry, rx, true) } else { (rx, ry, false) };
        self.dsu.p[ry] = rx;
        self.par[ry] = if flip { px ^ py ^ d } else { px ^ py ^ d };
        if self.dsu.r[rx] == self.dsu.r[ry] { self.dsu.r[rx] += 1; }
        true
    }
}

/// Classify one clause under the block map and base assignment.
pub fn classify(blk: &[usize], a: &[bool], c: [usize; 3]) -> Kind {
    let (b0, b1, b2) = (blk[c[0]], blk[c[1]], blk[c[2]]);
    if b0 == b1 && b1 == b2 { return Kind::Invariant; }
    if b0 == b1 || b1 == b2 || b0 == b2 {
        // identify the repeated pair
        let (i, j, _k) = if b0 == b1 { (0usize, 1usize, 2usize) }
                         else if b1 == b2 { (1, 2, 0) } else { (0, 2, 1) };
        return if a[c[i]] != a[c[j]] { Kind::Tautology } else { Kind::Xor };
    }
    Kind::Residual
}

/// Build the quotient: returns (counts by kind, parity-consistent, residual three-block clauses).
pub fn quotient(blk: &[usize], a: &[bool], clauses: &[[usize; 3]])
    -> ([usize; 4], bool, Vec<[usize; 3]>) {
    let nb = blk.iter().copied().max().map(|m| m + 1).unwrap_or(0);
    let mut par = Par::new(nb);
    let mut counts = [0usize; 4];
    let mut residual = Vec::new();
    let mut ok = true;
    for &c in clauses {
        match classify(blk, a, c) {
            Kind::Invariant => counts[0] += 1,
            Kind::Tautology => counts[1] += 1,
            Kind::Xor => {
                counts[2] += 1;
                // same-block pair (i,j), outside index k; equation z(B_pair) ^ z(B_k) != a_i ^ a_k
                let (i, k) = if blk[c[0]] == blk[c[1]] { (0usize, 2usize) }
                             else if blk[c[1]] == blk[c[2]] { (1, 0) } else { (0, 1) };
                let d = 1u8 ^ ((a[c[i]] as u8) ^ (a[c[k]] as u8));
                if !par.union(blk[c[i]], blk[c[k]], d) { ok = false; }
            }
            Kind::Residual => { counts[3] += 1; residual.push(c); }
        }
    }
    (counts, ok, residual)
}

fn nae(x: bool, y: bool, z: bool) -> bool { !(x == y && y == z) }

fn main() {
    println!("faldec v7 - corrected block-state quotient (replaces the ASI's unsound Phase 2)\n");
    // 1. The refutation itself, executed.
    let (x, y, z, u, v) = (false, false, false, true, true);
    println!("ASI Phase 2 counterexample, B = {{x}}:");
    println!("  before flip: NAE(x,y,z)={}  NAE(x,u,v)={}", nae(x, y, z), nae(x, u, v));
    println!("  after  flip: NAE(x,y,z)={}  NAE(x,u,v)={}", nae(!x, y, z), nae(!x, u, v));
    println!("  => deleting all crossing clauses is UNSOUND\n");
    // 2. The quotient on Fano with a 3-block split.
    let fano: Vec<[usize; 3]> = vec![[0,1,2],[0,3,4],[0,5,6],[1,3,5],[1,4,6],[2,3,6],[2,4,5]];
    for (name, blk) in [
        ("all one block      ", vec![0usize,0,0,0,0,0,0]),
        ("two blocks {0,1,2}|rest", vec![0usize,0,0,1,1,1,1]),
        ("three blocks       ", vec![0usize,0,1,1,2,2,2]),
        ("seven singletons   ", vec![0usize,1,2,3,4,5,6]),
    ] {
        let a = vec![false; 7];
        let (counts, ok, res) = quotient(&blk, &a, &fano);
        println!("{}  invariant {:>2}  tautology {:>2}  xor {:>2}  residual {:>2}  parity-consistent {}  (residue {} clauses)",
            name, counts[0], counts[1], counts[2], counts[3], ok, res.len());
    }
    println!("\nReading: the one- and two-block parts are discharged by parity union-find in near-linear");
    println!("time.  Everything hard is in the `residual` column - the three-block crossing hypergraph.");
}
