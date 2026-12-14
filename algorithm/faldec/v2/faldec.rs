// faldec v2 - peeling + bounded-degree elimination + dynamic PC refutation.
// Builds on v1 by replacing the degree-2 static linearization refutation phase with dynamic PC.
include!("pcext.rs");
use std::io::{self, Read};

#[derive(Clone)]
struct Instance { n: usize, cl: Vec<Vec<(usize, u8)>> }

impl Instance {
    fn deg(&self) -> Vec<usize> { let mut d = vec![0; self.n]; for c in &self.cl { for &(v, _) in c { d[v] += 1 } } d }
    fn satisfied_by(&self, a: &[u8]) -> bool {
        self.cl.iter().all(|c| { let mut z = false; let mut o = false; for &(v, s) in c { if a[v] ^ s == 0 { z = true } else { o = true } } z && o })
    }
    fn peel_once(&self) -> Option<Instance> {
        let d = self.deg();
        for (i, c) in self.cl.iter().enumerate() {
            if c.iter().any(|&(v, _)| d[v] == 1) {
                let mut cl2 = self.cl.clone(); cl2.swap_remove(i);
                return Some(Instance { n: self.n, cl: cl2 });
            }
        }
        None
    }
    fn peel(mut self) -> Instance { while let Some(s) = self.peel_once() { self = s; } self }
    fn eliminate(&self, v: usize) -> Option<Instance> {
        let d = self.deg()[v]; if d < 2 || d > 3 { return None; }
        let (containing, rest): (Vec<_>, Vec<_>) = self.cl.iter().cloned().partition(|c| c.iter().any(|&(u, _)| u == v));
        let bodies: Vec<Vec<(usize, u8)>> = containing.iter().map(|c| {
            let s = c.iter().find(|&&(u, _)| u == v).unwrap().1;
            c.iter().filter(|&&(u, _)| u != v).map(|&(u, w)| (u, w ^ s)).collect()
        }).collect();
        let mut new_cl: Vec<Vec<(usize, u8)>> = rest;
        for i in 0..bodies.len() { for j in (i + 1)..bodies.len() {
            let mut cl: Vec<(usize, u8)> = bodies[i].iter().cloned().chain(bodies[j].iter().map(|&(u, w)| (u, w ^ 1))).collect();
            cl.sort(); cl.dedup();
            let mut skip = false; let mut k = 1;
            while k < cl.len() { if cl[k].0 == cl[k - 1].0 { skip = true; break; } k += 1; }
            if !skip { new_cl.push(cl); }
        }}
        Some(Instance { n: self.n, cl: new_cl })
    }
    fn pick_low_degree_var(&self) -> Option<usize> {
        let d = self.deg();
        (0..self.n).find(|&v| d[v] == 2).or_else(|| (0..self.n).find(|&v| d[v] == 3))
    }
}

enum Verdict { Sat(Vec<u8>), Unsat, Undecided(Instance) }

fn decide(mut inst: Instance, max_pc_deg: u32) -> Verdict {
    let mut elim_log: Vec<(usize, Vec<Vec<(usize, u8)>>)> = Vec::new();
    loop {
        inst = inst.peel();
        if inst.cl.is_empty() {
            let a = vec![0u8; inst.n];
            return Verdict::Sat(lift(a, elim_log));
        }
        // Dynamic PC check
        if pc_refutes(inst.n, &inst.cl, max_pc_deg) { return Verdict::Unsat; }
        let v = match inst.pick_low_degree_var() { Some(v) => v, None => return Verdict::Undecided(inst) };
        let containing: Vec<Vec<(usize, u8)>> = inst.cl.iter().filter(|c| c.iter().any(|&(u, _)| u == v)).cloned().collect();
        let bodies: Vec<Vec<(usize, u8)>> = containing.iter().map(|c| {
            let s = c.iter().find(|&&(u, _)| u == v).unwrap().1;
            c.iter().filter(|&&(u, _)| u != v).map(|&(u, w)| (u, w ^ s)).collect()
        }).collect();
        elim_log.push((v, bodies));
        inst = match inst.eliminate(v) { Some(r) => r, None => return Verdict::Undecided(inst) };
    }
}

fn lift(mut a: Vec<u8>, elim_log: Vec<(usize, Vec<Vec<(usize, u8)>>)>) -> Vec<u8> {
    for (v, bodies) in elim_log.into_iter().rev() {
        for &b in &[0u8, 1u8] {
            let ok = bodies.iter().all(|body| {
                let mut z = (b == 0); let mut o = (b == 1);
                for &(u, s) in body { let val = a[u] ^ s; if val == 0 { z = true } else { o = true } }
                z && o
            });
            if ok { a[v] = b; break; }
        }
    }
    a
}

fn parse(s: &str) -> Instance {
    let mut it = s.lines(); let first = it.next().unwrap(); let mut p = first.split_whitespace();
    let n: usize = p.next().unwrap().parse().unwrap(); let _m: usize = p.next().unwrap().parse().unwrap();
    let cl: Vec<Vec<(usize, u8)>> = it.map(|ln| ln.split_whitespace().map(|t| {
        let x: i64 = t.parse().unwrap(); (x.unsigned_abs() as usize - 1, if x < 0 { 1u8 } else { 0u8 })
    }).collect()).filter(|c: &Vec<_>| !c.is_empty()).collect();
    Instance { n, cl }
}

fn main() {
    let mut s = String::new(); io::stdin().read_to_string(&mut s).unwrap();
    let inst = parse(&s); let n = inst.n;
    match decide(inst.clone(), 3) {
        Verdict::Sat(a) => {
            assert!(inst.satisfied_by(&a), "lifted witness fails");
            print!("SAT");
            for v in 0..n { print!(" {}", if a[v] == 1 { (v as i64) + 1 } else { -((v as i64) + 1) }); }
            println!();
        }
        Verdict::Unsat => println!("UNSAT"),
        Verdict::Undecided(core) => println!("UNDECIDED {} variables {} clauses", core.n, core.cl.len()),
    }
}
