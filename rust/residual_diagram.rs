//! Ordered decision diagrams with an explicit layer-by-layer restriction certificate.
#[allow(dead_code)]
#[path = "sheet008_affine.rs"]
mod affine;
use self::affine::{Flat, Word};
use std::collections::{BTreeMap, HashMap};
use std::fmt::Write;

type Lit = (usize, bool);
type Parity = (Vec<usize>, bool);

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct Formula {
    pub clauses: Vec<Vec<Lit>>,
    pub parity: Vec<Parity>,
}

fn unique<T: Ord>(mut entries: Vec<T>) -> Vec<T> {
    entries.sort_unstable();
    entries.dedup();
    entries
}

impl Formula {
    pub fn new(clauses: Vec<Vec<Lit>>, parity: Vec<Parity>) -> Self {
        let parity = parity
            .into_iter()
            .map(|(mut vars, rhs)| {
                vars.sort_unstable();
                let vars = vars
                    .chunk_by(|a, b| a == b)
                    .filter(|g| g.len() % 2 == 1)
                    .map(|g| g[0])
                    .collect();
                (vars, rhs)
            })
            .collect();
        Self {
            clauses: unique(clauses.into_iter().map(unique).collect()),
            parity: unique(parity),
        }
    }
    pub fn test(&self, a: &[bool]) -> bool {
        self.clauses
            .iter()
            .all(|c| c.iter().any(|&(i, v)| a[i] == v))
            && self
                .parity
                .iter()
                .all(|(s, b)| s.iter().fold(false, |v, i| v ^ a[*i]) == *b)
    }
    fn terminal(&self) -> Option<usize> {
        if self.clauses.iter().any(Vec::is_empty)
            || self.parity.iter().any(|(s, b)| s.is_empty() && *b)
        {
            return Some(0);
        }
        if self.clauses.is_empty() && self.parity.iter().all(|(s, b)| s.is_empty() && !*b) {
            return Some(1);
        }
        None
    }
    fn restrict(&self, i: usize, value: bool) -> Self {
        let clauses = self
            .clauses
            .iter()
            .filter(|c| !c.contains(&(i, value)))
            .map(|c| c.iter().copied().filter(|l| l.0 != i).collect())
            .collect();
        let parity = self
            .parity
            .iter()
            .map(|(s, b)| {
                (
                    s.iter().copied().filter(|v| *v != i).collect(),
                    *b ^ (value && s.binary_search(&i).is_ok()),
                )
            })
            .collect();
        Self {
            clauses: unique(clauses),
            parity: unique(parity),
        }
    }
    fn lean(&self) -> String {
        fn set(e: Vec<String>) -> String {
            if e.is_empty() {
                "∅".into()
            } else {
                format!("{{{}}}", e.join(","))
            }
        }
        let cs = set(self
            .clauses
            .iter()
            .map(|c| set(c.iter().map(|(i, b)| format!("({i},{b})")).collect()))
            .collect());
        let xs = set(self
            .parity
            .iter()
            .map(|(s, b)| {
                format!(
                    "({},{})",
                    set(s.iter().map(usize::to_string).collect()),
                    u8::from(*b)
                )
            })
            .collect());
        format!("⟨{cs},{xs}⟩")
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Ord, PartialOrd)]
pub enum Node {
    Leaf(bool),
    Test { var: usize, low: usize, high: usize },
}
#[derive(Clone)]
struct State {
    f: Formula,
    id: usize,
    low: usize,
    high: usize,
}
impl State {
    fn new(f: Formula) -> Self {
        Self {
            f,
            id: 0,
            low: 0,
            high: 0,
        }
    }
}

pub struct Diagram {
    pub order: Vec<usize>,
    pub nodes: Vec<Node>,
    levels: Vec<Vec<State>>,
    pub peak: usize,
    pub edges: usize,
}
impl Diagram {
    /// The cap bounds distinct syntactic residuals at any layer before minimization.
    pub fn compile(f: Formula, order: Vec<usize>, cap: usize) -> Option<Self> {
        let n = order.len();
        assert_eq!(unique(order.clone()), (0..n).collect::<Vec<_>>());
        assert!(
            f.clauses.iter().flatten().all(|(i, _)| *i < n)
                && f.parity.iter().all(|(s, _)| s.iter().all(|i| *i < n))
        );
        if cap == 0 {
            return None;
        }
        let mut levels = vec![vec![State::new(f)]];
        let mut peak = 1;
        let mut edges = 0;
        for &i in &order {
            let mut ids = BTreeMap::new();
            let mut next = Vec::new();
            for state in levels.last_mut().unwrap() {
                if state.f.terminal().is_some() {
                    continue;
                }
                for value in [false, true] {
                    let child = state.f.restrict(i, value);
                    let index = *ids.entry(child.clone()).or_insert_with(|| {
                        next.push(State::new(child));
                        next.len() - 1
                    });
                    if next.len() > cap {
                        return None;
                    }
                    if value {
                        state.high = index
                    } else {
                        state.low = index
                    }
                    edges += 1;
                }
            }
            peak = peak.max(next.len());
            levels.push(next);
        }
        let mut nodes = vec![Node::Leaf(false), Node::Leaf(true)];
        let mut intern = BTreeMap::new();
        for level in (0..levels.len()).rev() {
            let (before, after) = levels.split_at_mut(level + 1);
            for state in &mut before[level] {
                state.id = if let Some(id) = state.f.terminal() {
                    id
                } else {
                    let low = after[0][state.low].id;
                    let high = after[0][state.high].id;
                    if low == high {
                        low
                    } else {
                        let node = Node::Test {
                            var: order[level],
                            low,
                            high,
                        };
                        *intern.entry(node).or_insert_with(|| {
                            nodes.push(node);
                            nodes.len() - 1
                        })
                    }
                };
            }
        }
        Some(Self {
            order,
            nodes,
            levels,
            peak,
            edges,
        })
    }
    pub fn root(&self) -> usize {
        self.levels[0][0].id
    }
    fn step(&self, id: usize, var: usize, value: bool) -> usize {
        match self.nodes[id] {
            Node::Test { var: i, low, high } if i == var => {
                if value {
                    high
                } else {
                    low
                }
            }
            _ => id,
        }
    }
    pub fn test(&self, bits: &[bool]) -> bool {
        let mut id = self.root();
        while let Node::Test { var, low, high } = self.nodes[id] {
            id = if bits[var] { high } else { low };
        }
        id == 1
    }
    pub fn count(&self) -> Word {
        let n = self.order.len();
        let mut pos = vec![0; n];
        for (k, &i) in self.order.iter().enumerate() {
            pos[i] = k;
        }
        let mut counts = vec![(Word::zero(n), n), (Word::one(n), n)];
        for &node in &self.nodes[2..] {
            let Node::Test { var, low, high } = node else {
                unreachable!()
            };
            let layer = pos[var];
            let branch_count = |id: usize| counts[id].0.shifted(counts[id].1 - (layer + 1));
            let mut total = branch_count(low);
            total.accum(&branch_count(high), false, n);
            counts.push((total, layer));
        }
        let (root, first) = &counts[self.root()];
        root.shifted(*first)
    }
    /// Query a parity slice and recover a model by following feasible children.
    pub fn witness(&self, mask: &[bool], rhs: bool) -> Option<Vec<bool>> {
        assert_eq!(mask.len(), self.order.len());
        fn feasible(
            d: &Diagram,
            mask: &[bool],
            memo: &mut HashMap<(usize, usize, bool), bool>,
            k: usize,
            id: usize,
            r: bool,
        ) -> bool {
            if id == 0 {
                return false;
            }
            if k == mask.len() {
                return id == 1 && !r;
            }
            if let Some(&v) = memo.get(&(k, id, r)) {
                return v;
            }
            let v = d.order[k];
            let ok = feasible(d, mask, memo, k + 1, d.step(id, v, false), r)
                || feasible(d, mask, memo, k + 1, d.step(id, v, true), r ^ mask[v]);
            memo.insert((k, id, r), ok);
            ok
        }
        let mut memo = HashMap::new();
        let mut id = self.root();
        let mut r = rhs;
        if !feasible(self, mask, &mut memo, 0, id, r) {
            return None;
        }
        let mut bits = vec![false; mask.len()];
        for (k, &v) in self.order.iter().enumerate() {
            let low = self.step(id, v, false);
            if feasible(self, mask, &mut memo, k + 1, low, r) {
                id = low
            } else {
                bits[v] = true;
                id = self.step(id, v, true);
                r ^= mask[v];
            }
        }
        assert_eq!((id, r), (1, false));
        Some(bits)
    }
    /// Model differences span a subspace. A previously untested model is useful
    /// exactly when it violates a normal from the orthogonal-complement basis.
    pub fn affine_hull(&self) -> Option<Hull> {
        let n = self.order.len();
        let anchor = self.witness(&vec![false; n], false)?;
        let mut differences = Flat::new(n);
        let mut models = vec![anchor.clone()];
        let mut queries = 1;
        loop {
            let normals = differences.moves();
            let mut extension = None;
            let mut equations = vec![];
            for vars in normals {
                let rhs = vars.iter().fold(false, |b, &i| b ^ anchor[i]);
                let mut mask = vec![false; n];
                for &i in &vars {
                    mask[i] = true;
                }
                queries += 1;
                if let Some(x) = self.witness(&mask, !rhs) {
                    extension = Some(x);
                    break;
                }
                equations.push((vars, rhs));
            }
            let Some(x) = extension else {
                return Some(Hull {
                    models,
                    equations,
                    queries,
                });
            };
            let delta = (0..n).filter(|&i| x[i] != anchor[i]).collect::<Vec<_>>();
            let old = differences.rank();
            assert!(differences.insert(&delta, false));
            assert_eq!(differences.rank(), old + 1);
            models.push(x);
        }
    }
    pub fn write_lean(&self, name: &str, out: &mut String) {
        writeln!(out, "namespace {name}").unwrap();
        let nodes = self
            .nodes
            .iter()
            .map(|node| match node {
                Node::Leaf(b) => format!(".leaf {b}"),
                Node::Test { var, low, high } => format!(".test {var} {low} {high}"),
            })
            .collect::<Vec<_>>()
            .join(",");
        writeln!(
            out,
            "def graph (i : Nat) : Node := ([{nodes}] : List Node)[i]?.getD (.leaf false)"
        )
        .unwrap();
        for (k, states) in self.levels.iter().enumerate() {
            let rows = states
                .iter()
                .map(|s| format!("⟨{},{},{},{}⟩", s.f.lean(), s.id, s.low, s.high))
                .collect::<Vec<_>>()
                .join(",\n  ");
            writeln!(out, "def layer{k} : List Row := [{rows}]").unwrap();
        }
        let steps = self
            .order
            .iter()
            .enumerate()
            .map(|(k, v)| format!("({v},layer{})", k + 1))
            .collect::<Vec<_>>()
            .join(",");
        writeln!(out, "def steps : List (Nat × List Row) := [{steps}]").unwrap();
        writeln!(
            out,
            "theorem replay : check graph layer0 steps=true := by decide +kernel"
        )
        .unwrap();
        let s = &self.levels[0][0];
        writeln!(
            out,
            "def rootRow : Row := ⟨{},{},{},{}⟩",
            s.f.lean(),
            s.id,
            s.low,
            s.high
        )
        .unwrap();
        writeln!(out,"theorem all_inputs (a : Nat → Bool) : Holds rootRow.f a ↔ value graph a rootRow.id=true :=\n  replay_exact graph layer0 steps replay rootRow (by exact List.mem_cons_self) a").unwrap();
        if self.order.len() <= 8 {
            let limit = 1usize << self.order.len();
            let count = self.count().0[0];
            writeln!(out, "theorem numeric_count : ((List.range {limit}).filter (fun x => value graph (fun i => x.testBit i) rootRow.id)).length = {count} := by decide +kernel").unwrap();
        }
        if self.root() == 0 {
            writeln!(out, "theorem unsat (a : Nat → Bool) : ¬ Holds rootRow.f a := by rw [all_inputs, value]; change ¬ false=true; decide").unwrap();
        }
        if s.f.terminal().is_none() {
            writeln!(out,"theorem corrupted_rejected : check graph [{{rootRow with low := {}}}] steps=false := by decide +kernel",self.levels[1].len()).unwrap();
        }
        writeln!(out, "#print axioms all_inputs\nend {name}\n").unwrap();
    }
}
pub struct Hull {
    pub models: Vec<Vec<bool>>,
    pub equations: Vec<Parity>,
    pub queries: usize,
}

/// Each replacement removes at least one clause. The returned formula has exactly
/// the original models on the original variables, including guards that became free.
pub fn peel(f: &Formula) -> (Formula, usize, usize) {
    use std::collections::BTreeSet;
    let mut clauses: BTreeSet<_> = f.clauses.iter().cloned().collect();
    let mut parity = f.parity.clone();
    let (mut consensuses, mut pairs) = (0, 0);
    loop {
        let mut replacement = None;
        'search: for c in &clauses {
            for (j, &(var, sign)) in c.iter().enumerate() {
                if c.contains(&(var, !sign)) {
                    continue;
                }
                let mut opposite = c.clone();
                opposite[j].1 = !sign;
                if clauses.contains(&opposite) {
                    let mut common = c.clone();
                    common.remove(j);
                    replacement = Some((c.clone(), opposite, Ok(common)));
                    break 'search;
                }
            }
            if let [(i, s), (j, t)] = c.as_slice() {
                if i == j {
                    continue;
                }
                let opposite = vec![(*i, !s), (*j, !t)];
                if clauses.contains(&opposite) {
                    replacement = Some((c.clone(), opposite, Err((vec![*i, *j], s == t))));
                    break;
                }
            }
        }
        let Some((left, right, new)) = replacement else {
            break;
        };
        clauses.remove(&left);
        clauses.remove(&right);
        match new {
            Ok(c) => {
                clauses.insert(c);
                consensuses += 1;
            }
            Err(p) => {
                parity.push(p);
                pairs += 1;
            }
        }
    }
    (
        Formula::new(clauses.into_iter().collect(), parity),
        consensuses,
        pairs,
    )
}
/// Applies when all surviving constraints are affine. Inconsistent rows give zero.
pub fn affine_count(n: usize, f: &Formula) -> Option<(Word, usize)> {
    if !f.clauses.is_empty() {
        return None;
    }
    let mut flat = Flat::new(n);
    for (vars, rhs) in &f.parity {
        if !flat.insert(vars, *rhs) {
            return Some((Word::zero(n), flat.rank()));
        }
    }
    Some((Word::one(n).shifted(n - flat.rank()), flat.rank()))
}
