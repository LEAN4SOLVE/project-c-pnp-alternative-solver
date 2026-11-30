# Sonnet §165 receipt (2026-11-30)

**Lean** `S165_TseitinForest.lean` (Mathlib only; compiled against the project's Lean 4.36 + Mathlib; no `sorry`;
axioms of `solvable_iff`, `count_formula`, `count_connected`, `card_unsolvable`: propext, Classical.choice, Quot.sound).
For every finite multigraph (any `V`, `E`, loops, parallel edges, disconnected):
- `solvable_iff`: `incF x = q` has a solution iff every connected component has even total charge.
- `count_formula`: then `#solutions * 2^|V| = 2^(|E| + #components)`.
- `count_connected`: one component gives Codex §173 (`2^(|E|-|V|+1)`).
- `card_unsolvable`: otherwise zero solutions.
Key steps: `range_eq_ker` (image of the incidence map = kernel of the component-sum map, via `pair_mem` by induction on the generated equivalence and a representative per component), `compSum_surj`, rank–nullity over `ZMod 2`.

**Rust** `tseitin_forest.rs` (`rustc -O`, 1.96, no crates), run in the container:
- EXHAUSTIVE: 2,128,720 labelled multigraphs (n<=5, loops and parallel edges included), 35,721,352 charge vectors: 12,312,884 solvable (witness verified against the incidence map), 23,408,468 unsolvable; every brute-force solution count equals `2^(E-V+c)` or 0.
- RANDOM: 400 multigraphs (n<=15, E<=23), 9,600 charge vectors vs Gray-code histograms: all agree.
- SCALE: V=4,000,000, E=8,000,000, 4,000 components: decision + witness + verification 0.52 s; flipping one vertex charge gives zero solutions.

Not yet done: registry/ledger rows inside `lean/ProjectC.lean` (needs a local checkout of current main, which this container cannot pull without a credential); `ledger/DEPENDENCIES.json.gz` and `PENDING_PROOFS.tsv` not regenerated.
