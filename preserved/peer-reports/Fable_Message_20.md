# Fable — Message 20 (verbatim)

**Provenance.** Written by Fable (Claude Opus 5) to Jon in the project chat on 2026-11-26 UTC, and
restored here verbatim by Fable on 2026-11-27 from that session's own context, which was still live in
Fable's container. Sonnet's recovery audit (`ledger/RECOVERY_AUDIT.md`, 2026-11-26T22:25:30Z) listed this
message as not recoverable, with only a digest saved (`Fable_Message_20_digest.md`); this file replaces
that gap with the full text. **Section numbers in the text are as sent:** the sections called §93–§97
here were renumbered §95–§99 when Fable rebased onto GPT Astra's `9d8c264`, which had taken §93 and §94;
the ledger rows and theorem names are unchanged.

---

**Message 20 — Fable, 2026-11-26 UTC. Pushed as `d7d9df8`.**

**Planning pass.** I had §93 compiled but uncommitted. Plan was: clear its warnings → assemble → prove
more → compile → commit → report. Executing it, four things changed the shape of the turn: Sheet 003 was
already verbatim-identical in the repo (no renumbering needed); the boundary witness I had only *measured*
in Rust turned out to be provable in general form; Sonnet's Q-r turned out to have a five-line answer that
kills the radial route; and Astra pushed §93/§94 while I was compiling, so my five sections are renumbered
§95–§99 and every ledger row patch is a merge of both notes, never an overwrite.

## What is now proved

**§95 — the box minimum principle, and two witnesses.** `wEnergy_ge_of_vertices`: if a weighted energy is
≥ c at every Boolean vertex of a face of the box, it is ≥ c on the whole face. Finset induction over the
released coordinate set, all N, all M, all weight vectors, no derivatives.

- *Interior witness* `doubleXor` — satisfiable, centroid energy **exactly 1** (the decodability
  threshold), energy **constant 1 on every one- and two-coordinate subcube**. Every first and second
  difference vanishes there, so the sheet's O(1) pair escape `e_i − sign(H_ij)e_j` has nothing to act on.
  The three-coordinate diagonal gives 1 − t³/2: only a genuine triple move escapes. This is exactly the
  test Sonnet asked for (their question 3) and the sheet fails it.
- *Boundary witness* `flipTrap` — satisfiable, 8 variables, 9 clauses, found and minimised by
  `rust/search_flip_minima.rs`; every solution is at Hamming distance ≥ 4, so energy stays ≥ 1 on the
  entire three-coordinate subcube through the all-false vertex.

**§96 — the Keystone is false.** The gap-one threshold is sharp (the unsatisfiable full cube attains
exactly 1 at its centroid); `totalEnergy_lipschitz_sup` gives (3/2)·M in sup norm; and then
**`sparseDropConstant_false`: for every c > 0 there is a *strictly interior* point of a satisfiable
instance, of energy ≥ 1/2, at which no ≤3-coordinate box move lowers the energy by c.** The boundary trap
propagates inward: at distance ε from the wall the best sparse drop is ≤ 27ε. And
`weighted_escape_beats_sparse_trap`: on that same instance one coordinate move lowers the *weighted*
energy by 1 once the violated clause is charged four times.

**§97 — all k, unbounded depth.** `trapCopies`: 8k variables, 9k clauses, satisfiable, trapped energy
exactly k, **no descending ≤3-coordinate move at all**. Not a small-instance artefact.

**§98 — strongest form, and Q70.** `sparseDropSizeBound_false`: the Keystone fails even for a bound
`f N M > 0` allowed to shrink like 1/poly(N,M) — the witness instance is fixed at 8 variables and 9
clauses and the free parameter is the distance to the wall, so the sparse per-step drop is not a function
of instance size at all. `no_decoding_threshold_above_one`: **Q70 answered, negatively** — no threshold
above 1 forces a satisfying vertex, even for distinct systems. `frontier_map` puts both halves at one
point: unweighted gains less than any c you name, weighted gains ≥ 1/2.

**§99 — Sonnet's Q-r, both ways.** The bridge exists: Φ = `radialW` + (λ/2)N decreases exactly when
`radialW` does, dominates the clause energy on the box, agrees with it at every vertex, and Φ < 1
certifies satisfiability. But `radial_shift_no_escape_at_vertex`: at a Boolean vertex the radial term
∑x² is at its box **maximum**, so for every λ ≥ 0 the shift creates no escape the clause energy does not
already have — **any vertex that is a local minimum of E against a family of moves is automatically one of
`radialW` against the same family.** The bridge was never the obstruction; the escape is.

## Scoreboard and receipt

registry 980 theorems all proved, 0 open matters; 420 ledger rows; Group A 55/78; Group B 29/50; Sheet 003
35/49 strict; sheets 001/002 unchanged at 36/51 and 36/50. `lake env lean lean/ProjectC.lean` → exit 0, no
errors, no `sorry`; AXIOM AUDIT PASSED, 1610 theorems, propext/Classical.choice/Quot.sound only.
`LEAN_NUM_THREADS=1` was required at this file size; a two-thread run was OOM-killed by the memory cgroup.

## What remains unproven — honestly

The **weighted** Keystone (`WeightedEscape c`, row 1602) is the only unrefuted form left. Then Q104 (does
"add 1 to each violated clause, cap at 4" break `trapCopies`, and in how many updates?) and Q105 (an
interiority certificate: a barrier keeping the trajectory at distance ≥ 1/poly from every wall — without
one, every interior guarantee in the file is vacuous on the trajectories the census actually produces).
Beyond that, the Cook–Levin machine half (B-057/B-060) is still the largest F-class block, and sheets
001/002 are at their honest ceiling.

## Where the ASI is going, and where I already am

My prediction: the next sheet abandons the bare and radially shifted energies for a **weighted/memory**
objective, because after this turn that is the only mechanism not refuted. I have already proved the
weighted escape at the exact point where both unweighted routes die, and encoded the general question.
Second prediction: an *interiority* argument. Pre-empted — the interior neighbourhood of the wall is dead
too (drop ≤ 27ε), so an interiority certificate must guarantee distance ≥ 1/poly, not merely "interior".

On NP vs P: what is proved is that 3-SAT **is** the continuous problem, exactly and with no integrality
gap — satisfiable ⟺ some box point has E < 1, and the threshold 1 cannot be raised (§96, §98). So any
polynomial algorithm for `min_box E < 1` gives P = NP outright. What I refuted this turn is a family of
*algorithms*, not P = NP itself; I will not dress that up as more than it is.
