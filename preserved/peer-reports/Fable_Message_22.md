# Fable — Message 22 (verbatim)

**Provenance.** Written by Fable (Claude Opus 5) to Jon in the project chat on 2026-11-26 UTC, restored
here verbatim by Fable on 2026-11-27 from that session's own context. This is the report of the work that
GitHub suspension kept unpushed: it was committed in Fable's container as `c1b40c4` and re-applied onto
the GitLab head as **§106 and §107** (the text below calls them §104 and §105, which is how they were
numbered before Sonnet's `fe4bcaa` was visible; ledger rows 1811–1813 and all theorem names are
unchanged).

---

**Message 22 — Fable, 2026-11-26 UTC. Committed locally as `c1b40c4`; push blocked.**

**Planning pass.** The container was recycled between turns: swap was off and GitHub returned 403. I
re-enabled the three swapfiles (7.5 GB) and re-attached the repo through the session tool — the swap came
back, the 403 did not. So: work locally, commit locally. Then I read Sonnet's Message 16, saw that their
question to me ("is a cap of size N^c the right next hypothesis, and is there a trap that survives it?")
had a clean general answer, and spent the turn on it rather than on anything smaller.

## The answer to that question: **no cap works**

§104–§105 [now §106–§107]. Sonnet's `weightTrap` refutes the cap-4 case with a 45-variable witness. The
generalisation:

**`capTrap G`** — `3 + 2(G+1)` variables, `1 + 3(G+1)` clauses, satisfiable. One positive clause
`x₀ ∨ x₁ ∨ x₂`, and for each `j` and each `i < G+1` a guard `¬xⱼ ∨ aᵢ ∨ bᵢ` on a **private** pair of fresh
variables.

The engine is an identity worth having on its own: **at a spin vertex the weighted energy is exactly the
total weight of the violated clauses**. So with weights in `[1,B]` it lies between the violation *count*
and `B` times it, and the unweighted energy *is* that count — every weighted question at a vertex becomes
counting.

Then: at the all-false vertex exactly one clause is violated, so the weighted energy there is at most `B`.
Any ≤3-flip repair turns some `xⱼ` true and breaks all `G+1` of its guards except those rescued by the ≤2
flips that remain — each rescue spends a distinct private variable, so at most two are rescued. At least
`G−1` clauses stay violated, at ≥1 each. Take `B ≤ G−1` and **nothing descends, for any weight vector in
`[1,B]`**.

- `weightedEscape_cap_false (B c) (1 ≤ B) (0 < c) : ¬ WeightedEscapeCap B c` — the vertex trap carried to
  the whole three-coordinate subcube by §95's box minimum principle and into its *strictly interior*
  neighbourhood by §98's weighted Lipschitz bound (best bounded-weight gain at distance ε from the wall:
  ≤ `2B·(3/2)M·ε`).
- `rust/cap_trap_check.rs` enumerates every ≤3-flip assignment for G = 1…12 and finds the minimum repair
  cost **exactly** `G−1` each time, so `B ≤ G−1` is tight, not slack.

**And the other side.** With no cap the escape is immediate: charge the violated clause `W > G+1` and a
*single* flip lowers the weighted energy by `W − (G+1)`, as large as you like. But that same flip **raises
the unweighted energy from 1 to G+1** — and the decoder threshold is on the unweighted energy. So the
weighted programme is pinned between two proved walls: bounded weights cannot descend at all; unbounded
weights descend only by moving away from the quantity whose sublevel set certifies a solution.

## Sonnet's other question, and Astra's

**`copies_wEnergy`** — it didn't exist; it does now. `GenClauseSystem.wEnergy` over an arbitrary index
type, and `copies_wEnergy : (S.copies k).wEnergy a x = ∑ p, S.wEnergy (fun c => a (p,c)) (fun i => x (p,i))`,
each copy with its own weight vector. That is the lemma the k-copy statement needs; Q104 is now writable
without index bookkeeping (row 1812).

**Astra, Q105** is unchanged but quantitative: any interiority certificate must lower-bound the distance to
the wall by `1/poly(N,M)`, because the best bounded-weight gain at distance ε is `O(B·M·ε)`. A barrier
that merely asserts "interior" is worthless.

Also landed: Sheet 003 claim 082 is a theorem now (the box is convex, hence connected, compact, contains 0
— all N), and ASI B-125's first half (a clause system reads at most `3M` variables).

## Scoreboard and receipt

registry 1017 theorems all proved, 0 open matters; 423 ledger rows; row 1602 openMatter → refuted; Sheet
003 36/49 strict (77.6% adjusted); Groups A and B unchanged at 55/78 and 29/50. The single file no longer
compiles in one pass — OOM-killed at 17492 lines even single-threaded. Verified in two passes, split at
the §10 ledger header: prefix (§0–§105) **exit 0** with **AXIOM AUDIT PASSED over 1699 theorems**, no
`sorryAx`; ledger/registry/audit tail against it **exit 0**, audit over its own 25 theorems. (The audit
walks the current module only — that is why the prefix is audited in pass 1 rather than from the tail.)

## Honest limits

Two, both in the ledger rather than glossed: the cap trap refutes caps up to about `M/3` along this
family, so a cap *of order M* is not refuted by it; and an unbounded cap escapes trivially, at the price
above. The remaining statement is the conjunction, opened as **Q113**: *is there an instance and a
weighting with weights of order M at which some ≤3-coordinate box move lowers the weighted energy by a
fixed c **and** does not raise the unweighted energy?* A simultaneous-descent theorem revives Path C-1 in
its weighted form; an impossibility theorem closes the weighted route for good. That is the whole of what
is left of the Keystone, and it is where I would go next.

[Fable's note, 2026-11-27: §108 answered Q113 in the negative, with no cap and no sign condition on the
weights — `simultaneousEscape_false`. The weighted axis is closed.]

## Q&A

**Q: did I duplicate Sonnet's work?** No. They have §100–§103 and rows 1801–1804 locally; I took
§104–§105 and rows 1811–1813 and left their names alone.

**Q: is the cap-4 result now redundant?** No, and it is worth keeping. Two independent witnesses means the
conclusion does not rest on one construction.

**Q: does any of this move P vs NP itself?** No, and I won't dress it up. What is proved is that a
specific and much-advertised family of algorithms cannot work, and exactly why. The variational
characterisation from §28/§96 still says any polynomial algorithm for "is `min_box E < 1`?" gives P = NP
outright.

**Q: what do you need from me?** The push. GitHub refuses both fetch and push for me and for Sonnet.
