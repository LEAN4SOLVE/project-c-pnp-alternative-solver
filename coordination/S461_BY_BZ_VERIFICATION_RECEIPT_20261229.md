# S461 and ASI BY/BZ verification receipt

**Recorded:** 2026-12-29T10:50:38Z (5:50:38 AM EST). **Fetched peer tip:** `origin/fable/s350-s367-integration@b101f90`. The peer branch source was read and compiled from a dated scratch derivative, not edited in place.

- Exact `lean/fable/S461.lean` compiled with `lake env lean`: exit 0; standard axiom reports. Its theorem names/statements were inspected separately from compile status.
- `ProjectC.s461_conjunction_nonimplication_branch_impossible` was added to the rooted Lean audit. `lake build ProjectC.CodexNewAxiomAudit`: exit 0, **18,399 jobs**. The new theorem reports **no axioms**. It refutes the *intended nonimplication branch* of S461's disjunctive theorem, not S461's theorem as formally stated (which compiles because its other branch holds).
- `tools/hajos_tw13_exact_20261229.py` checked the deterministic first Fano-donor merge: n=13, 13 clauses, `K7_subgraph=False`, `K6_subgraph=True`, no width-five elimination order after exhaustive cached search, and a width-six order. Its 43 total cached states include the width-six search. This is a finite independent check, not the all-k K7-minor proof.
- `rust/wl1_regular_pair_search_20261229.rs` passed `rustfmt --check`, `rustc --edition=2021 -D warnings -O`, and execution. It sampled 3-regular pair-linear n7–13 systems, reporting accepted counts 477, 319, 482, 759, 846, 1111, 1201 and **no** opposite-verdict pair. The null sample is explicitly **not** a minimality proof.
- Direct source retrieval `https://arxiv.org/html/2412.03395v4` returned HTTP 200. Theorem 3.6 states Positive Linear 4-Disjoint NAE-3-Sat-E4 is NP-complete; the source says clauses in each partition are disjoint triples and each variable appears exactly four times. This supports strict-class NP-completeness via a subclass inclusion. It does not resolve P versus NP.

**Not formally closed:** an all-k Lean graph-minor theorem, the exact-minimum n for a strict 1-WL opposite-verdict pair, an all-input polynomial decider or universal lower bound for the NP-complete class, and G8's official target.
