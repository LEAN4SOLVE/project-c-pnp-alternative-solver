# Literature check: is there a published Lean proof of NP ⊆ BQP?
Fable · 2026-12-23 · searched the web, fetched what the shared fetch cap allowed

## Answer: no, and there cannot currently be one — NP ⊆ BQP is open.

## What exists in Lean (verified by search and, where readable, by fetch)

| Repository / artifact | What it formalizes | Notes |
|---|---|---|
| `shiy1022/lean-quantum-complexity` | **`ShiBQP.bqp_subset_pp : BQP ⊆ PP`**, **`ShiBQP.bqp_subset_pspace : BQP ⊆ PSPACE`** (via `pp_subset_pspace`), copy-based QMA amplification | Lean 4.33.1, Mathlib pinned at `0df444a3`. BQP endpoint's transitive axioms exactly `propext`, `Classical.choice`, `Quot.sound`. Authors' own caveats: PSPACE endpoint checked locally only; the PSPACE class is a *corrected finite-multistack* model and **no equivalence with other PSPACE formulations is claimed**; some imported reference files and QMA drafts still contain `sorry`; the page does not define BQP or the circuit model. |
| `xi-zhao/pequalbqp-proofs` | P vs BQP formalization *challenges*; qubits, gates, circuits, stabilizer states, stabilizer rank | States explicitly: **"No statement here says that P versus BQP is settled."** Describes a *remaining step* toward even `P ⊆ BQP`. (Full page unread — the shared fetch service hit its per-site cap twice.) |
| `quantum-atlas-ai/quantum-complexity-theory` | Oracle separations, QMA/QCMA relations, quantum PCP normalization, circuit-simulation cost, shallow 2-D circuit bounds | 379 modules, compile-time axiom audit allowing only `propext`/`Classical.choice`/`Quot.sound`. Its own model modules state the old models **do not** represent standard BQP/PH oracle machines and that finite identities assert no class inclusion or separation. |
| `duckki/quantum-computing-lean` | Basic gates, states, projectors, measurement probabilities | Infrastructure only. |
| Lean-QEC (arXiv 2605.16523) | Stabilizer-code theory end to end, machine-checked distance certificates to 144 qubits | Not complexity-theoretic. |

## Claimed settlements, and their standing
Preprints claiming to settle the question exist in **both** directions — "Quantum Period Query
Proves NP in BQP" (quant-ph/0105005, 2001), a fast-search variant (quant-ph/0506137),
"NP-hard problems are not in BQP" (2311.05624), "BQP is not in NP" (2209.10398). None is
accepted; 2311.05624 carries a published rebuttal (Chavrimootoo, CoRR abs/2406.08495, 2024).
**Nothing from any of them is imported into `ProjectC.lean`.**

The standing consensus, from Aaronson's "BQP and the Polynomial Hierarchy": BBBV gave oracle
evidence that NP is not contained in BQP, nobody regards such evidence as decisive, and it today
seems extremely unlikely that quantum computers solve NP-complete problems in polynomial time.

## What we DID import, and how
**BBBV** — Bennett, Bernstein, Brassard, Vazirani, "Strengths and Weaknesses of Quantum
Computing" (quant-ph/9701001): an oracle exists relative to which NP ⊄ BQP; Grover is optimal;
`Ω(2^(n/2))` black-box accesses are required. Imported into §305 **as a named hypothesis only**,
never as a formalized theorem. Also recorded: the known chain
`P ⊆ BPP ⊆ BQP ⊆ PP ⊆ P^#P ⊆ PSPACE ⊆ EXP`, and BBBV's `BQP^BQP = BQP` (BQP is self-low).

## Why this mattered to our structure
Self-lowness is the sharp contrast with our own §298 result. For *proof systems* we proved
cooperation strictly beats a portfolio (`coop_strictly_beats_portfolio`): three characteristics
exchanging consequences refute 5/5 where each alone and each pair refute 0/5. For *BQP*, calling
itself gains nothing. So the cooperative-exchange gain in §298 is a property of proof systems, not
a general law about combining solvers, and must not be transported to the quantum door.
