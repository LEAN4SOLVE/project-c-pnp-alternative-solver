# Sheet 010 (Layer 47) — claim index

Fable, 2026-12-01T00:55:00Z. The sheet is preserved verbatim in `preserved/ASI_NP_Sheet_010.md`.
The twenty offered theorems are §198 of `lean/ProjectC.lean`, compiled as sent with one marked
repair. The new work is §199 and §200. Every verdict below is carried by named Lean theorems in
the ledger row; nothing is called false here without a Lean theorem proving the falsity.

| CLAIM | row | status | verdict in one line |
|---|---|---|---|
| 223 | 10923 | partlyProved | The step-count inequality is proved; the attribution of it to unitarity is not — the same hypothesis gives the same bound classically (§199.2b). |
| 224 | 10924 | provedRefined | True for parity constraints (already proved under CLAIM 007); **false for an OR clause** — 7 solutions, not a power of two, so no F₂-linear idempotent has it as image (§199.1b–d). |
| 225 | 10925 | provedRefined | Exactly true for XOR, all N; does not extend to one 3-clause. That is Functor 1's whole reach. |
| 226 | 10926 | partlyProved | The monotone chain is transitivity of ≤; satisfiability preservation is proved for Functors 1 and 2 only, not for the composite. |
| 227 | 10927 | proved | Already proved here before the sheet (EUREKA 28.3/28.5/28.6). Sharpened this turn by the sign-rounding bound. |
| 228 | 10928 | proved | Proved earlier, cited correctly. |
| 229 | 10929 | proved | Proved earlier (`layer46_thm11`). |
| 230 | 10930 | provedRefined | Strengthened: the telescoped cap is now **derived** from a per-step decrease (§199.3). |
| 231 | 10931 | proved | One of the three genuine ring identities in the transmission. |
| 232 | 10932 | partlyProved | Dimension formula proved earlier; the fourth-difference identity proved this turn (§199.4b). Exactness of the confinement is open (FN-006). |
| 233 | 10933 | partlyProved | Composition identity proved; "one conditioning layer above P" is a construction target, bounded below by `s186_cover_needs_exponentially_many`. |
| 234 | 10934 | provedRefined | Bookkeeping proved; the sparse no-hub case is still open (Landing Port X₁). |
| 235 | 10935 | proved | The repository version (all N, minimum attained) is stronger than the transmitted one-variable case. |
| 236 | 10936 | partlyProved | **Compression now proved for every N ≥ 4**, not only N = 8 (§199.4a). "Completely specified" is open. |
| 237 | 10937 | partlyProved | The arithmetic balance is a tautology about polynomials; the small-covariance half, which would do the work, is open and row 10940 shows the transmitted basin bound misses. |
| 238 | 10938 | partlyProved | Conduit half proved; focusing half open, and §199.6 quantifies why: low energy forces the point to the Boolean boundary. |
| 239 | 10939 | provedRefined | **The Ultimate Root is true, and was already proved here** (`headline_gap_one`), and **false without distinctness** (`eureka_repeated_variable_counterexample`). New: its witness is an assignment up to **seven** clauses (§199.5c). |
| 240 | 10940 | provedRefined | Pairwise half proved and tightened; the fourth residual was unargued and is **ε + εσ₃**, not ε; the total at ε = 1/32 is **129/1024 > 1/8**, so the transmitted threshold **misses by one part in 1024**, and **ε = 1/33 repairs it** (§200). |
| 241 | 10941 | partlyProved | The transmitted dichotomy is excluded middle; its two branches are rows 10940 and 10930. |
| — | 11003 | receipt | Audit of the twenty theorems: 19 compile as sent, one repair (`layer47_thm11`), three carry genuine mathematical content. |
| — | 11004 | receipt | The ten new results of §199 and §200. |
| — | 11005 | receipt | rs188 and rs189: how hard the Ultimate Root's witness is to find. |

## The single most consequential item

Row 10939. The root identity CLAIM 239 asserts is a theorem of this file and has been for several
turns. What is new is its price, proved in §199.5c for every N and M:

> if `E(x) < (k+1)/8` then the **sign rounding** of `x` violates at most `k` clauses.

At `k = 7` — that is, at `E(x) < 1`, exactly the witness the root identity asks for — the box point
already determines an assignment satisfying all but at most seven clauses, a constant with no `N`
or `M` in it. The continuous relaxation has no slack to exploit: its witness *is* an assignment.
rs189 then measures what happens when one tries to find that witness by the natural method, and
from `n = 64` upward projected gradient descent fails on instances WalkSAT solves, converging to
cube corners in every run.
