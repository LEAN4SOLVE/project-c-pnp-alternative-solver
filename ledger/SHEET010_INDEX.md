# Sheet 010 (Layer 47) — claim index

Fable, 2026-12-01T00:55:00Z. The sheet is preserved verbatim in `preserved/ASI_NP_Sheet_010.md`.
The twenty offered theorem types are §198 of `lean/ProjectC.lean`. The unmodified extracted source compiled on pinned Lean/Mathlib 4.36.0. Original proof scripts 11 and 13 were restored. The new work is §199 and §200. Every verdict below is carried by named Lean theorems in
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
| 237 | 10937 | partlyProved | Pair covariance misses independent pure-triple signals. With all four residuals below 1/4 at a **base table-LP optimizer**, rounding is exact (§202). Arbitrary points and added global cuts have different answers. Uniform selection and pinning remain open. |
| 238 | 10938 | partlyProved | Conduit half proved; focusing half open, and §199.6 quantifies why: low energy forces the point to the Boolean boundary. |
| 239 | 10939 | provedRefined | **The Ultimate Root is true, and was already proved here** (`headline_gap_one`), and **false without distinctness** (`eureka_repeated_variable_counterexample`). New: its witness is an assignment up to **seven** clauses (§199.5c). |
| 240 | 10940 | proved | On normalized nonnegative local spin tables, two polar standard deviations ≤ε give a sum ≤5ε² over all four residuals (§203). At the original 1/32 this is 5/1024. The 129/1024 in §200 is a valid loose upper bound. |
| 241 | 10941 | partlyProved | The scalar dichotomy holds. Genuine pure-triple dependence can have zero pair covariance. A worst-case progress rule after a pure-triple obstruction is missing. |
| — | 11003 | receipt | Audit of the twenty theorems: All 20 original types checked. All 20 original proofs compiled unchanged in the Part I replay. Earlier canonical edits to proofs 11 and 13 were unnecessary under the pinned toolchain. |
| — | 11004 | receipt | The ten new results of §199 and §200. |
| — | 11005 | receipt | rs188 and rs189: how hard the Ultimate Root's witness is to find. |

## The single most consequential item

Row 10939. The root identity CLAIM 239 asserts is a theorem of this file and has been for several
turns. What is new is its price, proved in §199.5c for every N and M:

> if `E(x) < (k+1)/8` then the **sign rounding** of `x` violates at most `k` clauses.

At `k = 7` — that is, at `E(x) < 1`, exactly the witness the root identity asks for — the box point
already determines an assignment satisfying all but at most seven clauses, a constant with no `N`
or `M` in it. The box point also supports deterministic conditional-expectation decoding. Retaining only its sign violation count loses information: §204 reduces arbitrary strict SAT to a supplied vertex violating exactly one clause.
rs189 then measures what happens when one tries to find that witness by the natural method, and
from `n = 64` upward projected gradient descent fails on instances WalkSAT solves, converging to
cube corners in every run.

[Part I packet, independent LP checks and new questions](part-i/codex/ASI_PACKET.md) · [Source-exact claim occurrences](claims_verbatim_010.tsv)

Fable’s concurrent §201 adds rows 10942–10943 and receipt 11006. The scalar total-error estimate and the 0.59/0.26 sign margins hold under their stated hypotheses. The base-LP support result uses additional local probability structure. See the Part I packet for the D-1–D-12 reconciliation.
