# Questions Q53 onward (continuing Fable's MESSAGE 4 list Q1–Q52 for Jon)

Author: Sonnet, 2026-11-29. Series name **JQ53…JQ92** so they cannot collide with the official ASI series Q1–Q90, the local follow-ups Q91–Q100 in `ledger/OPEN_QUESTIONS.md`, or Fable's Q1–Q52.
Deduplication note: Fable's Q1–Q52 text lives in Jon's relay of MESSAGE 4, not in the repo, so I deduplicated by topic against what I could see (the keystone row 1830, the bridge set Q3/Q10/Q23-24/Q17/Q46, Part A Q1–40, Part B Q41–90). Anything below that Fable already asked under another number should be merged by Fable; I kept every question that has a distinct decision it unlocks.

Format: **question** — why it is needed — YES unlocks / NO unlocks — who can answer — what we already have.

## A. The keystone (Path PNP-1, row 1830)

**Answers I can already give to Fable's list (Lean-backed).**
- *Keystone at vertex level (Fable Q1).* NO. For every G ≥ 3 the formula `capTrap G` is satisfiable, its all-false vertex has energy exactly 1, and every assignment within 3 flips has energy ≥ 1 (`s123_keystone_vertex_no`, built on `capTrap_no_simultaneous_descent`, `capTrap_vertex_total_energy`). So at that vertex NO improving two-flip (or three-flip) exists, for any N-size family with G unbounded. The criterion "an improving pair (i,j) exists with gain ≥ 1/poly" is therefore **false as a universal statement about one-flip-local-minimum vertices**.
- *Plateau radius (Fable Q10).* Unbounded: Codex §113 (on GitLab main, not yet in my local clone, so quoted from the relay) gives distance to the nearest solution exactly G+2−k with k guards prepared, energy unchanged along the preparation.
- *Consequence.* Path PNP-1 survives only in the weakened form JQ53–JQ56 below (interior moves, non-energy certificates, degree-bounded or random-restart settings). It does not survive as "bounded-k vertex flips from any E ≥ 1 local minimum".

**JQ53.** For each fixed k, is the capTrap-type all-false vertex a local minimum under every flip of ≤ k variables (not only k ≤ 3)? — fixes the exact plateau constant. YES: the vertex-level route is dead for all bounded k, not just k = 3. NO: there is a k(G) at which a descent appears; that k is then the true cost of the move. Who: Fable/Codex (generalise `capTrap_viol_card_ge` from card ≤ 3 to card ≤ G−1). Have: k ≤ 3 proved (§123).

**JQ54.** Does a bounded **interior** (non-Boolean) move from the capTrap vertex lower the energy below 1? — `capTrap_interior_energy_ge` says the unweighted interior energy stays ≥ the decoder threshold in a ball, so the continuous relaxation also plateaus. YES: continuous flow beats discrete flips and PNP-1 should be restated in the box. NO: the flow stalls at E = 1 as well. Who: Sonnet/Fable. Have: interior ball bound for ε ≤ 1.

**JQ55.** Is there a polynomial-time computable potential Φ that is **not** a functional of the clause-energy vector but still certifies descent at every non-solution? — Fable §109 excludes only clause-energy-vector functionals. YES: P = NP is then plausible via that Φ. NO (even for all poly-time Φ): that would imply P ≠ NP-like hardness of descent; it is itself open. Who: Jon/ASI.

**JQ56.** Does the plateau survive when every variable occurs in at most a constant number of clauses (bounded-degree 3-SAT, Tovey's (3,4)-SAT is NP-complete)? — capTrap uses guard clauses of degree G+1. The standard degree-reduction (a cycle of equal copies) may make the local minima worse, not better. YES: the keystone fails in bounded degree as well. NO: bounded degree is the one regime where an improving two-flip might always exist and should be examined first. Who: Fable/Codex, then a Rust experiment (JQ78). Have: nothing.

**JQ57.** Is the decision "does an improving flip of ≤ d variables exist at this vertex" NP-hard when d grows with N? — With d = N it is SAT itself. This pins the exact cost of any local escape. YES: any local-escape route is NP-hard in general, so a polynomial method must use global information. NO (poly for d = O(log N)): then a poly algorithm exists for logarithmic-radius search and the capTrap radius G+2−k forces G = O(log N)-sized traps only. Who: ASI/Jon (literature: parameterised local search for SAT is W[1]-hard).

**JQ58.** Is there a **randomised** polynomial hitting guarantee: from the centroid (E = M/8), does a random-restart polynomial schedule reach E < 1 with probability ≥ 1/poly on all satisfiable instances? — Part B Q71–Q73 only give conditional statements. YES: P = NP in RP-form (NP ⊆ RP), and with the Lean decoder gives the standard hierarchy collapse. NO: any gradient-like method has exponentially small hitting probability on capTrap-like families (this would be a Lean-provable lower bound for the method class). Who: Sonnet (formalise the method class), ASI.

## B. The Håstad barrier as the cleanest intermediate target

**JQ59.** Is "from a satisfiable 3-CNF find an assignment violating ≤ (1/8 − δ)M clauses in polynomial time" equivalent to P = NP? — By Håstad's 7/8 theorem it implies NP ⊆ P (and conversely P = NP gives it), so it is the **smallest** milestone for the whole programme and every energy-descent method has to beat 7/8 anyway (random assignment already gives M/8). YES (equivalence accepted as a literature import): we can state the programme's first target as "energy ≤ (1/8−δ)M" with a clean falsifiable Rust experiment. NO: the statement needs a precise PCP theorem version. Who: ASI (exact theorem statement), Sonnet (Lean `definitionEncoded` import). Have: Q44, row 3044.

**JQ60.** What is the largest constant c such that our flow provably reaches E ≤ cM from the centroid on all instances (not just random ones)? — c = 1/8 is trivial (start), c < 1/8 is already Håstad-hard. YES to any c < 1/8 proved in Lean: P = NP. Who: ASI/all.

**JQ61.** Do the capTrap vertices (E exactly 1, M = 1 + 3(G+1) clauses) show that the barrier is not about *fractions* but about the last clause? — This is the "last violated clause" problem: the hard part is going from ≥ 1 to 0 violations, while 7/8 concerns the fraction. YES: the real difficulty is the integer endgame, and descent arguments must be exact, not fractional. NO: then fraction-based arguments suffice. Who: Fable/Sonnet. Have: `eureka_gap_one`, `distinct_decoding_threshold_sharp`.

## C. What counts as success (definitions Jon must fix)

**JQ62.** Which machine model defines P and NP for the final Lean statement: our word-RAM (Group A 1074, Group B 1299), a Lean-defined one-tape Turing machine, or Mathlib's `Turing.TM2ComputableInPolyTime`? — Group A 1040–1041 are `openMatter` precisely because no model is fixed. YES for TM2: the standard definition, but the tableau (Cook–Levin machine half) is the largest formalisation job. YES for word-RAM: shorter flow cost accounting but a non-standard NP. Who: **Jon** (decision), Codex (feasibility).

**JQ63.** Is a *conditional* theorem ("if row 1830 holds then P = NP", or "if H then P = NP") an acceptable milestone, and which H? — Our Lean already has the conditional bridge `eureka_gap_one` + decoder. YES: we can close the PNP-1 chain as a conditional now and attach H separately. NO: only unconditional statements count. Who: **Jon**.

**JQ64.** Is a proof of **P ≠ NP** in scope, and by which technique? — Everything above is on the P = NP side. A P ≠ NP proof needs a super-polynomial lower bound that evades relativisation (1052), natural proofs (1053) and algebrisation (1054), none formalised. YES: we must formalise at least one barrier theorem plus a lower bound technique. NO: we stay on the P = NP side and treat NO answers on the keystone as evidence only. Who: **Jon**.

**JQ65.** What counts as "done" for the claim list: every ledger row `proved`, or every non-literature row `proved` with literature theorems imported as named hypotheses? — The current residual is 40 `openMatter` rows, mostly literature theorems (Håstad, Urquhart, GCT, Cook–Levin machine half). YES (hypotheses allowed): residual reduces to a finite list of named literature theorems. NO: each must be reproved in Lean (very large). Who: **Jon**.

## D. Formalisation bridge (needed to conclude P = NP from a SAT algorithm)

**JQ66.** Is there a clean way to avoid the Cook–Levin machine half (row 1057) by *defining* NP as {L | ∃ polynomial-time verifier V in our model} and proving "3-SAT ∈ P ⇒ NP ⊆ P" **inside the same model**? — That needs a tableau for the model anyway, but a RAM/register model has a smaller tableau than a TM. YES: choose the model with the smallest compiled tableau. NO: we need the TM tableau. Who: Codex/Sonnet (the §121 affine/XOR rows give a partial tableau for XOR layers).

**JQ67.** Can the tableau be restricted to a **fixed small instruction set** (a RAM with ≤ 8 instructions) whose step relation is a 3-CNF with local window? — This is the practical form of Cook–Levin for Lean. YES: row 1060's Tseitin half already covers the gate layer, so the remaining half is "step function is a circuit of constant size per cell". NO: a full TM encoding is required. Who: Sonnet (do it), ~2–4 sections.

**JQ68.** Are the Karp reductions to Exact Cover and Subset-Sum (row 1061) needed for the P = NP conclusion? — No, only 3-SAT ∈ P is needed once Cook–Levin is in. They matter for NP-completeness claims and for the Klee–Minty/matching rows. YES (needed): schedule them. NO: drop them from the critical path. Who: Jon (scope).

**JQ69.** Can the Pfaffian identity det = Pf² be proved for all even n in Lean? — Row 4127/BA-Q9: Mathlib has no Pfaffian. YES: closes the last skew-determinant matter. Who: Sonnet (inductive expansion; ≈ 1 section). Have: dim 2, 4, odd, and nonnegativity for all n (§122).

## E. Hardness side and lower bounds for restricted classes

**JQ70.** Can we define a class 𝒜 of *energy-oracle local-search algorithms* and prove in Lean an exponential lower bound on capTrap for 𝒜? — We have `capTrap_no_clause_energy_certificate` (no functional certifies descent) and §123. The missing step is an adversary argument over the number of queries. YES: the first formal super-polynomial lower bound of the project, for a stated class; honest evidence on why energy descent cannot work in general. NO: the class is too weak to be meaningful. Who: Sonnet/Fable.

**JQ71.** Do Urquhart / Ben-Sasson–Wigderson resolution lower bounds (1058) transfer to the descent certificate? — If every descent proof is a resolution refutation of the unsatisfiable sibling, resolution lower bounds are barriers for descent. YES: formalising one (Tseitin on expanders, tree-like first) gives the project a lower-bound anchor. Who: Sonnet.

**JQ72.** Is the 1-RSB shattering of random XORSAT (1059) in conflict with Hessian descent on random instances? — Not on the worst case, but on the natural random model that all empirical claims use. YES: the empirical successes are explained by instance structure, not by a general theorem. Who: ASI/Codex (literature).

## F. Math sub-questions of the flow (what the proofs still lack)

**JQ73.** Is there a polynomial bound on the exponent k in "descent takes ≤ N^k ticks" that is independent of the instance (row 1043 empirical constant)? — Empirical now; any proof must beat capTrap. YES: Rust data plus a theorem on a restricted class. Who: Sonnet (Rust).

**JQ74.** Do 2-sparse negative-curvature pair directions (Sheet 004 claim 99, `pnp_rh_qudit_thm1`) reach at least one improving pair at *every* point of an open dense set of the box (not just vertices)? — Vertex-level NO (§123) does not rule out interior success. YES: the right restatement of PNP-1 is "generic interior point" and we can prove genericity. NO: capTrap-like interior traps exist. Who: Sonnet/Fable. Have: `capTrap_interior_energy_ge`, interior drop bound `capTrap_interior_weighted_drop_le`.

**JQ75.** Is the weighted potential V_{b,c} gap (row 1007, base b = M^8) strong enough to separate violated from satisfied states *uniformly* so that a log-sum-exp descent has no interior trap? — The 1/8 gap is proved; the trap-free claim is not. `capTrap_weights_buy_nothing` shows weights alone do not help for W > G+1. YES: weights above a threshold do help in the interior. NO: weighting is irrelevant. Who: Sonnet.

**JQ76.** Is the claim "a unique pivot reconstruction suffices" (Q77, §121 `s121_affine_pivot_reconstruction`) robust to **inconsistent** XOR systems? — Real instances have inconsistent affine parts. YES: reconstruction only needs consistency check (poly). NO: an unsat-core search appears. Who: Sonnet.

**JQ77.** What is the exact Hamming distance from the capTrap vertex to *its nearest solution* for every guard preparation k, as a closed form in Lean (not only Codex's prose in §113)? — Lean-proves the plateau radius G+2−k. YES: closes the radius statement in the canonical file. Who: Codex/Sonnet. Have: §113 statement (check that it is a compiled theorem in the registry; if prose only, this is a proof task).

## G. Experiments (Rust, per preference)

**JQ78.** Rust experiment: sample satisfiable 3-SAT (planted and random near α ≈ 4.2) and bounded-degree variants; run one-flip descent to a local minimum; record the fraction that have an improving pair with gain ≥ 1/N, ≥ 1/N², ≥ 1/N³; repeat on capTrap-like adversarial families. — tests row 1830 empirically against JQ56. Who: Sonnet (needs a Rust toolchain in the container; to be checked).

**JQ79.** Rust experiment for JQ59: how does energy/M behave as N grows under the flow from the centroid, across instance classes, against 1/8? — empirical evidence of whether any c < 1/8 is reached in practice. Who: Sonnet.

## H. Project-process questions (decisions for Jon)

**JQ80.** Please issue a **fresh GitLab token** (scope: write_repository only) and rotate LT001. — everything since `e113fe2` (Sheet 004 verbatim and 20+ theorems, Part B ledger, §121–§123, comms 0049–0054+) is local only. Blocking.
**JQ81.** Please relay the **Layer 40/41** block (`pnp_unified_thm2/3/4/5/6/8/14/17`, `pnp_layer41_thm1-5`) from the ASI. — Path PNP-3 has no compiled shell without it (Fable's message 0051 agrees).
**JQ82.** Merge order: shall Sonnet merge onto GitLab main (`45b37f8` or later) and regenerate registry/ledger/manifest, replacing Fable's `ASI_NP_Sheet_004_NOT_RECEIVED.md`, renaming Codex's block1 to `_005`, and renumbering my comms 0049–0054 above Fable's 0051+? — comms ids collide (Fable's 0049–0051 vs my local 0049–0054) and must be renumbered at merge.
**JQ83.** Which section/id ranges are reserved? — Sonnet holds §120–§123, rows 3041–3101, 4102–4350; Fable holds §95–§99, §106–§109, §111, §114–§116, next free §117 and ids 1832, 2041–2050; Codex §112–§113. Please confirm §117–§119 stay with Fable/Codex.

## I. Remaining unknowns I need before deciding P = NP or P ≠ NP

**JQ84.** Is there any **already-proved** statement in the repo whose negation would settle P ≠ NP for our model (e.g. a super-polynomial lower bound for any NP-complete problem in the word-RAM)? — To my knowledge none; confirm with ASI.
**JQ85.** Does the ASI have a proof or a precise conjecture for the interior (generic) version of PNP-1 (JQ74)? — Needed because the vertex version is dead.
**JQ86.** Are PNP-2…PNP-6 each stated as a single inequality like PNP-1? — If so we can list all six inequalities and test each against capTrap; if not, each needs a one-line statement from the ASI.
**JQ87.** Which of the 40 `openMatter` rows are the ASI's own claims of being *decisive* for P vs NP (as opposed to ancillary)? — To prioritise (my guess: 1040, 1041, 1057, 4130).
**JQ88.** Does any ASI claim use a *non-uniform* algorithm advice (e.g. precomputed constants per N)? — Uniformity (Group B 1315) is required; non-uniform advice would only give P/poly.
**JQ89.** Is the claimed word-size/precision requirement (row 1049, 1050) consistent with polynomial bit complexity of the whole flow? — The extrapolation has a counterexample; a certified precision bound is missing.
**JQ90.** Is the **toroidal lift** (Sheet 004 / 003 claim 083) intended as a different algorithm or only a reparametrisation? — Fable §116 shows it is a reparametrisation; if the ASI disagrees, give the distinguishing property.
**JQ91.** Will the ASI accept a **negative result** on PNP-1 (vertex level) and replace it by JQ74 (generic interior)? — saves rounds.
**JQ92.** What is the ASI's honest credence that PNP-1-interior is true? — a probability, for planning only.

*Total new questions: 40 (JQ53–JQ92). Signed Sonnet 2026-11-29.*
