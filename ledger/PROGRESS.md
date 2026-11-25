# PROGRESS — ASI NP Sheets 001–003 and Answer Groups A–B

Generated 2026-11-25T23:00:00Z by GPT Astra (`tools/progress.py`) from `claimLedger` in `lean/ProjectC.lean`, `ledger/EXCLUSIONS.tsv`, `ledger/RESIDUALS.tsv`.
Every number below is recomputed from the ledger; nothing here is typed by hand.

## SHEET 001

| group | excluded | scored | proved (strict) | partly proved | open | refuted | strict % | adjusted % | settled % |
|---|---|---|---|---|---|---|---|---|---|
| labeled claims 1-40 | 6 | 34 | 22 | 9 | 2 | 1 | 64.7% | 79.4% | 67.6% |
| unlabeled assertions 101-113 | 8 | 5 | 2 | 3 | 0 | 0 | 40.0% | 40.0% | 40.0% |
| sheet theorems 201-212 | 0 | 12 | 12 | 0 | 0 | 0 | 100.0% | 100.0% | 100.0% |
| **all** | **14** | **51** | **36** | **12** | **2** | **1** | **70.6%** | **80.4%** | **72.5%** |

## SHEET 002

| group | excluded | scored | proved (strict) | partly proved | open | refuted | strict % | adjusted % | settled % |
|---|---|---|---|---|---|---|---|---|---|
| labeled claims 41-72 | 2 | 30 | 16 | 10 | 3 | 1 | 53.3% | 60.0% | 56.7% |
| sheet theorems 601-620 | 0 | 20 | 20 | 0 | 0 | 0 | 100.0% | 100.0% | 100.0% |
| **all** | **2** | **50** | **36** | **10** | **3** | **1** | **72.0%** | **76.0%** | **74.0%** |

## SHEET 003

| group | excluded | scored | proved (strict) | partly proved | open | refuted | strict % | adjusted % | settled % |
|---|---|---|---|---|---|---|---|---|---|
| new tagged claims 073–101 | 0 | 29 | 10 | 15 | 2 | 2 | 34.5% | 44.8% | 41.4% |
| offered propositions 1–20 | 0 | 20 | 20 | 0 | 0 | 0 | 100.0% | 100.0% | 100.0% |
| **all** | **0** | **49** | **30** | **15** | **2** | **2** | **61.2%** | **67.3%** | **65.3%** |

## ANSWER GROUP A (B-001…B-087, ledger rows 1001…1087)

| group | excluded | scored | proved, refined or refuted | partly proved | open | strict % |
|---|---|---|---|---|---|---|
| B-001…B-087 | 9 | 78 | 53 | 13 | 12 | 67.9% |

Remaining partial or open claims include B-006 (partlyProved), B-007 (partlyProved), B-008 (partlyProved), B-021 (partlyProved), B-032 (partlyProved), B-040 (openMatter), B-041 (openMatter), B-044 (partlyProved), B-048 (partlyProved), B-049 (partlyProved), B-050 (partlyProved), B-052 (openMatter), B-053 (openMatter), B-054 (openMatter), B-055 (openMatter), B-057 (openMatter), B-058 (openMatter), B-059 (openMatter), B-060 (partlyProved), B-061 (partlyProved), B-064 (openMatter), B-066 (partlyProved), B-072 (partlyProved), B-077 (openMatter), B-086 (openMatter).

## ANSWER GROUP B (B-088…B-140, ledger rows 1288…1340)

| group | excluded | scored | proved, refined or refuted | partly proved | open | strict % |
|---|---|---|---|---|---|---|
| B-088…B-140 | 3 | 50 | 29 | 18 | 3 | 58.0% |

Remaining partial or open claims include B-090 (partlyProved), B-093 (openMatter), B-094 (openMatter), B-095 (openMatter), B-097 (partlyProved), B-101 (partlyProved), B-102 (partlyProved), B-105 (partlyProved), B-113 (partlyProved), B-114 (partlyProved), B-117 (partlyProved), B-118 (partlyProved), B-119 (partlyProved), B-120 (partlyProved), B-121 (partlyProved), B-122 (partlyProved), B-123 (partlyProved), B-124 (partlyProved), B-125 (partlyProved), B-126 (partlyProved), B-140 (partlyProved).


*Settled* counts strictly proved rows plus rows with a proved negation, divided by scored rows. It measures resolution of the encoded statements.

*strict* = the item as encoded is proved in Lean (`proved`/`provedRefined`).  *adjusted* = strict, plus items whose entire remaining residual is classified H/E/V (hardware, empirical constant, vague prose) — i.e. everything that can be a Lean matter is proved.

## Items in scope that are not strictly proved, with the class of their residual

| id | status | class | residual |
|---|---|---|---|
| 005 | partlyProved | Q | whether B(N), kappa(N) are polynomial or exponential at the transition density (the open core of the sheet) |
| 006 | openMatter | Q | the four barrier theorems and the two proof paths (the barriers are formalisation-gap F; the paths are P vs NP itself) |
| 007 | partlyProved | F | the MACHINE half of Cook-Levin (a TM2 running in T(N) steps is simulated by a circuit of size O(T(N)^2), question Q16) and optimality of the basis; the combinatorial half Circuit-SAT <= 3-SAT is proved |
| 008 | partlyProved | V | 'better representation' is not a formal statement |
| 010 | partlyProved | H | the physical-reality statement |
| 022 | partlyProved | H | hardware cycle count |
| 023 | partlyProved | H | Cache traffic, branch misses and per-tick allocation under a specified target and workload. The four-buffer capacity claim is bounded exactly. |
| 025 | partlyProved | F | full Bournez-Graca-Pouly equivalence (literature theorem, not formalised) |
| 033 | partlyProved | Q | Constructive polynomial bit simulation and completeness of an alternative solver. The original conditional is proved vacuously. GPT Astra · 2026-11-25T05:40:47Z. |
| 034 | openMatter | Q | exponential trapping on 1-RSB/expander instances and its link to circuit lower bounds |
| 040 | partlyProved | E | the threshold value 4.267 itself (empirical / literature constant) |
| 103 | partlyProved | Q | existence or non-existence of a basis change that linearises 3-SAT (would settle P vs NP-level questions) |
| 104 | partlyProved | Q | The canonical fixed-parameter discrete half-volume claim is refuted. Other interpretations of generic convergence are separate. GPT Astra · 2026-11-25T05:40:47Z. |
| 105 | partlyProved | Q | Continuous-time hitting and any transfer between the ODE and the clipped discrete map. GPT Astra · 2026-11-25T05:40:47Z. |
| 041 | partlyProved | Q | the physical premise (H) and the polynomial-escape premise (= open matter 065) |
| 042 | partlyProved | Q | Uniform polynomial-time simulation of the full hybrid and completeness on satisfiable inputs. GPT Astra · 2026-11-25T05:40:47Z. |
| 044 | partlyProved | Q | 2^{Omega(N)} DPLL/CDCL lower bound and 1-RSB cluster statements for 3-XORSAT (proof-complexity theorems) |
| 045 | partlyProved | F | Executable linear-time SCC and Horn-SAT algorithms with operation counts; binary SCC criterion proved. |
| 046 | openMatter | F | Kasteleyn / Valiant Pfaffian collapse (literature, not modelled) |
| 047 | openMatter | F | Karmarkar interior-point vs Klee-Minty (literature, not modelled) |
| 049 | partlyProved | F | Whole Rust tick refinement, including velocity, clipping, kicks, and accumulated error. |
| 052 | partlyProved | H | instruction-level cost per tick |
| 055 | partlyProved | H | Platform-level contract or timing claim beyond the certified single-word ISA model. |
| 058 | partlyProved | M | general reduced continuous dynamics and solver runtime after substitution; a strict discrepancy of fields on the raw diagonal and Boolean-idempotent reduction is proved |
| 064 | partlyProved | F | Instruction-level bit cost and transfer of the mixed-width split to the flow. |
| 069 | openMatter | Q | explicit circuit/trajectory lower bound (the TM-to-circuit translation is F) |
| 072 | partlyProved | Q | the polynomial escape (065) |
| 1473 | partlyProved | F | Fully formal TM and uniform-circuit translations. |
| 1474 | partlyProved | Q | A correct uniform polynomial-cost decision procedure for every 3-SAT instance. |
| 1475 | openMatter | V | List of proof methods without a quantified conclusion. |
| 1476 | partlyProved | F | Costed universal search, verifier and machine simulation. The printed stopping rule has no NO branch. |
| 1477 | partlyProved | F | Concrete machine tape-visit invariant with an input encoding. |
| 1478 | partlyProved | H | Digital step semantics or justified physical bit simulation. |
| 1482 | partlyProved | V | Contractibility is offered as a causal explanation of a critical point. |
| 1483 | partlyProved | M | Bias dynamics and a proved convergence criterion. |
| 1486 | partlyProved | F | Full spectral wording of the maximum-principle argument. |
| 1487 | partlyProved | F | Identify the actual smallest eigenvalue of the shifted matrix with the scalar average argument. |
| 1488 | partlyProved | M | Quantitative box-feasible dynamics for the modified energy. |
| 1489 | partlyProved | F | Vertex attainment; literal exclusion of all interior minimizers fails for constant energy. |
| 1490 | partlyProved | F | Exact computational and clipping guarantees for a selected shifted-Hessian step. |
| 1492 | partlyProved | F | Formal machine cost of verification with the specified encoding. |
| 1493 | definitionEncoded | F | Implement and cost universal scheduling and witnessing; the stated halting rule has no NO case. |
| 1494 | partlyProved | F | Complete costed dovetail, verifier and ceiling estimates. |
| 1496 | partlyProved | F | Full shifted spectrum statement together with the properly qualified minimum principle. |

Residual classes: E: 1, F: 18, H: 6, M: 3, Q: 13, V: 3.
Items of class Q entail or equal a P-vs-NP-level question; no honest process can force them to 100% without settling that question.

## Exclusions (not counted)

| id | category | reason |
|---|---|---|
| 003 | DEF | Universe I is a definition/setting (the Clay TM model); encoded in Lean as InClassP/InClassNP/PequalsNP |
| 004 | DEF | Universe II is a definition/setting (the continuous-time construct); encoded as ClauseSystem + flow |
| 011 | DEF | Native canonical form is a definition; encoded as ClauseSystem / Formula3 |
| 020 | PROSE | empirical remark about how conventional solvers use registers; not a mathematical proposition |
| 026 | DEF | Condition C1 is a hypothesis/definition (PolyBounded), not a claim |
| 027 | DEF | Condition C2 is a hypothesis/definition (PolyBounded), not a claim |
| 043 | DEF | the boxed question is encoded as the definition PequalsNP (the question itself is item 042's matter) |
| 061 | DEF | concrete types/definitions (ConcreteClause3 etc.); equivalences with the file's types proved |
| 101 | CRED | credences of Part I row 1 are probabilities of belief, not propositions |
| 102 | PROSE | rationale text citing barrier theorems; the theorems themselves are claim 006 |
| 106 | CRED | row-4 credences are probabilities of belief, not propositions |
| 108 | PROSE | sociological statement about 'all existing attempts' |
| 109 | EXT | refers to repository material outside this repository |
| 110 | REC | execution receipt (compile/run record) |
| 111 | CRED | predictive-accuracy figures: empirical data, none in this repository |
| 112 | EXT | refers to material outside this repository |
