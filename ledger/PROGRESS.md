# PROGRESS — ASI NP Sheet 001 (claims and theorems)

Generated 2026-11-25T01:54:27Z by Sonnet (`tools/progress.py`) from `claimLedger` in `lean/ProjectC.lean`, `ledger/EXCLUSIONS.tsv`, `ledger/RESIDUALS.tsv`.
Every number below is recomputed from the ledger; nothing here is typed by hand.

## SHEET 001

| group | excluded | scored | proved (strict) | partly proved | open | strict % | adjusted % |
|---|---|---|---|---|---|---|---|
| labeled claims 1-40 | 6 | 34 | 19 | 12 | 3 | 55.9% | 70.6% |
| unlabeled assertions 101-113 | 8 | 5 | 1 | 4 | 0 | 20.0% | 20.0% |
| sheet theorems 201-212 | 0 | 12 | 12 | 0 | 0 | 100.0% | 100.0% |
| **all** | **14** | **51** | **32** | **16** | **3** | **62.7%** | **72.5%** |

## SHEET 002

| group | excluded | scored | proved (strict) | partly proved | open | strict % | adjusted % |
|---|---|---|---|---|---|---|---|
| labeled claims 41-72 | 3 | 29 | 10 | 13 | 6 | 34.5% | 41.4% |
| sheet theorems 601-620 | 0 | 20 | 20 | 0 | 0 | 100.0% | 100.0% |
| **all** | **3** | **49** | **30** | **13** | **6** | **61.2%** | **65.3%** |


*strict* = the item as encoded is proved in Lean (`proved`/`provedRefined`).  *adjusted* = strict, plus items whose entire remaining residual is classified H/E/V (hardware, empirical constant, vague prose) — i.e. everything that can be a Lean matter is proved.

## Items in scope that are not strictly proved, with the class of their residual

| id | status | class | residual |
|---|---|---|---|
| 005 | partlyProved | Q | whether B(N), kappa(N) are polynomial or exponential at the transition density (the open core of the sheet) |
| 006 | openMatter | Q | the four barrier theorems and the two proof paths (the barriers are formalisation-gap F; the paths are P vs NP itself) |
| 007 | partlyProved | F | NP-completeness of 3-SAT / Subset-Sum in Lean (Cook-Levin is not in Mathlib) and optimality of the basis |
| 008 | partlyProved | V | 'better representation' is not a formal statement |
| 010 | partlyProved | H | the physical-reality statement |
| 019 | partlyProved | Q | asymptotic stability and convergence from generic data (entails open matter 032) |
| 022 | partlyProved | H | hardware cycle count |
| 023 | partlyProved | H | heap / branch / cache statements |
| 024 | partlyProved | M | converse direction of the reduction (necessity) |
| 025 | partlyProved | F | full Bournez-Graca-Pouly equivalence (literature theorem, not formalised) |
| 032 | openMatter | Q | polynomial convergence under bounded memory (open matter 032; implied by the Keystone 065) |
| 033 | partlyProved | Q | final link to class P: needs a TM implementing the flow and the YES premise 032 |
| 034 | openMatter | Q | exponential trapping on 1-RSB/expander instances and its link to circuit lower bounds |
| 039 | partlyProved | F | instantiating the rounding unit and local error for the specific Rust integer scheme |
| 040 | partlyProved | E | the threshold value 4.267 itself (empirical / literature constant) |
| 103 | partlyProved | Q | existence or non-existence of a basis change that linearises 3-SAT (would settle P vs NP-level questions) |
| 104 | partlyProved | Q | convergence for generic initial data (= open matter 032) |
| 105 | partlyProved | Q | reaching the solution manifold in polynomial continuous time (= open matter 032) |
| 107 | partlyProved | M | the ONLY-IF direction (polynomial TM cost => polynomial stiffness and convergence time) |
| 041 | partlyProved | Q | the physical premise (H) and the polynomial-escape premise (= open matter 065) |
| 042 | openMatter | Q | 'poly-time TM simulation => P = NP' (formal counterpart open_matter_033 / PequalsNP) |
| 044 | partlyProved | Q | 2^{Omega(N)} DPLL/CDCL lower bound and 1-RSB cluster statements for 3-XORSAT (proof-complexity theorems) |
| 045 | partlyProved | F | Tarjan SCC / unit propagation correctness and O(N+M) time (literature algorithms, not modelled in Lean) |
| 046 | openMatter | F | Kasteleyn / Valiant Pfaffian collapse (literature, not modelled) |
| 047 | openMatter | F | Karmarkar interior-point vs Klee-Minty (literature, not modelled) |
| 049 | partlyProved | F | exact integer rounding semantics of the Rust engine |
| 052 | partlyProved | H | instruction-level cost per tick |
| 054 | partlyProved | M | 'topological barrier for continuous relaxation alone' as a statement about the flow |
| 055 | partlyProved | H | 'native O(1) hardware instruction' is a hardware statement |
| 056 | openMatter | F | extraction of implied GF(2) equations from clause pairs / eigenvectors (no formal statement yet) |
| 057 | partlyProved | F | N^3/64 word-operation count of bit-sliced elimination (Lean model of the u64 loop) |
| 058 | partlyProved | M | Tseitin/XORSAT collapse as a statement about the coupled flow |
| 060 | partlyProved | F | equisatisfiability of the degree-3 cycle splitting on Formula3 |
| 064 | partlyProved | F | per-step bit complexity O(M (L_{b,c}(N))^2) at instruction level, and the splitting statement |
| 065 | openMatter | Q | the Keystone (generic-start polynomial escape to E < 1/8): open matter 065 |
| 069 | openMatter | Q | explicit circuit/trajectory lower bound (the TM-to-circuit translation is F) |
| 070 | partlyProved | F | Lean model of the u64 Gaussian elimination |
| 072 | partlyProved | Q | the polynomial escape (065) |

Residual classes: E: 1, F: 12, H: 5, M: 4, Q: 15, V: 1.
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
| 048 | DEF | methodology statement ('move through the interior'); encoded as the flow and the Keystone proposition |
| 061 | DEF | concrete types/definitions (ConcreteClause3 etc.); equivalences with the file's types proved |
| 101 | CRED | credences of Part I row 1 are probabilities of belief, not propositions |
| 102 | PROSE | rationale text citing barrier theorems; the theorems themselves are claim 006 |
| 106 | CRED | row-4 credences are probabilities of belief, not propositions |
| 108 | PROSE | sociological statement about 'all existing attempts' |
| 109 | EXT | refers to repository material outside this repository |
| 110 | REC | execution receipt (compile/run record) |
| 111 | CRED | predictive-accuracy figures: empirical data, none in this repository |
| 112 | EXT | refers to material outside this repository |
