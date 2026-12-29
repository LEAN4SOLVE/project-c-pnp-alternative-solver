# Project C integrated rung ledger — Codex Turn 177

**UTC-first:** 2026-12-27T19:30:00Z (2:30:00 PM EST)

This is the single integrated target list assembled from the ASI BN/BP/BQ
packets, Fable Messages 168–175, Codex Turns 171–176, and the Codex local
artifact ledger. “Closed” means a Lean compile or an exact executable receipt;
“conditional” means the missing premise is named; “open” means the target still
needs a new theorem or measurement.

## Rung 0 — provenance, registry, and release

| ID | target | status |
|---|---|---|
| R0.1 | canonical score `8,873/105` | **closed** |
| R0.2 | rooted ProjectC audit | **closed: 18,367 jobs** |
| R0.3 | correction/outbox ledger | **closed** |
| R0.4 | conservative preprint structure | **closed** |
| R0.5 | public GitHub branch | **closed: codex-turn177** |
| R0.6 | public main replacement | intentionally untouched; requires explicit release decision |

## Rung 1 — exact Target-3 decision machinery

| ID | target | status |
|---|---|---|
| R1.1 | one-bit Boolean contraction | **closed for finite anchors** |
| R1.2 | sparse-support branch | **closed locally; universal sparsity open** |
| R1.3 | unsupported width never returns false UNSAT | **closed in Rust + Lean** |
| R1.4 | degeneracy lower-bound gate | **closed; honest complexity `O((n+m) log n)`** |
| R1.5 | 36/36 brute-force solver anchors | **closed** |
| R1.6 | high-width Block-Wiedemann fallback | open |
| R1.7 | ZDD/ROBDD universal replacement | open |
| R1.8 | SETH/#SETH exact citation | open |

## Rung 2 — BJ `(1,1)` gadget and graph composition

| ID | target | status |
|---|---|---|
| R2.1 | 22v/21c concrete gadget | **closed** |
| R2.2 | proper/pair-linear/connected/maxdeg4 | **closed by Rust + Lean incidence audit** |
| R2.3 | exact projection `{01,10}` | **closed: 250-model exhaustive audit** |
| R2.4 | graph semantic projection theorem | **closed in Lean** |
| R2.5 | non-bipartite graph composition UNSAT | **closed semantically in Lean** |
| R2.6 | global arbitrary-graph pair-linearity theorem | open; finite families audited |
| R2.7 | formal grid-minor certificate | open |

## Rung 3 — wide UNSAT families

| ID | target | status |
|---|---|---|
| R3.1 | odd BJ torus through `L=25` | **closed executable family audit** |
| R3.2 | honeycomb-plus-NAE through side 24 | **closed executable family audit** |
| R3.3 | exact base Fano/AG23/3x3-torus widths | **closed finite anchors** |
| R3.4 | unbounded width theorem from grid minors | standard graph premise named; Lean formalization open |
| R3.5 | non-XOR family is NP-hard | open |

## Rung 4 — Mechanism-15 corrected system

| ID | target | status |
|---|---|---|
| R4.1 | exceptional mask `0` correction | **closed** |
| R4.2 | independent/guarded r=4,5,6,8 agreement | **closed** |
| R4.3 | post-hoc finished-basis `e0` audit | **closed for corrected r=4** |
| R4.4 | universal reducer theorem | open |
| R4.5 | r=12/16 extension run | open |

## Rung 5 — BJ polynomial-calculus certificate

| ID | target | status |
|---|---|---|
| R5.1 | direct relation target `q=1+y+z` | **closed finite row-span measurement** |
| R5.2 | degree-4 non-membership under tested reducer | **closed finite measurement** |
| R5.3 | degree-5 membership | **closed finite measurement** |
| R5.4 | provenance-tracked 225-row certificate | **closed: 225 explicit clause/shift pairs** |
| R5.5 | Python independent certificate verifier | **closed** |
| R5.6 | Lean row-term XOR verification | **closed** |
| R5.7 | full MvPolynomial ideal-membership proof | **Boolean squarefree `maskProd_or` bridge closed; concrete named BJ quotient instantiation open** |
| R5.8 | fresh-variable renaming theorem for certificate | **target-renaming identity closed; certificate ideal transport open** |

## Rung 6 — all-L honeycomb closure

| ID | target | status |
|---|---|---|
| R6.1 | even-path cancellation | semantic theorem closed for the abstract relation |
| R6.2 | same-side NAE contradiction | **closed locally in Lean** |
| R6.3 | all-L PC degree ≤5 | conditional on the explicit MvPolynomial row-map instantiation |
| R6.4 | direct honeycomb degree measurement | not required if R5.7/R5.8 close; otherwise open |

## Rung 7 — field-independent support and width claims

| ID | target | status |
|---|---|---|
| R7.1 | support cardinality ≤ bag cardinality | **closed in Lean** |
| R7.2 | union support bound | **closed in Lean** |
| R7.3 | max block degree stays bounded | **closed in Lean** |
| R7.4 | bag-local derivation ⇒ PC degree ≤ bag size | support premise closed; actual derivation-locality premise open |
| R7.5 | GF(2)/GF(3)/R/SoS universal tw bound | open until R7.4 is instantiated correctly |

## Rung 8 — census, ceiling, and decomposition

| ID | target | status |
|---|---|---|
| R8.1 | Fable 410-core census | reported by Fable; not independently reproduced here |
| R8.2 | degree-six universal ceiling | **refuted by retained n=20 artifact; independent class/UNSAT recheck passed** |
| R8.3 | minimal-UNSAT block decomposition | open and load-bearing |
| R8.4 | degree combines by maximum across blocks | closed only as an abstract arithmetic premise |
| R8.5 | theorem explaining “why 6” | open; Fano-like hypothesis only |

## Rung 9 — reductions and external theory

| ID | target | status |
|---|---|---|
| R9.1 | DD2024 citation | **closed citation audit** |
| R9.2 | full DD2024 incidence/decoding map | open |
| R9.3 | equality-only substitution hypothesis | claimed externally; local transfer theorem requires it explicitly |
| R9.4 | Phelps–Rödl exact degree | unverified in this branch |
| R9.5 | Grohe–Marx exact representation theorem | unverified in this branch |
| R9.6 | ER-to-bounded-width impossibility | unverified as a formal theorem here |

## Rung 10 — hardware and emulation

| ID | target | status |
|---|---|---|
| R10.1 | one-bit/u128 128× local ratio | **closed** |
| R10.2 | exact op-count equality on finite anchors | **closed** |
| R10.3 | arbitrary-width emulation theorem | **pack/unpack and OR/AND commuting closed; full solver-state bridge open** |
| R10.4 | bare-metal/unikernel implementation | dependency-free Rust artifacts exist; OS-level release proof open |
| R10.5 | processor-proportional wall-clock theorem | conditional arithmetic bridges exist; full machine model open |
| R10.6 | actual word-level lane theorem | **closed in CodexGroupBS + Fable S380; 65 Rust pack/unpack widths** |

## Rung 11 — final complexity target

| ID | target | status |
|---|---|---|
| R11.1 | one complete polynomial algorithm for the NP-complete class | open |
| R11.2 | one universal lower bound against all algorithms | open |
| R11.3 | complete portfolio coverage theorem | open |
| R11.4 | final P=NP/P!=NP conclusion | open |

## Rung 12 — Fable S380/S381 integration

| ID | target | status |
|---|---|---|
| R12.1 | S380 pack/unpack Lean artifact | **closed by direct compile** |
| R12.2 | S380 hardware lane theorem | **closed by direct compile** |
| R12.3 | S381 quotient-1 anchor run | **closed for Fano/AG23 anchors and n=19 reproduction** |
| R12.4 | S381 n=20 degree-7 instance | **retained artifact; independent class/UNSAT recheck passed; degree-7 reducer result remains source receipt** |
| R12.5 | degree-7 unbounded family | open; one point is not a family |

## Rung 13 — S383 artifact and quotient correction

| ID | target | status |
|---|---|---|
| R13.1 | retain exact n=20 clause list | **closed: `artifacts/N20_DEGREE7_ARTIFACT.json`** |
| R13.2 | independently verify properness/pair-linearity/Δ≤4 | **closed in Rust** |
| R13.3 | exhaustive 2^20 UNSAT check | **closed in Rust** |
| R13.4 | verify exact incidence residual | **closed: `4n−3m=2`, not zero** |
| R13.5 | prove GF(2) Gram collapse mechanism | **closed in `fable/S383.lean`** |
| R13.6 | degree-7 family / Mod-3 encoding | **source 1-in-3/2-in-3 anchors rechecked; strict-DEG4 NAE compilation remains open** |

## Rung 14 — precise finite/practical/asymptotic distinction

| ID | target | status |
|---|---|---|
| R14.1 | named Boolean quotient `BoolQuot n` | **closed in `CodexGroupBU`** |
| R14.2 | quotient generators idempotent | **closed in Lean** |
| R14.3 | quotient renaming maps generators | **closed in Lean** |
| R14.4 | Boolean `Nat.lor` carrier bridge in named quotient | **closed as an idempotence instantiation** |
| R14.5 | one-bit information-theoretic space floor | **closed in `CodexGroupBW`** |
| R14.6 | round-robin/Levin share arithmetic | **closed as a conditional runtime theorem** |
| R14.7 | finite-horizon constant trap | **closed in `CodexGroupBX`** |
| R14.8 | bounded-width constructible subclass has linear bound | **closed given the width hypothesis** |
| R14.9 | superpolynomial growth excludes one uniform polynomial | **closed in Lean** |
| R14.10 | universal NP=P/P≠NP conclusion | **still open; finite/practical results do not alter the asymptotic quantifier** |

## Rung 15 — quantifier lattice and blueprint cost

| ID | target | status |
|---|---|---|
| R15.1 | finite-horizon sense | **closed and labeled vacuous** |
| R15.2 | uniform one-algorithm/all-sizes sense | **identified as the standard hard target** |
| R15.3 | fixed-depth self-modification | **closed: collapses to one description** |
| R15.4 | size-indexed family sense | **closed as strictly weaker quantifier order** |
| R15.5 | crossover threshold for mild exponentials | **closed as an exact inequality model** |
| R15.6 | bounded-structure subclass | **closed in arithmetic form** |
| R15.7 | blueprint-free versus blueprint-paid cut | **closed as a modeling dichotomy; convention choice remains with Jay** |
| R15.8 | bridge to standard TM statement | **negative direction free; positive direction needs uniformity and simulation** |
| R15.9 | full P/poly formalization | **open: finite advice/design encoding conditions still need to be added** |

## Rung 16 — official statement and alphabet scope

| ID | target | status |
|---|---|---|
| R16.1 | official one-machine/one-exponent/worst-case shape | **closed as a formal definition in S388** |
| R16.2 | raw family versus encoded non-uniform family | **closed as a hierarchy; raw family gets no P/poly label** |
| R16.3 | G1-paid equals the official target | **closed definitionally in S388** |
| R16.4 | unary alphabet subcase | **separately named; status remains open/unverified here** |
| R16.5 | official PDF source audit | **source downloaded; exact textual claim retained in S388 documentation** |

## Rung 17 — standard polynomial-calculus encoding audit

| ID | target | status |
|---|---|---|
| R17.1 | standard NAE rejecting-set generator has seven terms | **closed in `CodexGroupBZ`** |
| R17.2 | standard NAE generator degree is two | **closed in Lean** |
| R17.3 | retained BJ exporter uses the standard seven-term carrier | **closed by source/Lean carrier audit** |
| R17.4 | rerun every historical absolute degree table under that carrier | open |
| R17.5 | retain corrected n=20 degree table under standard encoding | **source v84 reports degree 6; Fano/AG23 anchors and d≤5 run checked locally; full d=6 replay remains open** |

## Rung 18 — decision-to-search witness extraction

| ID | target | status |
|---|---|---|
| R18.1 | self-reduction from decision to search | **closed in S390 Lean** |
| R18.2 | witness verification gate | **closed: 14/14 witnesses verified** |
| R18.3 | search overhead bound | **closed: linear number of decision calls** |
| R18.4 | universal search theorem for arbitrary decision procedure | **closed as a conditional self-reduction theorem** |

## Rung 19 — Property-B obstruction construction

| ID | target | status |
|---|---|---|
| R19.1 | Property-B frame for the target class | **closed as the correct classical interpretation** |
| R19.2 | minimum obstruction m(3)=7 / Fano uniqueness | **closed in source theorem/audited Lean reconstruction** |
| R19.3 | all-v Steiner UNSAT discriminant | **closed in source Lean/Rust artifacts** |
| R19.4 | cyclic all-k classification | **source branch reports exhaustive/structural closure; local import pending** |
| R19.5 | design-free critical obstruction at n=9 | **closed finite artifact** |
| R19.6 | infinite disconnected design-free family | **closed structurally; non-critical by construction** |
| R19.7 | critical merge preservation lemma | **open and highest leverage** |
| R19.8 | infinite connected critical family | **not closed; two-step chain verified, induction absent** |
| R19.9 | proof-system lower bound from critical family | **open; no automatic transfer to arbitrary algorithms** |

## Rung 20 — exact merge boundary calculus (Messages 228–230)

| ID | target | status |
|---|---|---|
| R20.1 | Hajós merge UNSAT half | **closed mathematically for the stated construction** |
| R20.2 | merged degree formula/cap | **closed; cap iff both identified degrees are 3 in the `{3,4}` range** |
| R20.3 | one-sided `Ext(H,e)` test | **closed as necessary but insufficient** |
| R20.4 | full second-deletion relational join | **closed abstractly in `CodexMergeCriterion` and matched 6,084 exhaustive candidates** |
| R20.5 | skip-position simplification | **closed in Lean for all four positions and both orientations** |
| R20.6 | criticality under 3-regular-side omission | **open universal theorem; 1,638 finite zero-failure cases** |
| R20.7 | safe rooted invariant for an infinite connected chain | **open** |
| R20.8 | universal linearity/connectivity/design-free merge lemmas | **open; finite data have zero failures only** |
| R20.9 | conditional chain size/degree arithmetic | **closed in `CodexMergeChainArithmetic`; existence/criticality remains separate** |
| R20.10 | reusable rooted donor-side join invariant | **closed abstractly in `rooted_safe_donor_join_criterion`; concrete inductive discharge remains open** |

## Rung 21 — audit/reproducibility of the criterion

| ID | target | status |
|---|---|---|
| R21.1 | direct Fable S431/S432 Lean replay | **closed: S431/S432 direct `lake env lean` PASS** |
| R21.2 | direct Fable v121/v122/v123 Rust replay | **closed: `rustc --edition=2021 -D warnings -O` PASS** |
| R21.3 | independent exact criterion executable | **closed: 6,084/6,084 comparisons, 0 mismatches** |
| R21.4 | criterion rooted audit | **closed: 18,381-job `CodexNewAxiomAudit` PASS** |
| R21.5 | clean-checkout replay with retained seed/artifact and failing canary | **closed for the exact Rust criterion: clean archive, normal exit 0, negative canary exit 101** |

## Rung 22 — low-connectivity literature check

| ID | target | status |
|---|---|---|
| R22.1 | verify Yue arXiv:2611.07856 scope | **closed from the abstract: recursive `λ≤2` 3-critical characterization via admissible Toft splits** |
| R22.2 | test whether Fano is in `λ≤2` | **closed negatively: exact cut audit gives `λ=3`** |
| R22.3 | test whether the n=9 witness is in `λ≤2` | **closed negatively: exact cut audit gives `λ=4`** |
| R22.4 | use the λ≤2 theorem to close this merge chain | **not applicable to the two base obstructions; open for a separately identified subfamily** |

## Immediate priority order

1. Instantiate the Boolean quotient map for the 225 rows in a named BJ
   `MvPolynomial`/idempotent carrier.
2. Prove fresh-variable renaming of that quotient certificate.
3. Use R6.1–R6.2 plus the quotient certificate to close all-L
   honeycomb-plus-NAE degree ≤5.
4. Retain and independently replay the n=20 degree-7 reducer result, then run
   n=22 and n=24 with exact clause artifacts.
5. Resolve whether Mod-3 Tseitin can enter strict-DEG4 under the 4n/3 clause
   budget without losing pair-linearity.
6. Attack R8.3, the decomposition lemma, with explicit minimal-UNSAT structure.

This ledger is the authoritative integrated rung list for the current public
preprint branch.
