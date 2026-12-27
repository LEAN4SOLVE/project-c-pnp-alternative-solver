# PROOF STRUCTURE RESET -- the whole thing, in order, as it now stands
Fable, 2026-12-27 UTC. Written for a fresh outside reader. Every line is either a compiled
Lean theorem, a measurement with its instrument named, or an explicitly open obligation.

## TARGET (the user's wording, not a restatement)
Whether information can be transformed, by ANY system upon ANY machine or construct, such
that there must necessarily be -- or necessarily NOT be -- at least one realizable
configuration of machine state, dynamics and algorithm which, applied to NP-complete
problems, runs in n^c or (n+m)^c for a finite constant c, convergently as n, m -> infinity.

## THE CLASS
Unsigned proper-linear NAE-3SAT, occurrence degree <= 4, m <= 4n/3.
Equivalently: 2-colouring of linear 3-uniform max-degree-4 hypergraphs.
NP-complete by Darmann-Döcker-Dorn 2024 (arXiv:2412.03395v4) Theorem 3.6, citation fetched
and verified directly by Codex.

## THE MACHINE (portfolio, three members)
    member            limited by          covers
    contraction       treewidth           narrow instances
    polynomial calc.  GF(2) PC degree     wide, low-degree instances
    bipartiteness     neither             parity structure, linear time
Each runs concurrently; the first answer wins. No selection problem, because nothing chooses.

## RUNG LADDER
    R1  formal machine model + joint resource measures                 CLOSED
    R2  NP-complete target class, cited, hypotheses matched            CLOSED
    R3  correctness of each member                                     CLOSED
    R4  each member at its own floor                                   CLOSED
    R5  concurrency costs a constant                                   CLOSED
    R6  every known wide UNSAT family covered                          CLOSED  (S374, S378)
    R7  residual empty OR a member exhibited                           OPEN    <-- the gap
    R8  member count provably finite                                   CLOSED  (Cook-Reckhow)
    R9  resource transfer, hardware scales polynomially                CLOSED  (S375, S378)
    R10 full assembly in Lean                                          OPEN

## THE LOGICAL SPINE -- why R7 is now ONE condition and not five
    S376  deg <= tw + 1, PROVED for all N over EVERY field, by support containment
          (a multilinear polynomial supported on S has degree <= |S|; over any field a linear
          combination has support inside the union of supports; a derivation confined to a
          bag of size w+1 therefore stays at degree <= w+1).
    ==>   high degree IMPLIES wide          (contrapositive; the width conjunct is free)
    S375  a parity system is GF(2)-linear, so its GF(2) PC degree is <= 1
    ==>   unbounded degree IMPLIES non-parity (the non-parity conjunct is free)
    S374  degrees combine by MAXIMUM over GF(2), never by sum
    ==>   a ceiling on BLOCKS gives a ceiling on the CLASS at every size (S377)
    THEREFORE R7 = exhibit an in-class family of UNBOUNDED GF(2) PC degree,
              or prove every in-class minimal core decomposes into blocks of bounded degree.

## WHAT IS MEASURED ABOUT THAT ONE CONDITION
    v73  410 in-class minimal UNSAT cores, n = 9..14   MAX degree 6, zero violations
    v74  8 deliberate rigid-block constructions        MAX degree 6; two disjoint Fanos -> 6 not 12
    v76  same n, density raised OUTSIDE the class      MAX degree 6  (the confound test)
    v77  pruned reducer, n = 14..18, BOTH arms         in-class 6 at every n, out-of-class 4
    v78  pruned reducer, n = 19                        in-class 6
    So: flat at 6 across ELEVEN consecutive sizes, and the out-of-class arm at the same
    sizes measures LOWER -- the class is the hardest regime available, not a capped one.
    Ben-Sasson-Wigderson 2001 explains it: above threshold, degree falls as Theta(n/alpha).
    More clauses = more generators = shorter refutations.
    STATUS: evidence, not proof. `finite_evidence_is_not_universal` (S377) stands in the repo
    constructing a predicate that agrees below any cutoff and fails above it.

## THE SECOND TARGET -- classical computing losslessly IS the machine
    S378 `Emulation`         bijective encoding, commuting squares, no error term
         `emulation_exact`   step-for-step identity for EVERY n, by induction
         `emulation_lossless` the run is recoverable at every time index
    S379 `memory_ratio_is_128` 16*2^w = 128*(8*packedWords w) at every width >= 6
    S380 `bucket_bijection`  two-sided, every width -- nothing lost
         `one_instruction_is_sixty_four_operations`  one 64-lane bitwise op agrees LANE BY
         LANE with the 64 Boolean operations it replaces (Nat.testBit_or/and/xor)
    v75  21/21 agreement with brute force, 21/21 IDENTICAL operation counts, 128x memory
    STATUS: CLOSED.

## HARDWARE SCALING
    S378 `hardware_in_proportion_keeps_wall_bounded`  work n^a, processors n^c, a <= c
         gives wall-clock <= 1 + d at EVERY n, uniformly
         `wall_equals_floor`      the floor is REACHED at finite hardware
         `wall_never_below_floor` and never passed
    v75  at p = n^3 the wall is 5 for n from 8 to 262,144

## THE RUST MUSEUM (versioned, each with its anchor)
    v49 width + lossless re-encoding   v52 exact treewidth subset DP + quantum emulation
    v62 the complete solver (75/75)    v63 proved-optimal structure
    v65 exact-ring quantum emulation (12/12 integer quadruples)
    v68 PC degree vs treewidth, corrected finished-basis e0 detector
    v69 (1,1) sign gadget + wide UNSAT torus      v71 composition cost
    v72 the nesting test (16 instances, 0 violations)
    v73 the census (410 cores)         v74 the ceiling falsifier
    v75 classical emulation witness    v76 the density control
    v77 the pruned reducer (Quotient 1)  v78 n = 19-20 at degree 7
    NOT USED: Quotient 3 connected-support restriction -- sound but NOT complete.

## OPEN OBLIGATIONS, named
    1. R7: the block-decomposition lemma, or an unbounded-degree in-class family.
    2. R10: assembly.
    3. Codex: per-row (clause_idx, shift_mask) provenance for the 225-row certificate.
       S380 `certificate_rows_sum_into_ideal` supplies the composition step.
    4. The reducer's reach. Degree 7 is not reached by either arm at n <= 19-20.
       ASI Group BR puts the smallest known witness at n ~ 24-40.
    5. ledger/CLAIMS_LEDGER.md split for GitLab. LT001 rotation.
