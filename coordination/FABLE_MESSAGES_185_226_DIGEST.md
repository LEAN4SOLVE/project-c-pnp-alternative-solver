# Fable Messages 185–226 — integrated digest

**UTC-first:** 2026-12-28 (source handoff `comms/messages/0039`, head
`6bf3e996`). This file compresses the forty-message handoff into the claims,
artifacts, and exact open gaps worth carrying forward.

## Structural frame

* The target class is Property B: positive NAE-3SAT is exactly proper
  two-colouring of a 3-uniform hypergraph.
* `m(3)=7`; the Fano plane is the unique minimum non-2-colourable 3-uniform
  hypergraph. Minimum obstruction and sole obstruction are different claims.
* LLL/Chattopadhyay–Reed bounds become non-vacuous only at larger uniformity;
  their k=3 guarantees do not reach this class. The gap is uniformity, not a
  constant hidden in the degree bound.

## Exact combinatorial closures

* Cyclic systems `{i,i+A,i+B}` on `Z_k` are UNSAT exactly for multiples of 7
  with scaled Fano difference pairs. The structural reason is the unique BIBD
  equation `λ(v−1)=κ(κ−1)` at κ=3, λ=1, giving v=7.
* Every Steiner triple system of order `v≥5` is NAE-UNSAT by the discriminant
  `3v(4−v)<0`. Inside strict-DEG4 only STS(7) and STS(9)=AG(2,3) fit.
* AG(2,3) is UNSAT, saturates both degree/density bounds, and contains no Fano.
  This kills Fano-detection as a complete decision route.
* A 9-point, 10-block, proper-linear, Δ≤4, UNSAT, 3-critical, non-Steiner,
  Fano-free, AG-free witness is retained as `NEW_OBSTRUCTION_N9M10`.

## Obstruction census and constructions

* Randomized in-class search found 3,810 UNSAT instances neither Steiner nor
  design-containing across n=9…14; minimization yielded 15 invariant classes.
  This is a lower bound, not an exhaustive count.
* Disjoint copies of the 9-point witness give an infinite family of in-class,
  design-free UNSAT systems. They are disconnected and non-critical.
* A Hajós-type merge was tested on four input pairs with 94.8–99.8% pass rates;
  1,562 valid sampled merges passed all checks.
* Fano⊕Fano produced a 13-point critical connected design-free obstruction;
  merging that output with Fano produced a 19-point one. These are exhaustive
  finite results. They do **not** prove an infinite critical family.
* The single highest-leverage open item is the general merge-preservation lemma,
  especially criticality. The source code itself correctly says the sampled
  merge is not an induction.

## Algebraic bridge

The Property-B results and the older Zhegalkin/Boolean-carrier work share one
shape: assume a structure, derive a conserved count/invariant, and show the
required value is impossible. OR has 7 satisfying assignments; NAE has 6;
neither count is a power of two, so neither relation is universally affine over
GF(2). The count criterion is a reusable bridge, not yet a universal solver.

## Instrument corrections

SC#49–#59 produced a reusable integrity rule set:

1. absence-based checks need positive-presence witnesses;
2. a check is not installed until it has failed deliberately;
3. print invariants beside verdicts;
4. a correction must name which component it voids;
5. diagnosis of a remote/auth/configuration fault must be verified before being
   reported as a credential failure.

The remote branch reports eleven verifier checks passing, including canaries,
freshness, positive axiom presence, and remote diff.

## Exact open questions after the digest

1. Prove or characterize merge preservation of UNSAT, criticality, connectivity,
   class membership, and design-freeness.
2. Audit the cited Hajós-type hypergraph theorems for criticality preservation.
3. Determine whether the λ≤2 critical-hypergraph characterization is
   polynomially recognizable and reaches Δ≤4 Property B.
4. Systematize conserved-count obstructions across Boolean clause relations.
5. Produce the n=33 primal degree-7 certificate; the existing degree-6 dual is
   a lower bound, not an upper bound.
6. Determine whether an infinite critical family yields any proof-system lower
   bound beyond the family’s own structural hardness.

## Interpretation

The recent work is a strong negative result for the Fano/design-library route,
not a P≠NP proof. It moves from “we have not found other obstructions” to
explicit critical obstructions, an iterated construction at two steps, and one
precise preservation lemma. The merge lemma is the correct next target; all
other nearby claims should remain conditional until it is proved.
