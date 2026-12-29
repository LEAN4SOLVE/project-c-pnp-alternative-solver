# Fable Messages 228–229 — merge criterion integration

**UTC-first:** 2026-12-28.  Source branch audited at
`origin/fable/s350-s367-integration@1658f04`.

## What the new source reports

Fable's §431 classifies 10,404 Hajós-type candidates.  Among candidates whose
identified vertices both have degree 3 (the exact degree-cap condition), the
counts are:

| pair | candidates | criticality failures |
|---|---:|---:|
| Fano + Fano | 1,764 | 0 |
| Fano + witness | 1,512 | 63 |
| witness + Fano | 1,512 | 63 |
| witness + witness | 1,296 | 108 |

The UNSAT half is a genuine Hajós argument: deleting a critical edge forces
that edge monochromatic in every proper colouring of the remainder; after the
identification, all four freed vertices have the identified colour, so the new
edge is monochromatic.  The degree calculation is exact:
`d_merged(w) = (d_X(u)-1)+(d_Y(x)-1)`, hence within the `{3,4}` range the cap 4
holds exactly when both identified vertices have degree 3.

Fable's §432 then tabulates the residual by the omitted freed vertex.  The
failure rates split as 0, 1/18, or 2/18.  Omitting from a 3-regular side had
zero failures in 1,638 tested candidates.  This is a **conjectural safe
sub-rule**, not a theorem; the data are finite.

## Independent exact criterion produced here

The first version of the boundary proposal was too coarse: checking only
`Ext(H,e)` for each deleted edge loses the second deletion and the selected
new-edge coordinate.  The exact object is a relational join.

For a deleted edge profile `p=(u,a,b)` and `q=(x,c,d)`, with `u=x` after
identification, define

```
Join_skip(RX, RY, s) :=
  ∃ p q, RX(p) ∧ RY(q) ∧ p.u = q.x
      ∧ NAE(select([p.a,p.b,q.c,q.d], omit=s)).
```

For every `f ∈ E_X \ {e_X}`, use `RX = Ext(X−e_X−f,e_X)` and
`RY = Ext(Y−e_Y,e_Y)`; for every `g ∈ E_Y \ {e_Y}`, use the symmetric
relations.  The merged system is critical iff all of these joins are
nonempty (the new-edge deletion is automatically colourable).  This is an
exact finite criterion, not the one-sided `Ext(H,e)` test.

### Lean closure

`lean/ProjectC/CodexMergeCriterion.lean` proves, over the Boolean profile
carrier and without a concrete hypergraph assumption:

* forced constant extensions make every merge join empty;
* with the Y relation constant, omitted positions 0 and 1 reduce exactly to
  `p.u ≠ p.b` and `p.u ≠ p.a` respectively;
* omitted positions 2 and 3 reduce exactly to a nonconstant X profile;
* the symmetric Y-side reductions for omitted positions 2 and 3.

The rooted audit imports these theorems.  This is the precise algebraic reason
that the omitted side can matter.

### Exhaustive executable cross-check

`rust/merge_boundary_criterion.rs` independently enumerates all 6,084
both-degree-3 candidates from Fano/Fano, Fano/witness, witness/Fano, and
witness/witness.  It computes the join criterion and compares it with direct
exhaustive 2-colouring plus edge-deletion criticality:

```
Fano+Fano:          1764 tested, 0 mismatches
Fano+witness:       1512 tested, 0 mismatches
witness+Fano:       1512 tested, 0 mismatches
witness+witness:   1296 tested, 0 mismatches
total:              6084 tested, 0 mismatches, exact=true
```

This closes the **criterion**, not the general preservation lemma.  It also
corrects the interpretation of `v123/ext.rs`: that program's first test is a
necessary boundary observation, but it is not sufficient by itself; the full
second-deletion join is the sufficient-and-necessary object.

## Source verification

Direct checks from the Fable branch:

* `lean/fable/S431.lean`, `S432.lean`: direct `lake env lean` PASS;
* `v121/hajos.rs`, `v122/whyfail.rs`, `v123/ext.rs`, `v123/skip.rs`:
  `rustc --edition=2021 -D warnings -O` PASS;
* our exact criterion Rust executable: `rustfmt --check` PASS and the 6,084
  candidate comparison above PASS.

## Status after this integration

* UNSAT preservation: proved for the stated merge rule.
* degree cap: exact iff condition in the stated degree range.
* boundary criterion: exact abstract relation calculus, with executable
  agreement on all tested both-degree-3 candidates.
* criticality under the 3-regular-side omission rule: still a concrete
  preservation theorem to prove; 1,638 zero-failure cases are evidence, not a
  universal claim.
* infinite connected critical family: still open; the 7→13→19 chain is finite
  verification, not induction.

## Additional arithmetic closure

`lean/ProjectC/CodexMergeChainArithmetic.lean` proves the conditional size
and degree-count recurrences for a Fano-donor chain: if each proposed merge is
valid, `n_k=m_k=7+6k`, exactly `k` degree-4 vertices and `7+5k` degree-3
vertices, and the density slack is `4n_k-3m_k=7+6k`.  This explains why
irregularity accumulates by one degree-4 vertex per merge; it does not prove
that the criticality predicate survives every merge.
