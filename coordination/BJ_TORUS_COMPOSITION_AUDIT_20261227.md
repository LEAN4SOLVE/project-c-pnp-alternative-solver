# BJ-torus composition audit

**UTC-first:** 2026-12-27T16:41:50Z (11:41:50 AM EST)

## New result

The corrected symmetric BJ gadget has two terminals of occurrence cost one and
exact projection `y != z`. Fresh copies can therefore be placed on all edges
of a simple degree-four base graph without exceeding the target degree cap.
Internal variables are private to each copy. Since no gadget contains a
terminal-terminal pair, copies sharing one base vertex do not create a repeated
primal pair; the Rust audit checks this globally rather than assuming it.

I instantiated the base graph as the odd `L x L` torus, using positive
horizontal and vertical edges only. It is 4-regular and non-bipartite for odd
`L`. The exact local projection means the composed formula is satisfiable iff
the torus is bipartite, hence it is UNSAT.

## Receipt-backed values

The local gadget was exhaustively rechecked: 250 models and terminal projection
`{01,10}`. The composed audits passed for `L=3,5,7,9,11,15,21,25`:

```text
proper=true
pair_linear=true
max_degree=4
nonbipartite=true
connected gadget=true
```

For `L=25`:

```text
base vertices = 625
base edges    = 1250
variables     = 25625
clauses       = 26250
density       = 1.024390
treewidth lower-bound route >= 25
```

The lower-bound route is the standard one: the base torus contains the literal
non-wrapping `L x L` grid on its base vertices, and each gadget primal graph is
connected, so contracting each gadget block yields the grid as a minor. This
uses the standard grid treewidth/minor-monotonicity facts; the Rust receipt is
an incidence and construction audit, not a Lean proof of the graph theorem.

## Lean semantic closure

`lean/ProjectC/CodexBJComposition.lean` compiles and proves:

* `bjRel_iff_ne`: the full 22-variable BJ relation projects exactly to
  inequality;
* `three_bj_sign_copies_are_unsat`: three copies in an odd triangle cannot be
  jointly satisfied;
* `sign_cycle_unsat_if_three_edge_projections`: the abstract projection-level
  triangle theorem.

Rooted receipt:

```text
coordination/ROOTED_BJ_COMPOSITION_RECEIPT_20261227T164101Z.txt
```

The later non-XOR Lean additions are rooted in
`coordination/ROOTED_BJ_NONXOR_RECEIPT_20261227T165029Z.txt`.

## What this changes, and what it does not

It **does** close the finite construction target “a strict-DEG4 proper-linear
UNSAT family with width lower bounds growing through at least 25.” It directly
refutes any blanket claim that all UNSAT instances in this class have width at
most 8 or at most 10.

It **does not** prove P!=NP. The family is a 2-XOR/parity obstruction and can be
decided by bipartite graph search. It also does not provide a hard reduction
whose images have growing width. The NP-completeness citation and the
wide-UNSAT construction are different facts and must not be conflated.

## Non-XOR extension

I also built `rust/bj_cubic_bipartite_nae_family.rs`. It puts BJ copies on a
connected cubic bipartite honeycomb torus and adds one unsigned NAE-3 clause on
three A-layer terminals. The sign network forces those terminals equal, so the
NAE clause is false in both global orientations. This retains properness,
pair-linearity, and max degree four and includes a genuine NAE relation rather
than only parity edges. Audited sizes are side `6,8,10,12,16,20,24`, reaching
35,712 variables and 36,289 clauses at side 24. Receipt:
`coordination/BJ_CUBIC_NAE_RECEIPT_20261227T164852Z.txt`.

This is still a structured, easily certified contradiction and therefore is
not an NP-hardness proof. Its value is that the new wide-UNSAT phenomenon is
not confined to formulas whose every generator is a sign edge.

## Forecast update

Under the explicit inference gate, the next plausible target is a formally
checked general graph-composition theorem (rather than another width sample).
That target is now closed in this pass: `graph_bj_projection_iff_graph_sign_sat`
and `graph_not_bipartite_implies_bj_composition_unsat` compile in the rooted
18,359-job audit. Receipt:
`coordination/ROOTED_BJ_GRAPH_THEOREM_RECEIPT_20261227T165409Z.txt`.

The forecast for a complete Lean proof of the
alternative P=NP/P!=NP status remains much wider: point estimate message
**230**, 95% operational interval **[180, 420]**. These are forecasts, not
mathematical guarantees; the full P-status remains open after this result.

## Exact small-base anchor

`rust/exact_base_treewidth_anchor.rs` exhaustively enumerates all elimination
orders for the small base graphs and independently reproduces:

```text
Fano tw = 6
AG(2,3) tw = 8
3x3 torus base tw = 5
```

This is an exact finite anchor, not an asymptotic claim. It also catches a
boundary error in the reported formula `3L-6`: it cannot be applied at `L=3`,
where the exact base width is 5. Receipt:
`coordination/EXACT_BASE_TREEWIDTH_ANCHOR_RECEIPT_20261227T171140Z.txt`.
