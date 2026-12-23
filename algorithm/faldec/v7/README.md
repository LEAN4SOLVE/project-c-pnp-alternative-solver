# faldec v7 — the corrected block-state quotient
Date: 2026-12-23 · Ancestor: faldec v6 · Lean frame: §299

## Why this version exists
The ASI's Group AH/AI shipped a five-phase decider with Phase 2 = "delete every crossing clause
between strong blocks". **That rule is false.** Executed by this binary: with block `B = {x}` and
`x=y=z=0`, `u=v=1`, flipping `B` repairs `NAE(x,y,z)` and simultaneously breaks `NAE(x,u,v)`. The
ASI's own Lean theorem proves a true fact about **one** clause and does not license the deletion.

## The correct object
Give each block a flip bit `z_B`; the induced assignment is `a(v) ⊕ z(blk(v))`. Every clause is then
exactly one of:

| case | behaviour | cost |
|---|---|---|
| all three in one block | **invariant** (flip bit cancels) | discard |
| two in one block, pair disagrees | **tautology** | discard |
| two in one block, pair agrees | **XOR equation** `z(B) ⊕ z(B') ≠ a(vᵢ) ⊕ a(v_k)` | parity union-find |
| three distinct blocks | **residual signed NAE** on three flip bits | the hard part |

All four cases are proved in §299. One- and two-block crossings therefore discharge in near-linear
time by parity union-find; **the residue is exactly the three-block crossing hypergraph.**

## Measured on Fano under four block splits
| split | invariant | tautology | xor | residual | parity-consistent |
|---|---|---|---|---|---|
| all one block | 7 | 0 | 0 | 0 | yes |
| `{0,1,2}` \| rest | 1 | 0 | 6 | 0 | yes |
| three blocks | 0 | 0 | 5 | **2** | no |
| seven singletons | 0 | 0 | 0 | **7** | yes |

## Caveat, stated rather than buried
`parity-consistent = false` decides the **quotient** — the `2^(#blocks)` assignments reachable from the
base `a` by whole-block flips — **not the instance.** It is not a refutation of Fano. Reporting it as
one would repeat exactly the error this version was written to correct.

## Still missing, named
- **Block rigidity.** A single flip bit describes a block only when its internal solution set is one
  orbit under global complement. Strong connectivity does not give that. Without it the quotient needs
  `Sol(B)/complement` per block, not one bit.
- No bound here on the worst-case number of quotient blocks.
