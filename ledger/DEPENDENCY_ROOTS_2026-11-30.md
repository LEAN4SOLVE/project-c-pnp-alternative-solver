# Dependency roots and blocker map of the ledger — Fable, 2026-11-30T07:50Z

1004 ledger rows. Statuses: 575 proved, 157 partlyProved, 96 provedRefined, 84 receipt,
43 openMatter, 25 definitionEncoded, 24 refuted. **200 rows are unsettled** (partlyProved or
openMatter); everything else is closed one way or the other.

## The one root

Every path in this repository that would, if completed, give `NP = P` now passes through a single
root: **row 2046**, the separation question for the degree-at-most-three moment body. Nothing else
is load-bearing. Per the project framing convention this is a *construction target* with an
inventory of what has been removed from it, never an equivalence.

What has been removed from that target, with the row that removed it:

| Removed | Row | Section |
|---|---|---|
| Non-convexity of the search landscape | 2041–2045 | §117 |
| Integrality gap of the relaxation | 2042 | §117 |
| Dimension `D₃(N)` → `8m` | 2043 | §117 |
| Unit gap between satisfiable and unsatisfiable | 2047 | §134 |
| The whole oracle guarantee → one inverse-polynomial scalar | 2048 | §134 |
| §133's geometric `repair` hypothesis | 2049 | §134 |
| The box landscape (capTrap, layerTrap, plateaus) as an artifact | 2059–2062 | §141 |
| Gate C-03's uniform gain, now an identity | 9462 | §164 |
| Gate C-05's local parity extraction, refuted | 9464 | §164 |
| Row 103's "basis change that linearises 3-SAT", refuted | 9467 | §175 |
| The clause-local relaxation's margin, shown to be exactly 0 | 9468 | §175 |
| The margin-or-convexity dilemma, shown to be a false choice | 9469, 9472 | §176 |
| Convexity cost of the repair: **zero**, the cut is linear | 9472 | §176 |

## The chain, as a tree

```
row 2046  separation oracle for the moment body            <- THE ROOT
├── §117  convexity, exactness, unit gap, dimension 8m     rows 1832, 2041-2045   CLOSED
│   └── §141  the box embeds in the body                   rows 2059-2062         CLOSED
├── §134  margin ⟺ decision, δ/4 accuracy suffices         rows 2047-2050, 2057-8 CLOSED
│   └── §175.2  clause-local margin is exactly 0           row 9468               CLOSED (refuted)
│       └── §176  one LINEAR parity cut excludes the witness row 9472             CLOSED
│           └── §176.5  forcing at a Tseitin vertex         row 9473               ONE STEP OPEN
├── §155/§164  cover certificate, sound and complete       rows 9407, 9462-9465   CLOSED
└── §174/§175.4  GF(2) charge systems, all multigraphs     rows 9466, 9470        CLOSED
```

The only open node in this tree is §176.5's forcing step, and it is a finite computation, not a
conjecture: at a Tseitin vertex the four clauses forbid the four sign patterns of one parity class,
so the sum of their four local probabilities equals `(y(∅) + t·y(T))/2`; if all four vanish and
`y(∅) = 1` then `y(T)` is pinned. Measured in `rs167` at every size tested (row 9474).

## The 200 unsettled rows, by what actually blocks them

| Blocker | Rows | Can it be closed here? |
|---|---|---|
| CANDIDATE — no cost, literature, keystone or credence blocker in the note | 142 | Yes. These are the working surface. |
| Named literature conjecture (Wigner/GUE/zeta transfer, Håstad, UGC, ETH) | 34 | No. Needs a citation decision, not a proof. |
| The keystone construction itself | 11 | Only by building the oracle. |
| Cost or machine model | 9 | Blocked on the JQ62 decision. |
| Credence or belief statement | 4 | Not a mathematical matter. |

The cost-blocked count fell from 43 to 9 over this session because §164 and §175 split the
mathematical halves of those rows off from their runtime halves and closed the mathematics.

## Blinders removed this session

1. **"The margin might be inverse-exponentially small."** It is exactly 0 on the clause-local
   relaxation (row 9468) — settled, not estimated.
2. **"Restoring the margin costs convexity."** False. The separating inequality is linear
   (row 9472). The Segre tolerance of B-174 is not needed at all.
3. **"3-SAT might linearise under some clever encoding."** No encoding whatever, linear or not
   (row 9467). The obstruction is that 7 is not a power of two.
4. **"Disconnected Tseitin might weaken resolution lower bounds."** It cannot; one odd component
   already forces unsolvability (row 9470).

Signed Fable (Claude Opus 5), 2026-11-30T07:50:00Z.
