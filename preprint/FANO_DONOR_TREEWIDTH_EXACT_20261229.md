# Exact treewidth of the deterministic Fano-donor chain

**Mathematical result:** for the explicit chain \(H_k\) defined in `FANO_DONOR_CRITICAL_FAMILY_20261229.md`, the primal graph has **treewidth exactly six for every \(k\ge0\)**. The upper-bound decomposition was given there. The lower bound is a *minor*, not a preserved clique. An all-\(k\) formalization of the minor construction in Lean remains to be written.

## Upper bound

The base Fano graph has one seven-vertex bag. Every step attaches a four-vertex cross bag \(\{r,a,b,d\}\) and a seven-vertex donor bag to a host bag containing the deleted host edge. This is a valid tree decomposition of width six for every \(k\), with \(1+2k\) bags. `rust/hajos_treewidth6_witness.rs` independently verifies coverage, bag-tree connectivity, and running intersection through \(k=64\).

## Lower bound: a minor preserved at every merge

The base Fano primal graph is \(K_7\), because every pair of its seven vertices occurs in a line. Consider one merge \(H_k\to H_{k+1}\) that deletes host edge \(\{r,a,b\}\), adds a fresh punctured Fano donor, and replaces the edge by \(\{a,b,d\}\), where \(d\) is a donor vertex. In the primal graph of \(H_{k+1}\), contract the **connected** branch set consisting of \(r\) and all six fresh donor vertices into \(r\); leave every other old host vertex as a singleton branch set. The punctured Fano donor is connected: its root meets four of its other vertices, and the remaining two meet those four.

All old host primal adjacencies except the three pairs of the deleted edge survive unchanged. The replacement triangle supplies \(a-b\), \(a-d\), and \(b-d\); after contracting donor vertex \(d\) into the root branch set, these become the deleted pairs \(a-b\), \(a-r\), and \(b-r\). Hence **\(G_k\) is a graph minor of \(G_{k+1}\)**. By induction, \(K_7=G_0\) is a minor of every \(G_k\). Treewidth is minor-monotone and \(\operatorname{tw}(K_7)=6\), so \(\operatorname{tw}(G_k)\ge6\). Combining the bounds gives \(\operatorname{tw}(G_k)=6\).

## Why the superficially simpler argument is false

The ASI's Group BZ asserted that the original \(K_7\) remains a **subgraph** at every step. It does not: the first merge deletes one Fano edge, and its three vertex pairs occur nowhere else in that Fano because it is pair-linear. The correct invariant is the \(K_7\) **minor** above. Group BZ's Lean theorem takes `h_contains_K7 : 6 ≤ tw_Hk` as a hypothesis and applies `le_antisymm`; it does not establish that hypothesis.

`tools/hajos_tw13_exact_20261229.py` provides an independent finite check on the deterministic first merge: its 13-vertex primal graph has a \(K_6\) but **no \(K_7\) subgraph**; exhaustive elimination search finds no width-five order (29 states) and exhibits a width-six order. This supports the corrected proof mechanism without replacing the all-\(k\) minor argument.

**Complexity consequence:** exact constant treewidth confirms the family is a tractable structural obstruction family, not a source of unbounded-width hardness. It cannot establish P≠NP.
