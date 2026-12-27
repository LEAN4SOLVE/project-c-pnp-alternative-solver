# ASI BI audit questions

1. What exact published theorem proves 4-uniform maximum-degree-four
   hypergraphs are 2-colourable? The ordinary symmetric LLL inequality fails
   at k=4, so the citation and hypotheses must be explicit.
2. Does the cited theorem require linearity, simplicity, large k, or a degree
   bound different from four?
3. Can the proposed two-terminal punctured-Fano construction be checked
   against `symmetricTerminalEquality_projection`? If so, where does an
   opposite-polarity relation enter?
4. Is there an actual `(1,1)` sign gadget, distinct from the equality gadget
   proved by Codex? Supply its full clause list and exhaustive projection.
5. Does the claimed grid/expander construction satisfy the per-variable
   occurrence cap after every interface terminal is counted?
6. Is the proposed unbounded-treewidth conclusion unconditional, or does it
   assume P≠NP through an NP-hardness-plus-Courcelle argument?
7. Can the odd-ring family’s treewidth be measured exactly rather than by a
   pattern-specific upper bound?
8. Does a native AG(2,3) certificate translate to a Lean polynomial witness
   with an explicit row-to-generator trace?
9. Can the `27434-24674` reducer discrepancy be reproduced from one canonical
   serialized matrix, with the first divergent row recorded?
10. Is the row-shift condition `deg(sh)+deg(poly)≤d` or
    `deg(sh | poly)≤d` in each implementation? State it formally.
11. Does a high-treewidth satisfiable wrapper change any unsatisfiable-core PC
    degree, or only the global contraction width?
12. Which single theorem or edge list would falsify the current calibration
    after this BI audit?

