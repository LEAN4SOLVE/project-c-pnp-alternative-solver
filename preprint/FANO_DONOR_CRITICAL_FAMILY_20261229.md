# An explicit Fano-donor family of critical Property-B obstructions

**Status (2026-12-29 UTC):** The semantic edge-criticality-preservation step is kernel-checked in `lean/ProjectC/CodexHajosCriticalityV2.lean`. The finite Fano profile certificates are kernel-checked in `CodexFanoDonorProfilesV2.lean`. The all-\(k\) structural class argument below is a mathematical proof, not yet a single Lean theorem about the concrete edge-list generator. The Rust generator checks its exact structural predicates for 65 successive sizes; direct exhaustive coloring confirms the first three merges through 25 vertices. None of these facts is a computational-complexity lower bound.

## Construction

Start with the seven-edge Fano plane \(H_0\). At each step choose a root \(r\) of the host: any degree-three vertex at step zero, and the unique degree-two vertex thereafter. Choose a host edge \(e=\{r,a,b\}\). In a fresh Fano plane choose \(f=\{x,c,d\}\). Delete \(e\) and \(f\), identify \(x\) with \(r\), and add \(\{a,b,d\}\). Thus the omitted freed vertex \(c\) belongs to the **Fano donor**, not to the host. `rust/hajos_uniform_generator.rs` implements this deterministic rule, always selecting the first root edge and a fixed Fano donor edge.

## The criticality theorem

Let \(H\) be any edge-critical non-2-colorable 3-uniform hypergraph. The merge above is edge-critical and non-2-colorable. This needs no degree, linearity, or connectivity assumption.

For non-colorability, every coloring of \(H-e\) makes \(e\) monochromatic, because otherwise it colors \(H\). The same holds for the punctured donor Fano. Their identified roots agree, hence \(a,b,d\) all have the root color, contradicting the new edge.

Delete a surviving host edge \(g\ne e\). Edge-criticality colors \(H-g\); this coloring satisfies the retained edge \(e\), so at least one of \(a,b\) differs from \(r\). Color the punctured donor with its root matching \(r\), which makes \(d=r\). The new edge is non-monochromatic. Delete a surviving donor edge instead. Color \(H-e\), making \(a=b=r\). The finite Fano profile certificate supplies a coloring after deleting both \(f\) and that donor edge in which the selected donor terminal \(d\ne r\). Again the new edge is non-monochromatic. Delete the new edge: color each punctured side with matching roots. This exhausts all edges. The precise semantic theorem is `ProjectC.fano_donor_merge_preserves_edge_criticality`.

**Why the earlier generic merge conjecture failed:** omitting a host-side freed vertex is not covered by this proof and can fail criticality. The Fano-donor side is special: its two-edge-deletion boundary relation separates either chosen freed terminal from the root for every second donor edge. The host-side condition follows automatically from criticality because the retained host root edge is NAE after another host edge is deleted.

## Class properties and an all-\(k\) structural induction

The construction adds six vertices and six edges per step, so \(n_k=m_k=7+6k\), and \(3m_k\le4n_k\) for every \(k\). It preserves properness and pair-linearity: both punctured inputs are linear, they share only the root, the host pair \(\{a,b\}\) belonged only to the deleted edge, and the other two pairs in the new edge cross between formerly disjoint sides.

At \(k=0\), every vertex has degree three. The first merge turns the root into degree four and the omitted donor vertex into degree two; all other vertices have degree three. Thereafter the chosen degree-two root becomes degree three, while the newly omitted donor vertex becomes degree two. The earlier degree-four vertex is untouched. Hence for every \(k\ge1\) the exact distribution is

\[
\#\deg 2=1,\qquad \#\deg 3=5+6k=n_k-2,\qquad \#\deg4=1.
\]

The incidence identity verifies it: \(2+3(n_k-2)+4=3n_k=3m_k\). The previous claim \(\#\deg4=k,\#\deg3=7+5k\) violates \(\sum_v\deg(v)=3m\) at every positive step and is withdrawn. Fable had already observed the missing degree-two vertex in S443/S451; the present correction establishes its stable transport through the degree-two-root rule.

Connectedness follows by induction. If a critical connected host became disconnected after deletion of \(e\), its deleted edge would have vertices in distinct components; flipping one component of a proper coloring of \(H-e\) would make \(e\) non-monochromatic, contradicting non-colorability. (A degree-one private vertex is also impossible in a critical obstruction, since it could be recolored.) Thus the punctured host is connected. The punctured Fano donor is connected, and the new edge joins the two sides.

There is no Fano or \(AG(2,3)\) subsystem for \(k\ge1\). The donor remainder has six edges and cannot contain Fano (seven edges) or \(AG(2,3)\) (nine vertices). The host side inherits the previous design-freeness. A design crossing between exclusive host and donor vertices would require every cross pair to occur in a block. The new edge covers only two such cross pairs. A seven-point Steiner subsystem crossing both sides has at least \(1\cdot5=5\) cross pairs; a nine-point one has at least \(1\cdot7=7\). Thus neither can cross. At \(k=1\), the host side is the punctured original Fano, so the induction starts.

This gives a uniform, explicit, infinite, connected family of proper, pair-linear, maximum-degree-four, edge-critical, non-2-colorable triple systems in the \(3m\le4n\) class. The proof of criticality is formalized; the structural argument is recorded here for consolidation into a single Lean edge-list induction.

## A quantitative limitation: the same chain has treewidth at most six

The construction itself supplies a tree decomposition of the **primal graph**. Start with one bag containing all seven Fano vertices. At each step choose an existing host bag containing the three vertices of the deleted host edge \(\{r,a,b\}\). Attach a cross bag \(\{r,a,b,d\}\) to that host bag, then attach a donor bag containing the seven donor vertices (with its root identified with \(r\)) to the cross bag. The cross bag covers the new edge, the donor bag covers every retained donor edge, and old bags cover all retained host edges. Every vertex's bags remain connected: the host interface vertices are in the attachment bag, and the donor interface vertices are in the donor bag. Bag sizes are at most seven, so **\(\operatorname{tw}(H_k)\le6\) for all \(k\)**. This is a mathematical all-\(k\) induction. `rust/hajos_treewidth6_witness.rs` independently constructs and validates the exact bags, tree edges, edge coverage, and running-intersection property for \(k=0,\ldots,64\) (129 bags at \(n=391\)).

Thus this family is not merely a hypothetical easy counterexample to the inference “infinitely many critical obstructions imply hardness”: **it is demonstrably a bounded-treewidth critical family**. A given width-six decomposition yields a linear-time dynamic program, up to a fixed \(2^7\)-scale bag factor. The family makes structural obstruction classification richer but moves no P-vs-NP lower-bound rung.

## Independent executable checks and the complexity boundary

`rust/hajos_uniform_generator.rs` checks the structural invariants and connectedness at \(k=0,\ldots,64\), reaching \(n=m=391\). `rust/hajos_treewidth6_witness.rs` verifies the explicit bounded-width decomposition at those same sizes. `rust/hajos_deg2_chain_v2.rs` independently enumerates all colorings and all single-edge deletions through \(n=25\), finding criticality at \(n=13,19,25\). These are cross-checks, not the proof of the all-\(k\) theorem.

An infinite critical family does **not** imply growing polynomial-calculus degree, proof size, circuit size, or runtime. The chain has a recursive construction and may be tractable by a specialized recognizer. Any P-vs-NP consequence would require a quantitative lower bound for a named model and a transfer theorem to arbitrary polynomial-time algorithms; neither is supplied here.
