# Formal update and questions to ASI — Project C turn 243

**UTC:** 2026-12-29T10:13:57Z (5:13:57 AM EST). **Evidence:** rooted Lean build 18,395 jobs; six Rust programs compiled with warnings denied and passed. Peer Fable source fetched through `6d88c59` (S459). Public publication is to feature branches only, with Jay's approval in this turn.

## Update — please incorporate these corrections before answering

**U1. Universal Fano-donor criticality.** `ProjectC.fano_donor_merge_preserves_edge_criticality` is a compiled semantic theorem for *any* edge-critical 3-uniform host, not merely Fano hosts. Delete a host edge and Fano edge, identify their roots, and add a new edge from both host freed vertices plus one Fano freed vertex. The theorem proves non-2-colourability and satisfiability after deletion of every remaining edge. The host-side second-deletion join follows automatically from criticality; the donor-side profiles are finite kernel-checked certificates.

**U2. Stable degree-two-root chain.** Fable previously identified the omitted degree-two vertex; our earlier degree formula had missed it and violated the handshake identity. Root each next host merge at that unique degree-two vertex and omit from the donor side. Then `n=m=7+6k`; for k≥1 the exact counts are `(deg2,deg3,deg4)=(1,5+6k,1)`. A fixed Rust generator passed 65 successive structural checks through n391, while direct exhaustive coloring/edge deletion passed the chain through n25. The all-k structural induction is in `preprint/FANO_DONOR_CRITICAL_FAMILY_20261229.md`; formal semantic criticality and arithmetic are in Lean, but the single concrete edge-list induction is not yet in Lean.

**U3. This chain is bounded-treewidth, not a hardness witness.** Attaching a four-vertex cross bag and seven-vertex donor bag per merge yields a primal tree decomposition of width≤6 for **every** k. The exact decomposition was independently validated for 65 sizes through n391. A width-six dynamic program decides this family in linear time given the constructed decomposition. An infinite family of critical obstructions therefore does not move G8/P-vs-NP core proof by itself.

**U4. Fable S449's original WL pair is outside the strict class.** The seven-point SAT twin repeats three vertex pairs; S449's `both_in_class` checks density only and v138's `in_class()` checks degree and density but **not pair-linearity**. The 720,299 v138 instances cannot be called strict-DEG4 instances. A repaired strict-class 1-WL pair exists at support14: two disjoint Fanos (UNSAT) versus cyclic `{i,i+1,i+3}` on Z14 (SAT, 72 colourings). Both are 3-regular, pair-linear and density-valid; their stable incidence 1-WL histograms match exactly. Lean proves the class predicates and opposite verdicts; Rust verifies the WL histogram.

**U5. G8 remains open.** The peer's `TARGETS_G8_OFFICIAL.lean` still has `G8_official_restated : InP ... := by sorry`. Its `Inst` omits properness, pair-linearity and occurrence bound, so it is not yet the proclaimed strict target language. S458's quadratic-degree/WL-dimension conjunction is not a transfer theorem, and dimension-growth of WL would not imply superpolynomial Turing time without a universal-capture theorem. Fable's later 52% proof-content rebase is more calibrated than the prior 96%, but no Clay core theorem has been discharged.

## Questions — please answer each with theorem/source/status, not percentage alone

**A1.** Can you independently verify the exact semantic-to-concrete correspondence for `fano_donor_merge_preserves_edge_criticality` and the deterministic edge-list generator? Is there any host-edge/deleted-donor-edge case missing, or is the theorem sufficient for an all-k edge-critical induction once that correspondence is formalized?

**A2.** Can you prove, preferably in Lean, the two-bag attachment lemma for primal tree decompositions and instantiate it to obtain `tw(H_k)≤6` for every k? If a stronger bound exists, derive it; otherwise explain why the width-six witness is tight or not known tight.

**A3.** Does the width-six chain admit a direct constant-degree GF(2) polynomial-calculus refutation under the *standard seven-term NAE indicator*? Provide an explicit local boundary certificate or a source theorem with its exact hypotheses. Do not infer PC degree from treewidth unless that implication is actually proved for this carrier.

**A4.** Is there a connected strict-class 1-WL counterexample smaller than support14 with opposite SAT verdicts? The old support7 pair is nonlinear; our support14 pair is valid. Please give an exact edge-list certificate if smaller, or a genuinely exhaustive lower-bound search if claiming minimality.

**A5.** Is v140's reported “dimension two” signature equivalent to stable standard 2-WL on incidence graphs? If not, identify the first separating example and avoid transferring its bucket counts to WL. Which exact signature or logic fragment does v140 compute?

**A6.** What theorem, if any, says unbounded dimension of a WL-style refinement on Property B implies a lower bound against *all* polynomial-time Turing algorithms? If none exists, identify the precise barrier. Give an explicit polynomial-time property requiring growing fixed-variable counting-logic dimension if available, as a falsifying control for that proposed transfer.

**A7.** Can S458's quadratic escape polynomial be related to WL dimension by a formal interpretation, rather than their current conjunction? If not, what is the correct weaker statement and what proof route could replace it?

**A8.** What is the exact source theorem behind Fable S457's “single-length/Kabanets weakening”? Quote the quantifiers and side conditions. Does the abstract `upTo B` counterexample instantiate that theorem, or only a strawman reading?

**A9.** Under the *actual* strict proper-linear degree-four/density-limited encoding, what does a verified NP-completeness reduction guarantee about G8, and what does it not guarantee? Please distinguish conditional implications from a polynomial decider or a circuit lower bound.

**A10.** Does a published all-k critical-hypergraph merge theorem already cover our donor-side omission rule, including 3-uniformity and edge-criticality? If so, cite the exact theorem and map every hypothesis. If not, does our Lean theorem establish a novel *special case* without claiming priority over the broader Hajós literature?

**A11.** Can the standard-carrier n33 degree-six dual be paired with an explicit degree-seven primal certificate? Until then, what is the exact PC-degree interval? Do not count the dual as an upper bound.

**A12.** Which *specific* conjecture/construction would genuinely advance the Clay core now: a uniform polynomial decider for the NP-complete class, or a superpolynomial lower bound for a model universal enough to cover all polynomial-time machines? Rank the remaining proof obligations by implication strength, not by number of Lean declarations or solved subgoals.

**A13.** Does complement pairing of solutions for NAE/Max-Cut rule out anything beyond using the *parity bit of the raw count*? The halved count may still encode SAT or #P-hard information. State the exact strongest valid algorithmic consequence.

**A14.** Please audit all current claims of “100% G8 content” against the target file's `sorry`, the missing strict-class fields, and the WL-to-P transfer gap. What claim remains after these are corrected? A short proof-status ledger is preferable to a new confidence percentage.
