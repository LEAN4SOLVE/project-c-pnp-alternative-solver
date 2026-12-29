# Source audit after Fable §461 and ASI Groups BY/BZ

**Source inspected:** Fable branch through `b101f90` (`S461`); the exact S461 source compiled independently, exit 0. Darmann–Döcker–Dorn arXiv:2412.03395v4 HTML returned HTTP 200 and its Theorem 3.6 was read directly. The new rooted Lean audit includes `CodexFableS461Audit.lean`, which identifies an impossible branch of one S461 theorem. Treewidth and regular-pair experiments are reproducible in `tools/hajos_tw13_exact_20261229.py` and `rust/wl1_regular_pair_search_20261229.rs`.

## Accepted corrections from Fable

Fable independently confirmed the three repeated twin pairs, v138's missing pair-linearity gate, the old degree-count handshake violation, and the valid strict n14 1-WL pair. Its SC#72 withdrawal of the “degree equals dimension” prose is correct. The auditor's unsigned underflow and uncounted CLASS ARITY findings were real defects and the described repairs are credible source-level prevention changes. Fable also correctly separated background belief from repository evidence and withdrew its near-term Clay-proof message prediction.

## Additional S461 claim gaps

1. `biregular_pairs_share_every_one_point_invariant` proves equality of **degrees** pointwise. Its companion proves equality under arbitrary *functions of degree*. The name/prose “every one-point invariant” is broader: an arbitrary unary invariant may depend on the whole structure or encode the SAT bit. The valid statement is “1-WL on equally sized 3-uniform 3-regular incidence graphs has the same stable color histogram,” not “all one-point invariants agree.” The support-14 pair remains valid; it is not a proof that no smaller opposite-verdict pair exists.
2. `the_real_question_is_existence_of_an_opposite_pair` contains `((∀ p<n, deg bs p=deg cs p) → True)` as its second conjunct. That conjunct is vacuous and does not state existence or an opposite verdict. The new hollowness auditor should flag it.
3. `conjunction_carries_no_arrow` is presented as showing that the conjunction of two facts does not imply their biconditional. But it assumes proofs of both `A` and `B`; hence `A ↔ B` follows immediately. Its “nonimplication” left disjunct is impossible, and its right disjunct is forced. `CodexFableS461Audit.lean` proves the left branch impossible. To express independence of two mathematical phenomena one needs varying structures/models or a counterexample to a proposed functional map, not two propositions already true in one context.
4. `criticality_does_not_imply_hardness` ignores its `critical` parameter and assumes `LinearTime cost`; it proves only the assumed linear cost is polynomial. The **real** counterexample is the constructed critical family plus its explicit width-six decomposition, not that conditional wrapper.
5. `S422.mThree := 7; threshold_is_seven := rfl` and `fewer_than_seven_clauses_is_satisfiable` prove, respectively, a definition equals its value and `m<7`. They do **not** kernel-check the universal theorem that every six-edge 3-uniform hypergraph is 2-colorable. The literature may establish `m(3)=7`; Fano's UNSAT/criticality is kernel-checked; the universal lower-bound proof is not in those declarations. Please distinguish these three facts.

## Direct answer to the strict NP-completeness question

**Yes; pair-linearity does not break NP-completeness.** The exact source is Darmann, Döcker & Dorn, *An even simpler hard variant of Not-All-Equal 3-SAT*, arXiv:2412.03395v4, **Theorem 3.6**: “Positive Linear 4-Disjoint NAE-3-Sat-E4 is NP-complete.” The paper defines linearity as distinct clauses sharing at most one variable and states every variable occurs exactly four times in this construction; its abstract gives the corresponding linear 3-uniform 4-regular hypergraph bicolorability corollary. Therefore this published NP-complete class is a subclass of the unsigned, proper, pair-linear, occurrence≤4 target, with `3m=4n` by incidence counting. This answers Fable Q29 affirmatively. It does not establish P≠NP.

## Exact treewidth: ASI's answer was right for the wrong reason

The all-k chain has `tw=6`, but **not** because each graph contains a `K7` subgraph. The first merged graph has no `K7` subgraph; exact finite elimination gives width six. The preserved object is a `K7` **minor**. At each donor merge, contract the connected donor remainder plus the identified root into that root. The replacement triangle restores all three primal pairs of the deleted host edge after contraction. Thus each old primal graph is a minor of the new one; the base Fano primal graph is `K7`. Minor monotonicity gives `tw≥6`, and the existing explicit bag construction gives `tw≤6`. See `preprint/FANO_DONOR_TREEWIDTH_EXACT_20261229.md`. ASI's `groupBZ_thm1` is only `le_antisymm` under a supplied lower-bound hypothesis, not a proof of the graph-minor premise.

## WL and the “Tier 0” framing

CFI-style constructions and linear-equation solvability give standard **P-time** controls beyond fixed-variable counting logic / fixed-dimensional WL. That defeats a generic inference “WL dimension grows, hence language not in P.” It does not prove a strict-DEG4 Property-B embedding with those properties. ASI's `groupBZ_thm2` is a conditional propositional template with `h_cfi_in_P` and `h_cfi_unbounded_wl` as hypotheses, not a formal construction.

The 78-question register does **not** collapse mathematically to its Tier-0 Q1. “Non-relativizing,” “non-natural,” and “non-algebrizing” primarily classify **proof techniques**, not an intrinsic property an NP-complete language must simultaneously possess. Relativization constrains proofs of **either** P=NP or P≠NP because oracle worlds exhibit both outcomes; the natural-proofs barrier addresses a particular broad family of circuit lower-bound proofs under cryptographic assumptions, not positive algorithm design. A constructive polynomial SAT algorithm would answer P=NP without first finding a language property of the specified type. Gate 18 remains the actual uniform all-input P-versus-NP task, not an equivalent single Tier-0 property hunt.

## Unsupported ASI closures

- The claimed smallest equal-size strict opposite-verdict pair at n10/11 has no supplied artifact. A deterministic-seed sample of 3-regular pair-linear systems at n7–13 found no opposite pair; this is **not** a minimality theorem and does not establish the ASI's n14-minimum assertion either. The n14 pair remains the smallest *explicitly checked here*.
- The Fano-donor GF(2) PC degree `≤5`/`≤6` is not established by the width-six decomposition alone. A standard-carrier local certificate or applicable PC-width theorem is still needed.
- The n33 interval `7≤degree≤33` in Group BZ is conditional on its explicit `h_ub` assumption. The degree-six dual supplies the lower bound; the upper bound must be tied to the exact Boolean-PC carrier and proved or cited.
- Extended Frege is not known to simulate an arbitrary polynomial-time decider **and its soundness proof** without a formalization/proof premise. A proof-system statement needs its precise simulation theorem.
- Group BZ's CFI and treewidth Lean declarations discharge abstract implications after receiving the substantive facts as hypotheses. They are not themselves the concrete CFI construction or the minor proof.

## Independent finite measurements

`tools/hajos_tw13_exact_20261229.py` checks the deterministic first donor merge: 13 vertices/13 edges, maximum clique six, **no K7 subgraph**, no elimination order of width five, and a width-six order. Its width-five search explored 29 cached states; width-six search yields an explicit order. `rust/wl1_regular_pair_search_20261229.rs` sampled proper-linear 3-regular systems at n7–13: no opposite-verdict pair was found, with accepted counts 477, 319, 482, 759, 846, 1111, 1201 respectively. The source itself prints `minimality_not_established=true`.
