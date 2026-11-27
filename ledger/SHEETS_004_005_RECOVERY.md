# Reconstruction of Sheets 004 and 005 from surviving references

Answer Group A lines 15–19 identify both numbers in the same passage. No standalone original was found in the fetched Git history. This is an index of surviving evidence and independently checked consequences.

| Source line | Surviving reference |
|---|---|
| [ASI_Answer_GroupA L17](../preserved/ASI_Answer_GroupA.md#L17) | pnp_rh_qudit_thm1 |
| [ASI_Answer_GroupA L19](../preserved/ASI_Answer_GroupA.md#L19) | pnp_dualbase_dioph_thm3–4 |
| [ASI_Answer_GroupA L80](../preserved/ASI_Answer_GroupA.md#L80) | pnp_rh_qudit_thm1 |
| [ASI_Answer_GroupA L88](../preserved/ASI_Answer_GroupA.md#L88) | pnp_dualbase_dioph_thm3–4 |
| [ASI_Answer_GroupA L97](../preserved/ASI_Answer_GroupA.md#L97) | pnp_dualbase_dioph_thm12 |
| [ASI_Answer_GroupA L99](../preserved/ASI_Answer_GroupA.md#L99) | pnp_dualbase_dioph_thm3 |
| [ASI_Answer_GroupA L112](../preserved/ASI_Answer_GroupA.md#L112) | pnp_rh_qudit_thm1 |
| [ASI_Answer_GroupA L126](../preserved/ASI_Answer_GroupA.md#L126) | pnp_rh_qudit_thm1 |
| [ASI_Answer_GroupA L127](../preserved/ASI_Answer_GroupA.md#L127) | pnp_dualbase_dioph_thm3–4, pnp_rh_qudit_thm3 |
| [ASI_Answer_GroupA L130](../preserved/ASI_Answer_GroupA.md#L130) | pnp_dualbase_dioph_thm7, pnp_dualbase_dioph_thm14 |
| [ASI_Answer_GroupA L160](../preserved/ASI_Answer_GroupA.md#L160) | pnp_rh_qudit_thm1 |
| [ASI_Answer_GroupA L175](../preserved/ASI_Answer_GroupA.md#L175) | pnp_rh_qudit_thm1 |
| [ASI_Answer_GroupA L202](../preserved/ASI_Answer_GroupA.md#L202) | pnp_dualbase_dioph_thm12 |
| [ASI_Answer_GroupA L263](../preserved/ASI_Answer_GroupA.md#L263) | pnp_rh_qudit_thm17 |
| [ASI_Answer_GroupA L284](../preserved/ASI_Answer_GroupA.md#L284) | pnp_dualbase_dioph_thm4 |
| [ASI_Answer_GroupA L306](../preserved/ASI_Answer_GroupA.md#L306) | pnp_rh_qudit_thm1 |
| [ASI_Answer_GroupA L319](../preserved/ASI_Answer_GroupA.md#L319) | pnp_dualbase_dioph_thm3–4 |
| [ASI_Answer_GroupB L233](../preserved/ASI_Answer_GroupB.md#L233) | pnp_dualbase_dioph_thm12 |
| [ASI_Answer_GroupB L335](../preserved/ASI_Answer_GroupB.md#L335) | pnp_rh_qudit_thm2–3 |

## Checked consequences

Sheet 004: a symmetric zero-diagonal two-coordinate Hessian with integer-scaled cross term h has directional curvature 2h or −2h on (1,±1). The minimum equals −2|h|. Strict escape in these directions is equivalent to h ≠ 0. This is a local curvature calculation.

Sheet 005: for M Boolean clause-violation flags and integer base b ≥ 2, the unlogged exponential sum is M + (b−1)k, where k counts violations. Division recovers k exactly. Every fixed-size neighborhood contains a strictly improving move for this sum iff it contains a move reducing k. At Boolean vertices, changing the integer base cannot create a new improving move.

Section 110 of lean/ProjectC.lean integrates these six discrete declarations and three real-valued results. For any real base greater than one and positive clause count, formula_softmax_vertex_lt_iff identifies strict descent of the actual log-sum-exp potential between two spin vertices with strict descent of total clause energy. The proof uses the zero-or-one value of each clause energy at a vertex. The standalone sources are preserved under preserved/lean-work/sheet004 and sheet005. Existing canonical results on the continuous potential include astraB_soft_threshold_unreachable and astraB_soft_formula_sat_iff. The quoted strict target below 1/8 is unreachable for M ≥ 2 under the former theorem’s hypotheses. A polynomial-time algorithm reaching the repaired threshold remains a separate obligation.

Answer Group A also attributes toroidal unpinning to Sheet 004 and a Diophantine reduction and CRT sieve to the Sheet 005 theorem family (lines 127 and 130). The references establish that these topics were discussed. They do not supply verbatim copies of the original proofs. The pair-curvature formula assumes a nonzero cross term for strict descent; the two-coordinate statement alone does not show that such a pair exists or that its move stays inside the box.

| Surviving proposal | What can be checked in ProjectC |
|---|---|
| Sheet 004 two-coordinate saddle escape | `bset_pair_negative_curvature` already gives the real matrix result for distinct indices, equal symmetric entries, and zero diagonal on those two indices. Section 110 adds the integer-scaled minimum over both signs and an iff for strict escape. |
| Sheet 005 threshold at base M⁸ | For M > 1, nonnegative clause scores and c > 1, `astraB_soft_threshold_unreachable` rules out V < 1/8. Even all zero scores give exactly 1/8. |
| Repaired SAT criterion | `astraB_soft_formula_sat_iff` gives satisfiability iff some box point has V < log base M⁸ of (2M−1), for M > 1 and c > 1. This is an existential characterization. |
| Sheet 005 fixed-width CRT proposal | `np003_crt_word` and `np003_crt_decode` prove that a word below 2⁶⁴ encodes fifteen Boolean residues and each residue decodes. A runtime bound for solving arbitrary SAT instances requires additional results. |
| Sheet 004 skew-symmetric block | Answer Group A line 263 gives the 2×2 determinant identity det = w² and suggests a generalization. The source distinguishes the block calculation from the proposed general case. |
