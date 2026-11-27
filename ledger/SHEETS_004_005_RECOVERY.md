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

The six declarations are checked with Lean 4.36.0 directly in the two files under preserved/lean-work/sheet004 and sheet005. They use Init and are independent of the canonical Mathlib build. Existing canonical results on the continuous potential include astraB_soft_threshold_unreachable and astraB_soft_formula_sat_iff. The quoted strict target below 1/8 is unreachable for M ≥ 2 under the former theorem’s hypotheses. A polynomial-time algorithm reaching the repaired threshold remains a separate obligation.
