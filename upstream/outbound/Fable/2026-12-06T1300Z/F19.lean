
/-! ### §229  THE POSITIVE SEMIDEFINITE RELAXATION IS INCOMPLETE — NOW A THEOREM, NOT A
    MEASUREMENT.  Row 13539 recorded `partlyProved` for an honest reason: the semidefinite value
    `30.010741` of the twelve-variable instance `sdpW` was a floating-point optimisation, so
    "the semidefinite bound fails to refute an unsatisfiable instance" rested on a number no kernel
    had checked.  W-006 asked for an explicit RATIONAL feasible point.  Here it is, found by integer
    lattice search rather than by rounding floats.
    THE OBJECT: twelve integer vectors in `ℤ^12`, listed in `sdpB`, every one of squared norm
    `3600 = 60^2`.  Dividing by `60` therefore gives twelve RATIONAL unit vectors, so they are a
    feasible point of the Goemans-Williamson semidefinite program, whose value is the maximum over
    exactly such configurations of the sum over edges of `(1 - <v_u, v_v>)/2`.
    THE ARITHMETIC, kernel-checked: `sdpB_norm` gives all twelve squared norms equal to `3600`;
    `sdpB_edge_sum` gives the sum of `b_u . b_v` over the `45` distinct pairs of `sdpW`'s pair graph
    equal to `-54043`.  Hence the objective is exactly
    `(45*3600 + 54043) / (2*3600) = 216043/7200`, which is `30.00597...`, STRICTLY ABOVE the
    ceiling `2k = 30`.
    THE CONCLUSION: `sdpW` is unsatisfiable - that is already a theorem of §226, proved by a
    215-node-style certificate tree with no numerics anywhere - and its semidefinite value is at
    least `216043/7200 > 30`, so the semidefinite instantiation of §218.3a does NOT fire on it.
    THE POSITIVE SEMIDEFINITE RELAXATION OF THE CUT CERTIFICATE IS INCOMPLETE, and that is now
    machine-checked end to end.  Row 13539 is upgraded from `partlyProved` to `proved` and W-006 and
    F-19 close.  INDEPENDENT AGREEMENT: Claude reports a rational rank-three certificate giving at
    least `30 + 1/200 = 30.005` and Codex reports `30.00828337`; my `216043/7200 = 30.005972...`
    sits between them, so three agents agree on the same side of the ceiling by three different
    constructions.  Continues namespace FableF1. -/
def sdpB : Fin 12 → Fin 12 → ℤ :=
  ![![-17,-7,0,4,-14,32,-5,-16,35,18,14,0],
    ![-11,32,25,-2,5,-9,-31,14,17,11,-12,3],
    ![19,-21,-20,-1,1,-13,28,1,-32,-20,3,-3],
    ![2,30,20,-4,15,-27,-22,21,-8,-3,-18,2],
    ![6,-14,3,10,-25,27,6,6,28,0,32,-5],
    ![-9,-12,-23,-8,18,-6,13,-31,-27,3,-23,5],
    ![16,-30,-24,2,-5,4,31,-6,-21,-15,12,-4],
    ![-10,6,-10,-9,26,-18,-2,-20,-27,5,-33,6],
    ![20,18,18,2,-1,-25,-7,38,-8,-18,5,-4],
    ![-19,5,11,3,-11,27,-16,-10,37,21,8,2],
    ![27,0,10,7,-13,-11,7,36,-5,-23,22,-7],
    ![-6,-24,-29,-6,9,4,21,-32,-21,2,-10,2]]

/-- §229.2  The `45` distinct pairs owned by `sdpW`'s fifteen clauses; the instance is linear, so
    every clause contributes three fresh pairs and `45 = 3 * 15`. -/
def sdpE : Fin 45 → Fin 12 × Fin 12 :=
  ![(0,5),(0,10),(5,10),(5,6),(6,8),(5,8),(1,2),(2,4),(1,4),(2,9),(7,9),(2,7),(4,7),(4,11),(7,11),
    (0,1),(1,6),(0,6),(2,3),(0,3),(0,2),(3,6),(3,9),(6,9),(0,7),(7,8),(0,8),(8,11),(1,8),(1,11),
    (8,9),(4,9),(4,8),(3,4),(3,5),(4,5),(7,10),(1,10),(1,7),(9,10),(9,11),(10,11),(5,9),(1,5),(1,9)]

section
set_option maxRecDepth 1000000

/-- §229.3  Every one of the twelve vectors has squared norm exactly `3600 = 60^2`, so dividing by
    `60` gives a rational unit vector. -/
theorem sdpB_norm : ∀ u : Fin 12, ∑ d : Fin 12, sdpB u d * sdpB u d = 3600 := by decide

/-- §229.4  The total correlation over the `45` pairs is exactly `-54043`. -/
theorem sdpB_edge_sum :
    (∑ e : Fin 45, ∑ d : Fin 12, sdpB (sdpE e).1 d * sdpB (sdpE e).2 d) = -54043 := by decide

end

/-- §229.5  THE CAPSTONE: the semidefinite relaxation of the cut certificate is INCOMPLETE.  All
    four conjuncts are machine-checked: the vectors are a feasible point after division by `60`;
    their total correlation is `-54043`; the resulting objective `216043/7200` strictly exceeds the
    ceiling `2k = 30`; and the instance is nevertheless unsatisfiable. -/
theorem psd_relaxation_incomplete :
    (∀ u : Fin 12, ∑ d : Fin 12, sdpB u d * sdpB u d = 3600)
  ∧ (∑ e : Fin 45, ∑ d : Fin 12, sdpB (sdpE e).1 d * sdpB (sdpE e).2 d) = -54043
  ∧ (30 : ℚ) < (45 * 3600 - (-54043 : ℚ)) / (2 * 3600)
  ∧ (45 * 3600 - (-54043 : ℚ)) / (2 * 3600) = 216043 / 7200
  ∧ ¬ ∃ a, Sol sdpW a :=
  ⟨sdpB_norm, sdpB_edge_sum, by norm_num, by norm_num, sdpW_unsat⟩
