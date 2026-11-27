import M13

noncomputable section
open Classical

/-! ### G.  the refutation in its strongest form, the sharp decoding threshold, and the WEIGHTED frontier -/

/-- [Fable] the interior witness, packaged: for every `c > 0` the `flipTrap` system has a STRICTLY
    INTERIOR point of energy at least `1/2` at which every at-most-three-coordinate box move gains less
    than `c`.  The point is `-(1-ε)·1` with `ε = min (1/216) (c/54)`. -/
theorem flipTrap_interior_witness (c : ℝ) (hc : 0 < c) :
    ∃ x : Fin 8 → ℝ, (∀ i, |x i| < 1) ∧ 1 / 2 ≤ flipTrap.toSystem.totalEnergy x ∧
      (∀ (i j k : Fin 8) (r s t : ℝ), InBox r → InBox s → InBox t →
        flipTrap.toSystem.totalEnergy x
          - flipTrap.toSystem.totalEnergy
              (Function.update (Function.update (Function.update x i r) j s) k t) < c) ∧
      x = fun _ => -(1 - min (1 / 216) (c / 54)) := by
  set ε : ℝ := min (1 / 216) (c / 54) with hεdef
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε216 : ε ≤ 1 / 216 := min_le_left _ _
  have hε54 : ε ≤ c / 54 := min_le_right _ _
  have hε1 : ε ≤ 1 / 27 := by linarith
  refine ⟨fun _ => -(1 - ε), fun i => by simpa using flipTrap_interior_point hε0 hε1 i,
    flipTrap_interior_energy_ge hε0 hε1, fun i j k r s t hr hs ht => ?_, rfl⟩
  have hd := flipTrap_interior_drop_small hε0 hε1 i j k hr hs ht
  linarith

/-- [Fable] the Keystone with an INSTANCE-SIZE-DEPENDENT drop: a bound `f N M > 0` allowed to shrink
    with the instance.  This is the weakest form of the hypothesis that still closes the programme. -/
def SparseDropSizeBound (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ (n m : ℕ) (F : Formula3 n m) (x : Fin n → ℝ), (∀ i, |x i| < 1) →
    1 / 8 ≤ F.toSystem.totalEnergy x →
      ∃ (i j k : Fin n) (r s t : ℝ), InBox r ∧ InBox s ∧ InBox t ∧
        F.toSystem.totalEnergy (Function.update (Function.update (Function.update x i r) j s) k t)
          ≤ F.toSystem.totalEnergy x - f n m

/-- [Fable] EUREKA XXI — AND THE SIZE-DEPENDENT KEYSTONE FAILS TOO.  No positive drop bound whatever,
    not even one allowed to shrink like `1/poly(N,M)`, holds at strictly interior points: the witness
    instance is FIXED at eight variables and nine clauses, and the free parameter is the distance to the
    wall, so any `f` with `f 8 9 > 0` is refuted.  The sparse programme's per-step drop is therefore not
    a function of the instance size at all — it depends on the point, and tends to zero at the boundary. -/
theorem sparseDropSizeBound_false (f : ℕ → ℕ → ℝ) (hf : 0 < f 8 9) : ¬ SparseDropSizeBound f := by
  intro H
  obtain ⟨x, hint, hE2, hdrops, -⟩ := flipTrap_interior_witness (f 8 9) hf
  have hE : 1 / 8 ≤ flipTrap.toSystem.totalEnergy x := by linarith
  obtain ⟨i, j, k, r, s, t, hr, hs, ht, hdrop⟩ := H 8 9 flipTrap x hint hE
  have hlt := hdrops i j k r s t hr hs ht
  linarith

/-- [Fable] EUREKA XXII — `Q70` ANSWERED, NEGATIVELY: the decoding threshold `1` is OPTIMAL even for
    DISTINCT systems.  For every `θ > 1` the unsatisfiable full cube on three variables, whose clauses
    all read three distinct variables, has a box point (its centroid) of energy `1 < θ`.  So no
    threshold above one forces a satisfying vertex, and `eureka_gap_one` cannot be improved. -/
theorem no_decoding_threshold_above_one (θ : ℝ) (hθ : 1 < θ) :
    ∃ (n m : ℕ) (F : Formula3 n m) (x : Fin n → ℝ), F.Distinct ∧ (∀ i, InBox (x i)) ∧
      F.toSystem.totalEnergy x < θ ∧ ¬ F.satisfiable :=
  ⟨3, 8, cubeF, fun _ => 0, cubeF_distinct, fun _ => ⟨by norm_num, by norm_num⟩,
    by rw [cubeF_centroid_energy]; exact hθ, cubeF_unsat⟩

/-- [Fable] the weighted energy is Lipschitz in the sup norm with constant `W·(3/2)·M` for weights
    bounded by `W`. -/
theorem wEnergy_lipschitz_sup {N M : ℕ} (S : ClauseSystem N M) (hWF : S.WellFormed)
    {a : Fin M → ℝ} {x y : Fin N → ℝ} (hx : ∀ i, InBox (x i)) (hy : ∀ i, InBox (y i))
    {ε W : ℝ} (hW0 : 0 ≤ W) (hxy : ∀ i, |x i - y i| ≤ ε) (ha : ∀ m, |a m| ≤ W) :
    |S.wEnergy a x - S.wEnergy a y| ≤ W * (3 / 2 * (M : ℝ) * ε) := by
  have hsub : S.wEnergy a x - S.wEnergy a y
      = ∑ m : Fin M, a m * (S.clauseEnergy x m - S.clauseEnergy y m) := by
    unfold ClauseSystem.wEnergy
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [hsub]
  calc |∑ m : Fin M, a m * (S.clauseEnergy x m - S.clauseEnergy y m)|
      ≤ ∑ m : Fin M, |a m * (S.clauseEnergy x m - S.clauseEnergy y m)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m : Fin M, W * (3 / 2 * ε) := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [abs_mul]
        exact mul_le_mul (ha m) (claim031_clause_energy_lipschitz S hWF hx hy hxy m)
          (abs_nonneg _) hW0
    _ = W * (3 / 2 * (M : ℝ) * ε) := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem trapWeights_le_four (m : Fin 9) : |trapWeights m| ≤ 4 := by
  by_cases h : m = 1 <;> simp [trapWeights, h]

/-- [Fable] EUREKA XXIII — THE WEIGHTED ESCAPE SURVIVES IN THE INTERIOR.  At the same interior points
    where the unweighted programme stalls, a SINGLE coordinate move still lowers the weighted energy by
    at least `1/2`, once the one violated clause is charged four times.  The trap is a trap of the
    UNWEIGHTED objective only, at every distance `ε ≤ 1/216` from the wall. -/
theorem flipTrap_weighted_interior_escape {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 216) :
    1 / 2 ≤ flipTrap.toSystem.wEnergy trapWeights (fun _ => -(1 - ε))
      - flipTrap.toSystem.wEnergy trapWeights (Function.update (fun _ => -(1 - ε)) 7 1) := by
  have hWF : flipTrap.toSystem.WellFormed := flipTrap.toSystem_wellFormed
  have hxeB : ∀ a : Fin 8, InBox ((fun _ => -(1 - ε) : Fin 8 → ℝ) a) :=
    fun a => ⟨by simp; linarith, by simp; linarith⟩
  have hx0B : ∀ a : Fin 8, InBox ((fun _ => (-1:ℝ) : Fin 8 → ℝ) a) := fun a => ⟨by simp, by simp⟩
  have hupdB : ∀ (z : Fin 8 → ℝ), (∀ a, InBox (z a)) →
      ∀ a, InBox (Function.update z 7 (1:ℝ) a) := by
    intro z hz a
    by_cases h : a = 7
    · subst h
      have hv : Function.update z (7 : Fin 8) (1:ℝ) 7 = 1 := by simp
      rw [hv]
      exact ⟨by norm_num, by norm_num⟩
    · rw [Function.update_of_ne h]; exact hz a
  have hdiff : ∀ a : Fin 8,
      |(fun _ => -(1 - ε) : Fin 8 → ℝ) a - (fun _ => (-1:ℝ) : Fin 8 → ℝ) a| ≤ ε := by
    intro a; simp; rw [abs_of_nonneg (by linarith)]
  have hdiffu : ∀ a : Fin 8,
      |Function.update (fun _ => -(1 - ε) : Fin 8 → ℝ) 7 1 a
        - Function.update (fun _ => (-1:ℝ) : Fin 8 → ℝ) 7 1 a| ≤ ε := by
    intro a
    by_cases h : a = 7
    · subst h; simp; linarith
    · rw [Function.update_of_ne h, Function.update_of_ne h]; exact hdiff a
  have hL1 := wEnergy_lipschitz_sup flipTrap.toSystem hWF hxeB hx0B (by norm_num) hdiff
      trapWeights_le_four
  have hL2 := wEnergy_lipschitz_sup flipTrap.toSystem hWF (hupdB _ hxeB) (hupdB _ hx0B)
      (by norm_num) hdiffu trapWeights_le_four
  have h0 : flipTrap.toSystem.wEnergy trapWeights (fun _ => (-1:ℝ)) = 4 := by
    rw [← spinOf_allFalse]; exact flipTrap_wEnergy_allFalse
  have h1 : flipTrap.toSystem.wEnergy trapWeights (Function.update (fun _ => (-1:ℝ)) 7 1) = 3 := by
    rw [← spinOf_allFalse, ← spinOf_b7]; exact flipTrap_wEnergy_b7
  have hA := abs_le.mp hL1
  have hB := abs_le.mp hL2
  push_cast at hA hB
  linarith [hA.1, hA.2, hB.1, hB.2]

/-- [Fable] the frontier question, encoded: is there a size-independent drop for the WEIGHTED objective
    with weights confined to `[1, 4]`, so that scaling cannot manufacture the drop?  EUREKA XXIII is a
    witness consistent with `WeightedEscape (1/2)`; the general statement is OPEN and is, after EUREKA
    XVIII and XXI, the only remaining form of the ASI's Keystone that has not been refuted. -/
def WeightedEscape (c : ℝ) : Prop :=
  ∀ (n m : ℕ) (F : Formula3 n m) (x : Fin n → ℝ), (∀ i, |x i| < 1) →
    1 / 8 ≤ F.toSystem.totalEnergy x →
      ∃ (a : Fin m → ℝ), (∀ j, 1 ≤ a j ∧ a j ≤ 4) ∧
        ∃ (i j k : Fin n) (r s t : ℝ), InBox r ∧ InBox s ∧ InBox t ∧
          F.toSystem.wEnergy a (Function.update (Function.update (Function.update x i r) j s) k t)
            ≤ F.toSystem.wEnergy a x - c

/-- [Fable] EUREKA XXIV — THE FRONTIER MAP, at ONE point of ONE satisfiable instance.  For every `c > 0`
    there is a strictly interior point `x` of `flipTrap`, of energy at least `1/2`, such that
    (i) EVERY at-most-three-coordinate box move gains less than `c` on the unweighted energy, while
    (ii) a SINGLE coordinate move gains at least `1/2` on the weighted energy with weights in `[1,4]`.
    The unweighted sparse programme of Path PNP-1 / Path C-1 is dead at the wall and in its interior
    neighbourhood; the weighted programme is alive at exactly the same point.  Whether a UNIFORM weighted
    drop exists (`WeightedEscape c`) is now the whole of the remaining question. -/
theorem frontier_map (c : ℝ) (hc : 0 < c) :
    ∃ x : Fin 8 → ℝ, (∀ i, |x i| < 1) ∧ 1 / 2 ≤ flipTrap.toSystem.totalEnergy x ∧
      (∀ (i j k : Fin 8) (r s t : ℝ), InBox r → InBox s → InBox t →
        flipTrap.toSystem.totalEnergy x
          - flipTrap.toSystem.totalEnergy
              (Function.update (Function.update (Function.update x i r) j s) k t) < c) ∧
      1 / 2 ≤ flipTrap.toSystem.wEnergy trapWeights x
        - flipTrap.toSystem.wEnergy trapWeights (Function.update x 7 1) := by
  obtain ⟨x, hint, hE, hdrops, hxeq⟩ := flipTrap_interior_witness c hc
  refine ⟨x, hint, hE, hdrops, ?_⟩
  have hε0 : 0 < min (1 / 216) (c / 54) := lt_min (by norm_num) (by positivity)
  have hε : min (1 / 216) (c / 54) ≤ 1 / 216 := min_le_left _ _
  rw [hxeq]
  exact flipTrap_weighted_interior_escape hε0 hε

end
