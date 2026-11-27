import M11

noncomputable section
open Classical

/-! ### A.  the gap-one threshold is SHARP: an unsatisfiable instance whose box minimum is exactly `1` -/

/-- [Fable] the full cube: all eight clauses on three variables.  Unsatisfiable. -/
def cubeF : Formula3 3 8 := ![
  (![0, 1, 2], ![false, false, false]),
  (![0, 1, 2], ![false, false, true]),
  (![0, 1, 2], ![false, true, false]),
  (![0, 1, 2], ![false, true, true]),
  (![0, 1, 2], ![true, false, false]),
  (![0, 1, 2], ![true, false, true]),
  (![0, 1, 2], ![true, true, false]),
  (![0, 1, 2], ![true, true, true])]

theorem cubeF_distinct : cubeF.Distinct := by
  have h : ∀ j : Fin 8, ∀ k l : Fin 3, (cubeF j).1 k = (cubeF j).1 l → k = l := by decide
  intro j k l hkl; exact h j k l hkl

theorem cubeF_unsat : ¬ cubeF.satisfiable := by decide

theorem cubeF_centroid_energy : cubeF.toSystem.totalEnergy (fun _ => (0:ℝ)) = 1 := by
  simp [ClauseSystem.totalEnergy, ClauseSystem.clauseEnergy, Formula3.toSystem, cubeF,
    literalDefect]
  norm_num

theorem cubeF_box_min_one {x : Fin 3 → ℝ} (hx : ∀ i, InBox (x i)) :
    1 ≤ cubeF.toSystem.totalEnergy x := by
  by_contra h
  exact cubeF_unsat ((headline_gap_one cubeF cubeF_distinct).2 ⟨x, hx, not_le.mp h⟩)

/-- [Fable] EUREKA XVI — the threshold `1` of the gap-one criterion CANNOT BE RAISED: the full cube is
    unsatisfiable, its energy is `≥ 1` everywhere on the box, and its centroid attains `1` exactly.
    So `satisfiable ↔ inf_box E < 1` is sharp: `< 1` may not be weakened to `≤ 1`. -/
theorem gap_one_threshold_sharp :
    ¬ cubeF.satisfiable ∧ cubeF.toSystem.totalEnergy (fun _ => (0:ℝ)) = 1 ∧
      ∀ x : Fin 3 → ℝ, (∀ i, InBox (x i)) → 1 ≤ cubeF.toSystem.totalEnergy x :=
  ⟨cubeF_unsat, cubeF_centroid_energy, fun _ hx => cubeF_box_min_one hx⟩

/-! ### B.  the total energy is Lipschitz in the sup norm with constant `(3/2)·M` -/

/-- [Fable] summing the per-clause Lipschitz bound: `|E(x) - E(y)| ≤ (3/2)·M·‖x-y‖∞` on the box. -/
theorem totalEnergy_lipschitz_sup {N M : ℕ} (S : ClauseSystem N M) (hW : S.WellFormed)
    {x y : Fin N → ℝ} (hx : ∀ i, InBox (x i)) (hy : ∀ i, InBox (y i)) {ε : ℝ}
    (hxy : ∀ i, |x i - y i| ≤ ε) :
    |S.totalEnergy x - S.totalEnergy y| ≤ 3 / 2 * (M : ℝ) * ε := by
  have hsub : S.totalEnergy x - S.totalEnergy y
      = ∑ m : Fin M, (S.clauseEnergy x m - S.clauseEnergy y m) := by
    unfold ClauseSystem.totalEnergy; rw [← Finset.sum_sub_distrib]
  rw [hsub]
  calc |∑ m : Fin M, (S.clauseEnergy x m - S.clauseEnergy y m)|
      ≤ ∑ m : Fin M, |S.clauseEnergy x m - S.clauseEnergy y m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m : Fin M, (3 / 2 * ε) :=
        Finset.sum_le_sum fun m _ => claim031_clause_energy_lipschitz S hW hx hy hxy m
    _ = 3 / 2 * (M : ℝ) * ε := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-! ### C.  the energy of `flipTrap` at the all-false vertex is exactly `1` -/

/-- [Fable] the all-false assignment on eight variables. -/
def allFalse8 : Fin 8 → Bool := fun _ => false

theorem spinOf_allFalse : spinOf allFalse8 = fun _ => (-1 : ℝ) := by
  funext i; simp [spinOf, allFalse8]

/-- [Fable] a clause with a satisfied literal has energy zero. -/
theorem clauseEnergy_eq_zero_of_clauseSat {N M : ℕ} (S : ClauseSystem N M) {x : Fin N → ℝ}
    {m : Fin M} (h : S.ClauseSat x m) : S.clauseEnergy x m = 0 := by
  unfold ClauseSystem.clauseEnergy
  rw [Fin.prod_univ_three]
  simp only [literalDefect]
  refine (projectC_thm2_clause_energy_zero_iff_literal_satisfied _ _ _ _ _ _).2 ?_
  obtain ⟨k, hk⟩ := h
  fin_cases k
  · exact Or.inl hk
  · exact Or.inr (Or.inl hk)
  · exact Or.inr (Or.inr hk)

/-- [Fable] at a spin vertex every clause energy is `0` or `1`, by satisfaction. -/
theorem clauseEnergy_spinOf_eq_ite {n m : ℕ} (F : Formula3 n m) (b : Fin n → Bool) (j : Fin m) :
    F.toSystem.clauseEnergy (spinOf b) j = if (F j).holds b then 0 else 1 := by
  by_cases h : (F j).holds b
  · have hz : F.toSystem.clauseEnergy (spinOf b) j = 0 :=
      clauseEnergy_eq_zero_of_clauseSat _ ((F.clauseSat_spinOf_iff b j).2 h)
    simp [h, hz]
  · have ho : F.toSystem.clauseEnergy (spinOf b) j = 1 :=
      clauseEnergy_eq_one_of_not_clauseSat _ F.toSystem_wellFormed (spinOf_isBoolVertex b)
        fun hc => h ((F.clauseSat_spinOf_iff b j).1 hc)
    simp [h, ho]

theorem flipTrap_cl_allFalse (j : Fin 9) :
    flipTrap.toSystem.clauseEnergy (spinOf allFalse8) j = if j = 1 then 1 else 0 := by
  rw [clauseEnergy_spinOf_eq_ite]
  by_cases h : j = 1
  · subst h
    have hn : ¬ (flipTrap 1).holds allFalse8 := by decide
    simp [hn]
  · have hp : (flipTrap j).holds allFalse8 := by revert h; revert j; decide
    simp [hp, h]

/-- [Fable] the trapped vertex sits at energy exactly `1`: one violated clause. -/
theorem flipTrap_allFalse_energy : flipTrap.toSystem.totalEnergy (fun _ => (-1:ℝ)) = 1 := by
  rw [← spinOf_allFalse]
  unfold ClauseSystem.totalEnergy
  rw [Finset.sum_congr rfl fun j _ => flipTrap_cl_allFalse j]
  simp

/-! ### D.  the KEYSTONE constant-drop hypothesis is FALSE, even in the OPEN box -/

/-- [Fable] the ASI Keystone in its sharpest form: a size-independent constant `c > 0` such that at
    every STRICTLY INTERIOR box point of energy `≥ 1/8` some `≤ 3`-coordinate box move lowers the
    energy by at least `c`.  Together with `keystone_epochs_from_average_drop` this is exactly what
    turns the sparse programme into a polynomial-time 3-SAT algorithm. -/
def SparseDropConstant (c : ℝ) : Prop :=
  ∀ (n m : ℕ) (F : Formula3 n m) (x : Fin n → ℝ), (∀ i, |x i| < 1) →
    1 / 8 ≤ F.toSystem.totalEnergy x →
      ∃ (i j k : Fin n) (r s t : ℝ), InBox r ∧ InBox s ∧ InBox t ∧
        F.toSystem.totalEnergy (Function.update (Function.update (Function.update x i r) j s) k t)
          ≤ F.toSystem.totalEnergy x - c

/-- [Fable] the interior point `-(1-ε)·1` of the `flipTrap` system: strictly inside the box. -/
theorem flipTrap_interior_point {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 27) (_i : Fin 8) :
    |(-(1 - ε) : ℝ)| < 1 := by
  rw [abs_of_neg (by linarith)]; linarith

theorem flipTrap_interior_inBox {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 27) (i : Fin 8) :
    InBox ((fun _ => -(1 - ε) : Fin 8 → ℝ) i) := ⟨by simp; linarith, by simp; linarith⟩

/-- [Fable] EUREKA XVII — on the `flipTrap` system, EVERY `≤ 3`-coordinate box move from the strictly
    interior point `-(1-ε)·1` lowers the total energy by at most `27 ε`, while that point still has
    energy at least `1 - (27/2) ε ≥ 1/2`.  Letting `ε → 0` gives interior points of energy `≈ 1` with
    arbitrarily small best sparse drop. -/
theorem flipTrap_interior_drop_small {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 27)
    (i j k : Fin 8) {r s t : ℝ} (hr : InBox r) (hs : InBox s) (ht : InBox t) :
    flipTrap.toSystem.totalEnergy (fun _ => -(1 - ε))
        - flipTrap.toSystem.totalEnergy
            (Function.update (Function.update (Function.update (fun _ => -(1 - ε)) i r) j s) k t)
      ≤ 27 * ε := by
  set xe : Fin 8 → ℝ := fun _ => -(1 - ε) with hxe
  set x0 : Fin 8 → ℝ := fun _ => (-1 : ℝ) with hx0
  set y : Fin 8 → ℝ := Function.update (Function.update (Function.update xe i r) j s) k t with hy
  set y' : Fin 8 → ℝ := Function.update (Function.update (Function.update x0 i r) j s) k t with hy'
  have hWF : flipTrap.toSystem.WellFormed := flipTrap.toSystem_wellFormed
  have hxeB : ∀ a, InBox (xe a) := fun a => ⟨by simp [hxe]; linarith, by simp [hxe]; linarith⟩
  have hx0B : ∀ a, InBox (x0 a) := fun a => ⟨by simp [hx0], by simp [hx0]⟩
  have hupd : ∀ (z : Fin 8 → ℝ), (∀ a, InBox (z a)) →
      ∀ a, InBox (Function.update (Function.update (Function.update z i r) j s) k t a) := by
    intro z hz a
    by_cases hk : a = k
    · subst hk; simpa using ht
    · by_cases hj : a = j
      · subst hj; simp [hk]; exact hs
      · by_cases hi : a = i
        · subst hi; simp [hk, hj]; exact hr
        · simp [hk, hj, hi]; exact hz a
  have hyB : ∀ a, InBox (y a) := hupd xe hxeB
  have hy'B : ∀ a, InBox (y' a) := hupd x0 hx0B
  have hdiff : ∀ a, |y a - y' a| ≤ ε := by
    intro a
    by_cases hk : a = k
    · subst hk; simp [hy, hy']
      positivity
    · by_cases hj : a = j
      · subst hj; simp [hy, hy', hk]
        positivity
      · by_cases hi : a = i
        · subst hi; simp [hy, hy', hk, hj]
          positivity
        · simp [hy, hy', hk, hj, hi, hxe, hx0]
          rw [abs_of_nonneg (by linarith)]
  have hdiff2 : ∀ a, |xe a - x0 a| ≤ ε := by
    intro a; simp [hxe, hx0]; rw [abs_of_nonneg (by linarith)]
  have hL1 := totalEnergy_lipschitz_sup flipTrap.toSystem hWF hyB hy'B hdiff
  have hL2 := totalEnergy_lipschitz_sup flipTrap.toSystem hWF hxeB hx0B hdiff2
  have hge : 1 ≤ flipTrap.toSystem.totalEnergy y' := by
    rw [hy', hx0]; exact (flipTrap_boundary_trap i j k hr hs ht).2
  have h0 : flipTrap.toSystem.totalEnergy x0 = 1 := by
    rw [hx0]; exact flipTrap_allFalse_energy
  have hA := abs_le.mp hL1
  have hB := abs_le.mp hL2
  norm_num at hA hB
  linarith [hA.1, hA.2, hB.1, hB.2]

/-- [Fable] the same point still carries energy at least `1/2`, so it is far above the decoder
    threshold `1/8` — the small drop is not the small drop of an almost-solution. -/
theorem flipTrap_interior_energy_ge {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 27) :
    1 / 2 ≤ flipTrap.toSystem.totalEnergy (fun _ => -(1 - ε)) := by
  have hWF : flipTrap.toSystem.WellFormed := flipTrap.toSystem_wellFormed
  have hxeB : ∀ a : Fin 8, InBox ((fun _ => -(1 - ε) : Fin 8 → ℝ) a) :=
    fun a => ⟨by simp; linarith, by simp; linarith⟩
  have hx0B : ∀ a : Fin 8, InBox ((fun _ => (-1:ℝ) : Fin 8 → ℝ) a) :=
    fun a => ⟨by simp, by simp⟩
  have hdiff2 : ∀ a : Fin 8, |(fun _ => -(1 - ε) : Fin 8 → ℝ) a - (fun _ => (-1:ℝ) : Fin 8 → ℝ) a| ≤ ε := by
    intro a; simp; rw [abs_of_nonneg (by linarith)]
  have hL2 := totalEnergy_lipschitz_sup flipTrap.toSystem hWF hxeB hx0B hdiff2
  have h0 : flipTrap.toSystem.totalEnergy (fun _ => (-1:ℝ)) = 1 := flipTrap_allFalse_energy
  have hB := abs_le.mp hL2
  push_cast at hB
  linarith [hB.1, hB.2]

/-- [Fable] EUREKA XVIII — THE KEYSTONE CONSTANT-DROP HYPOTHESIS IS FALSE for every `c > 0`, and it
    fails already at STRICTLY INTERIOR points of energy `≥ 1/2`.  The `{1,2,3}`-sparse programme
    therefore cannot be closed by any size-independent per-step drop: its epoch count is not bounded
    by `E₀/c`, whatever `c` is chosen. -/
theorem sparseDropConstant_false (c : ℝ) (hc : 0 < c) : ¬ SparseDropConstant c := by
  intro H
  set ε : ℝ := min (1 / 27) (c / 54) with hεdef
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 / 27 := min_le_left _ _
  have hε2 : ε ≤ c / 54 := min_le_right _ _
  have hint : ∀ a : Fin 8, |(fun _ => -(1 - ε) : Fin 8 → ℝ) a| < 1 := by
    intro a; simpa using flipTrap_interior_point hε0 hε1 a
  have hE : 1 / 8 ≤ flipTrap.toSystem.totalEnergy (fun _ => -(1 - ε)) := by
    have := flipTrap_interior_energy_ge hε0 hε1; linarith
  obtain ⟨i, j, k, r, s, t, hr, hs, ht, hdrop⟩ := H 8 9 flipTrap (fun _ => -(1 - ε)) hint hE
  have hsmall := flipTrap_interior_drop_small hε0 hε1 i j k hr hs ht
  have : c ≤ 27 * ε := by linarith
  linarith

/-! ### E.  but the WEIGHTED energy escapes the same trap in ONE coordinate -/

/-- [Fable] the all-false vertex with variable `7` set true. -/
def b7 : Fin 8 → Bool := ![false, false, false, false, false, false, false, true]

theorem spinOf_b7 : spinOf b7 = Function.update (spinOf allFalse8) 7 1 := by
  funext a
  fin_cases a <;> simp [spinOf, b7, allFalse8]

/-- [Fable] weights that charge the one clause violated at the trapped vertex four times. -/
def trapWeights : Fin 9 → ℝ := fun m => if m = 1 then 4 else 1

theorem flipTrap_cl_b7 (j : Fin 9) :
    flipTrap.toSystem.clauseEnergy (spinOf b7) j = if j = 0 ∨ j = 2 ∨ j = 8 then 1 else 0 := by
  rw [clauseEnergy_spinOf_eq_ite]
  by_cases h : j = 0 ∨ j = 2 ∨ j = 8
  · have hn : ¬ (flipTrap j).holds b7 := by revert h; revert j; decide
    simp [hn, h]
  · have hp : (flipTrap j).holds b7 := by revert h; revert j; decide
    simp [hp, h]

theorem flipTrap_wEnergy_allFalse :
    flipTrap.toSystem.wEnergy trapWeights (spinOf allFalse8) = 4 := by
  unfold ClauseSystem.wEnergy
  rw [Finset.sum_congr rfl fun j _ => by rw [flipTrap_cl_allFalse j]]
  norm_num [mul_ite, trapWeights]

theorem flipTrap_wEnergy_b7 :
    flipTrap.toSystem.wEnergy trapWeights (spinOf b7) = 3 := by
  unfold ClauseSystem.wEnergy
  rw [Finset.sum_congr rfl fun j _ => by rw [flipTrap_cl_b7 j]]
  norm_num +decide [Fin.sum_univ_succ, trapWeights]

/-- [Fable] EUREKA XIX — THE EXACT PRICE OF THE TRAP: on the very instance where no `≤ 3`-coordinate
    box move lowers the unweighted energy below `1`, a SINGLE coordinate move lowers the WEIGHTED
    energy by `1` once the violated clause is charged four times.  Clause weights (the memory layer
    `a`) therefore strictly extend the reach of sparse descent: the obstruction of EUREKA XVIII is an
    obstruction to the UNWEIGHTED programme only. -/
theorem weighted_escape_beats_sparse_trap :
    flipTrap.satisfiable ∧
    flipTrap.toSystem.totalEnergy (spinOf allFalse8) = 1 ∧
    (∀ (i j k : Fin 8) (r s t : ℝ), InBox r → InBox s → InBox t →
        1 ≤ flipTrap.toSystem.totalEnergy
              (Function.update (Function.update (Function.update (fun _ => (-1:ℝ)) i r) j s) k t)) ∧
    flipTrap.toSystem.wEnergy trapWeights (spinOf allFalse8)
      - flipTrap.toSystem.wEnergy trapWeights (Function.update (spinOf allFalse8) 7 1) = 1 := by
  refine ⟨flipTrap_satisfiable, ?_, fun i j k r s t hr hs ht => (flipTrap_boundary_trap i j k hr hs ht).2, ?_⟩
  · rw [spinOf_allFalse]; exact flipTrap_allFalse_energy
  · rw [← spinOf_b7, flipTrap_wEnergy_allFalse, flipTrap_wEnergy_b7]; norm_num

end
