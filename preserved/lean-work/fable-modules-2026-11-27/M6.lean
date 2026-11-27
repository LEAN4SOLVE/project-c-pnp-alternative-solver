import ProjectC
set_option linter.style.longLine false

noncomputable section

/-! # §81  [Fable] EUREKA XII — the soft-max potential CANNOT certify the decoder's threshold.
§78 and §80 descend the soft-max potential `Φ_b(x) = log_b (Σ_m b^{C̃_m(x)})`, and §39/§78 decode from
`E(x) < 1` where `E = Σ_m C̃_m`.  Those two numbers are not comparable in the direction the ASI's Path
PNP-1 needs: `Φ` is a smoothed MAXIMUM of the clause energies (`astra_softmax_lower`,
`astra_softmax_upper`), while the decoder's threshold is on their SUM.  At the deterministic centroid, for
EVERY clause system and all `N`, `M ≥ 8`, the potential is already at most `1/4` while the total energy is
`M/8 ≥ 1`.  So `{Φ < 1}` is not contained in `{E < 1}`: driving `Φ` below `1` is not the keystone, and a
descent on `Φ` alone — however fast — cannot certify a satisfying assignment.  This is the exact Lean
counterpart of the `S2` census in `rust/sandbox_fable4.rs`, where the ordered sweep of §80 lowers `Φ`
monotonically yet never brings the total energy below `1`.  All bases are named; no bare log appears. -/

/-- [Fable] `M ≥ 2` makes the soft-max base `M^8` admissible. -/
theorem one_lt_M_pow_eight {M : ℕ} (hM : 2 ≤ M) : (1 : ℝ) < (M : ℝ) ^ 8 := by
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have h2 : (4 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have h4 : (16 : ℝ) ≤ (M : ℝ) ^ 4 := by nlinarith [sq_nonneg ((M : ℝ) ^ 2 - 4)]
  nlinarith [sq_nonneg ((M : ℝ) ^ 4 - 16)]

/-- [Fable] every clause has energy exactly `1/8` at the centroid, for all `N`, `M`, with no hypothesis on
    the polarities: `literalDefect q 0 = 1/2` whatever `q` is. -/
theorem clauseEnergy_origin_eq_eighth {N M : ℕ} (S : ClauseSystem N M) (m : Fin M) :
    S.clauseEnergy (fun _ => 0) m = 1 / 8 := by
  unfold ClauseSystem.clauseEnergy literalDefect
  rw [Fin.prod_univ_three]
  norm_num

/-- [Fable] §81.1: at `b = M^8` the soft-max potential at the centroid is between `1/8` and `1/4`, for
    every clause system and every `M ≥ 2`. -/
theorem softmax_origin_sandwich {N M : ℕ} (S : ClauseSystem N M) (hM : 2 ≤ M) :
    1 / 8 ≤ Real.logb ((M : ℝ) ^ 8) (∑ m, ((M : ℝ) ^ 8) ^ S.clauseEnergy (fun _ => 0) m) ∧
      Real.logb ((M : ℝ) ^ 8) (∑ m, ((M : ℝ) ^ 8) ^ S.clauseEnergy (fun _ => 0) m) ≤ 1 / 4 := by
  have hM0 : 0 < M := lt_of_lt_of_le (by norm_num) hM
  have hMr : (1 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hb : (1 : ℝ) < (M : ℝ) ^ 8 := one_lt_M_pow_eight hM
  refine ⟨?_, ?_⟩
  · have h := astra_softmax_lower hb (fun m => S.clauseEnergy (fun _ => 0) m)
      (⟨0, Nat.pos_of_ne_zero (by omega)⟩ : Fin M)
    rwa [clauseEnergy_origin_eq_eighth] at h
  · have h := astra_softmax_upper hM0 hb (fun m => S.clauseEnergy (fun _ => 0) m) (1 / 8)
      (fun m => le_of_eq (clauseEnergy_origin_eq_eighth S m))
    rw [astra_logb_pow8_self hM] at h
    linarith

/-- [Fable] §81.2 — THE OBSTRUCTION: for every clause system with at least `8` clauses, the centroid lies
    in the sublevel set `{Φ < 1}` of the soft-max potential and yet has total energy at least `1`.  So the
    decoder's threshold cannot be reached by bounding `Φ`, and the sheet's identification of the two is
    unsound in the direction Path PNP-1 uses it. -/
theorem softmax_sublevel_does_not_bound_energy {N M : ℕ} (S : ClauseSystem N M) (hM : 8 ≤ M) :
    Real.logb ((M : ℝ) ^ 8) (∑ m, ((M : ℝ) ^ 8) ^ S.clauseEnergy (fun _ => 0) m) < 1 ∧
      1 ≤ S.totalEnergy (fun _ => 0) := by
  have h2 : 2 ≤ M := le_trans (by norm_num) hM
  refine ⟨lt_of_le_of_lt (softmax_origin_sandwich S h2).2 (by norm_num), ?_⟩
  rw [totalEnergy_origin]
  have : (8 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  linarith

/-- [Fable] §81.3: hence the two sublevel sets are genuinely different — for every `N` and every `M ≥ 8`
    there is a box point (the centroid, which is where Path PNP-1 starts) in `{Φ < 1} \ {E < 1}`. -/
theorem softmax_sublevel_strictly_larger {N M : ℕ} (S : ClauseSystem N M) (hM : 8 ≤ M) :
    ∃ x : Fin N → ℝ, (∀ i, InBox (x i)) ∧
      Real.logb ((M : ℝ) ^ 8) (∑ m, ((M : ℝ) ^ 8) ^ S.clauseEnergy x m) < 1 ∧
      ¬ S.totalEnergy x < 1 := by
  obtain ⟨h1, h2⟩ := softmax_sublevel_does_not_bound_energy S hM
  exact ⟨fun _ => 0, fun _ => ⟨by norm_num, by norm_num⟩, h1, not_lt.2 h2⟩

/-- [Fable] §81.4: the right reading.  `Φ` is a smoothed maximum: it is at least the largest clause energy
    and at most that plus `log_b M`, so a bound on `Φ` bounds only the WORST clause.  The decoder needs the
    SUM, and the sum can exceed the worst clause by a factor `M`.  At `b = M^8` the smoothing gap is
    `1/8`. -/
theorem softmax_bounds_max_not_sum {N M : ℕ} (S : ClauseSystem N M) (hM : 2 ≤ M) (x : Fin N → ℝ)
    (m : Fin M) :
    S.clauseEnergy x m ≤ Real.logb ((M : ℝ) ^ 8) (∑ k, ((M : ℝ) ^ 8) ^ S.clauseEnergy x k) ∧
      S.totalEnergy x ≤ (M : ℝ) * ⨆ k, S.clauseEnergy x k := by
  have hMr : (1 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hb : (1 : ℝ) < (M : ℝ) ^ 8 := one_lt_M_pow_eight hM
  refine ⟨astra_softmax_lower hb (fun k => S.clauseEnergy x k) m, ?_⟩
  unfold ClauseSystem.totalEnergy
  calc ∑ k, S.clauseEnergy x k ≤ ∑ _k : Fin M, ⨆ j, S.clauseEnergy x j := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact le_ciSup (f := fun j => S.clauseEnergy x j) (Finite.bddAbove_range _) k
    _ = (M : ℝ) * ⨆ j, S.clauseEnergy x j := by
        rw [Finset.sum_const, nsmul_eq_mul]
        simp

end
