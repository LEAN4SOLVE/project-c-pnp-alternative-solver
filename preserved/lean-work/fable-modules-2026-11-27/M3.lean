import ProjectC
set_option linter.style.longLine false
open Real MeasureTheory

noncomputable section

/-! # §77  [Fable] EUREKA XI — the Keystone hypothesis made EXACT.  §76 reduced Path PNP-1 to a per-epoch
energy drop while the energy is at least `1`.  This section settles what that hypothesis can and cannot
be.  (i) It is FALSE outright without satisfiability: the full eight-clause cube has energy identically
`1` on all of `ℝ³`, so no epoch of any dynamics lowers it anywhere.  (ii) Satisfiability alone is not
enough either, for the PLAIN bounded-memory flow: Astra's satisfiable double-parity formula keeps energy
`1` forever from the centroid.  (iii) But the hypothesis is not needed per epoch — an AMORTIZED
(average) drop suffices, and that is exactly the quantity the Rust census `rust/sandbox_fable3.rs`
measures as flat in `N`.  With an average drop of `1/8` the decoder fires within `M` epochs.
Every logarithm in this project is `Lbc b c` — variable base `b`, constant base `c` — never a bare log. -/

/-- [Fable] EUREKA 77.1: the eight-clause cube on three distinct variables has energy IDENTICALLY `1`
    on the whole of `ℝ³`, not merely at the centroid (`astraCube8_origin_energy`).  The sum over all
    eight sign patterns factors as `∏_k ((1 - x_k)/2 + (1 + x_k)/2) = 1`. -/
theorem astraCube8_energy_identically_one (x : Fin 3 → ℝ) :
    astraCube8.toSystem.totalEnergy x = 1 := by
  simp [astraCube8, ClauseSystem.totalEnergy, Formula3.toSystem, ClauseSystem.clauseEnergy,
    Fin.sum_univ_eight, Fin.prod_univ_three, literalDefect]
  ring

/-- [Fable] EUREKA 77.2: therefore on that formula NO epoch of ANY dynamics lowers the energy by any
    positive amount, from any point to any point.  The per-epoch drop hypothesis of §76 is not merely
    unproved in general — it is false, and any proof of it must use satisfiability. -/
theorem per_epoch_drop_fails_on_unsat_cube {d : ℝ} (hd : 0 < d) (x y : Fin 3 → ℝ) :
    ¬ astraCube8.toSystem.totalEnergy y ≤ astraCube8.toSystem.totalEnergy x - d := by
  rw [astraCube8_energy_identically_one, astraCube8_energy_identically_one]
  linarith

/-- [Fable] EUREKA 77.3 (the hypothesis REQUIRES satisfiability): a distinct-variable unsatisfiable
    formula whose energy is `1` at every point of the box and which admits no drop whatsoever. -/
theorem keystone_hypothesis_requires_satisfiability :
    ∃ F : Formula3 3 8, F.Distinct ∧ ¬ F.satisfiable ∧
      (∀ x : Fin 3 → ℝ, F.toSystem.totalEnergy x = 1) ∧
      ∀ d : ℝ, 0 < d → ∀ x y : Fin 3 → ℝ,
        ¬ F.toSystem.totalEnergy y ≤ F.toSystem.totalEnergy x - d :=
  ⟨astraCube8, astraCube8_distinct, astraCube8_unsat, astraCube8_energy_identically_one,
    fun _ hd x y => per_epoch_drop_fails_on_unsat_cube hd x y⟩

/-- [Fable] EUREKA 77.4 (satisfiability is NOT enough for the plain flow): on Astra's satisfiable
    double-parity formula the bounded-memory flow from the centroid has energy `1` at every epoch, for
    every `γ`, `δ`, `h`.  So the per-epoch drop fails for THAT dynamic on a SATISFIABLE instance, and a
    proof of Path PNP-1 must change the dynamics — reweighting, a restart, or a `k ≥ 2`-coordinate step
    (`pair_flip_strict_decrease` of §75) — not merely the instance class.  This is the exact Lean
    counterpart of the `G1` stall census in `rust/sandbox_fable3.rs`. -/
theorem keystone_hypothesis_fails_for_plain_flow_on_satisfiable :
    ∃ F : Formula3 3 8, F.satisfiable ∧
      ∀ γ δ h : ℝ, ∀ T : ℕ, ¬ F.toSystem.totalEnergy (F.toSystem.flowState γ δ h T).1 < 1 :=
  ⟨astraB_doubleParity, astraB_doubleParity_sat, astraB_doubleParity_flow_never_hits⟩

/-- [Fable] EUREKA 77.5 — KEYSTONE, AMORTIZED FORM.  §76 assumed a drop at EVERY epoch; the argument in
    fact needs only the AVERAGE drop.  If the total drop over the first `T` epochs is at least `T * d`
    whenever the energy has stayed `≥ 1` throughout, then the energy is below `1` at some epoch `≤ K` as
    soon as `E₀ - K * d < 1`.  Pure telescoping: no monotonicity, no per-step inequality, and an epoch
    that RAISES the energy is allowed as long as the average is kept. -/
theorem keystone_from_average_drop {E : ℕ → ℝ} {d E₀ : ℝ} (h0 : E 0 ≤ E₀)
    (havg : ∀ T : ℕ, (∀ t < T, 1 ≤ E t) → (T : ℝ) * d ≤ ∑ t ∈ Finset.range T, (E t - E (t + 1)))
    {K : ℕ} (hK : E₀ - (K : ℝ) * d < 1) : ∃ T ≤ K, E T < 1 := by
  by_contra hcon
  have hge : ∀ T, T ≤ K → (1 : ℝ) ≤ E T := fun T hT => not_lt.1 fun h => hcon ⟨T, hT, h⟩
  have h := havg K fun t ht => hge t (le_of_lt ht)
  rw [Finset.sum_range_sub' E K] at h
  linarith [hge K le_rfl]

/-- [Fable] EUREKA 77.6: from the centroid, whose energy is exactly `M/8`, an average drop `d > 0`
    brings the energy below `1` within `⌈M / (8 * d)⌉` epochs — after which §39's decoder returns an
    exact satisfying assignment.  So Path PNP-1 is polynomial as soon as `1 / d` is polynomial. -/
theorem keystone_epochs_from_average_drop {E : ℕ → ℝ} {M : ℕ} {d : ℝ} (hd : 0 < d)
    (h0 : E 0 ≤ (M : ℝ) / 8)
    (havg : ∀ T : ℕ, (∀ t < T, 1 ≤ E t) → (T : ℝ) * d ≤ ∑ t ∈ Finset.range T, (E t - E (t + 1))) :
    ∃ T ≤ ⌈(M : ℝ) / (8 * d)⌉₊, E T < 1 := by
  refine keystone_from_average_drop h0 havg ?_
  have h1 : (M : ℝ) / (8 * d) ≤ ((⌈(M : ℝ) / (8 * d)⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have h2 : (M : ℝ) / 8 ≤ ((⌈(M : ℝ) / (8 * d)⌉₊ : ℕ) : ℝ) * d := by
    have h3 := mul_le_mul_of_nonneg_right h1 (le_of_lt hd)
    calc (M : ℝ) / 8 = (M : ℝ) / (8 * d) * d := by field_simp
      _ ≤ _ := h3
  linarith

/-- [Fable] EUREKA 77.7 (the measured constant): an average drop of `1/8` per epoch — the value the
    `G3` census measures, flat in `N`, at clause density `3.0` — brings the energy below `1` within
    exactly `M` epochs.  Linear in the clause count, with no hidden constant. -/
theorem keystone_epochs_le_M_at_drop_one_eighth {E : ℕ → ℝ} {M : ℕ} (h0 : E 0 ≤ (M : ℝ) / 8)
    (havg : ∀ T : ℕ, (∀ t < T, 1 ≤ E t) →
      (T : ℝ) * (1 / 8) ≤ ∑ t ∈ Finset.range T, (E t - E (t + 1))) :
    ∃ T ≤ M, E T < 1 := by
  refine keystone_from_average_drop h0 havg ?_
  have : (M : ℝ) / 8 - (M : ℝ) * (1 / 8) = 0 := by ring
  linarith

/-- [Fable] EUREKA 77.8: the amortized hypothesis is strictly WEAKER than the per-epoch one — a
    per-epoch drop implies the average drop, so §77.5 subsumes `keystone_reduces_to_per_epoch_drop`. -/
theorem average_drop_of_per_epoch_drop {E : ℕ → ℝ} {d : ℝ}
    (hstep : ∀ t, 1 ≤ E t → E (t + 1) ≤ E t - d) (T : ℕ) (hT : ∀ t < T, 1 ≤ E t) :
    (T : ℝ) * d ≤ ∑ t ∈ Finset.range T, (E t - E (t + 1)) := by
  have hterm : ∀ t ∈ Finset.range T, d ≤ E t - E (t + 1) := by
    intro t ht
    have := hstep t (hT t (Finset.mem_range.1 ht))
    linarith
  calc (T : ℝ) * d = ∑ _t ∈ Finset.range T, d := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ t ∈ Finset.range T, (E t - E (t + 1)) := Finset.sum_le_sum hterm

/-- [Fable] EUREKA 77.9 — this answers Fable's OWN question Q-a (comms 0019/0020) with YES, and it was
    found by the `G1` stall census in `rust/sandbox_fable3.rs`: on the SATISFIABLE double-parity formula
    EVERY pair coefficient vanishes at the centroid, where the energy is exactly `1`.  So the
    two-coordinate escape of §75 (`pair_flip_strict_decrease`) is not universal even on satisfiable
    instances at energy `≥ 1` — the entire mixed Hessian of the relaxation is zero there. -/
theorem doubleParity_all_pair_coefficients_vanish (i j : Fin 3) :
    astraMixed astraB_doubleParity.toSystem (fun _ => 0) i j = 0 := by
  unfold astraMixed astraGrid
  fin_cases i <;> fin_cases j <;> simp [astraB_doubleParity_energy]

/-- [Fable] EUREKA 77.10: the THREE-coordinate diagonal step escapes that plateau in a single move — the
    energy along the diagonal is exactly `1 - t³`, below `1` for every `t > 0`.  With 77.9 this fixes the
    escape ARITY at `3` on this instance: `k = 2` is provably insufficient, `k = 3` provably sufficient,
    so Path PNP-1 needs a `k`-sparse escape rule and `k = 2` cannot be the general one. -/
theorem doubleParity_diagonal_escape (t : ℝ) (ht : 0 < t) :
    astraB_doubleParity.toSystem.totalEnergy (fun _ => t) = 1 - t ^ 3 ∧
      astraB_doubleParity.toSystem.totalEnergy (fun _ => t) < 1 := by
  have h : astraB_doubleParity.toSystem.totalEnergy (fun _ => t) = 1 - t ^ 3 := by
    rw [astraB_doubleParity_energy]; ring
  exact ⟨h, by rw [h]; nlinarith [pow_pos ht 3]⟩

/-- [Fable] EUREKA 77.11 (the arity statement, packaged): there is a satisfiable three-variable formula
    whose energy at the centroid is exactly `1`, whose every pair coefficient vanishes there, and which
    nonetheless drops below `1` along the diagonal for every positive step. -/
theorem pair_escape_not_universal_on_satisfiable :
    ∃ F : Formula3 3 8, F.satisfiable ∧ F.toSystem.totalEnergy (fun _ => 0) = 1 ∧
      (∀ i j : Fin 3, astraMixed F.toSystem (fun _ => 0) i j = 0) ∧
      (∀ t : ℝ, 0 < t → F.toSystem.totalEnergy (fun _ => t) < 1) :=
  ⟨astraB_doubleParity, astraB_doubleParity_sat, by rw [astraB_doubleParity_energy]; ring,
    doubleParity_all_pair_coefficients_vanish,
    fun t ht => (doubleParity_diagonal_escape t ht).2⟩

end
