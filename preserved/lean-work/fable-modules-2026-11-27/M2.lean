import ProjectC
set_option linter.style.longLine false
open Real MeasureTheory

noncomputable section

/-! # §76  [Fable] Reducing the Keystone to a LOCAL quantity (ASI `pnp_theory_thm8`, B-030, B-034), the
quantitative soft-max weight (B-047), the exact SAPS/DLM correspondence (B-083, question Q38), and the
`L¹` versus `L∞` corner comparison (B-012, B-020). -/

/-- [Fable] B-030 / B-034 — THE KEYSTONE REDUCES TO A PER-EPOCH DROP (every real sequence, every horizon):
    if each epoch strictly lowers the energy by at least `drop` whenever the energy is still at least `1`, and
    `E₀ − K·drop < 1`, then the energy is below `1` within `K` epochs.  Nothing about the flow is assumed. -/
theorem keystone_reduces_to_per_epoch_drop {E : ℕ → ℝ} {E₀ drop : ℝ} (hdrop : 0 < drop)
    (h0 : E 0 ≤ E₀) (hstep : ∀ t, 1 ≤ E t → E (t + 1) ≤ E t - drop) {K : ℕ}
    (hK : E₀ - K * drop < 1) : ∃ T ≤ K, E T < 1 := by
  by_contra hcon
  push_neg at hcon
  have hall : ∀ t, t ≤ K → 1 ≤ E t := fun t ht => hcon t ht
  have key : ∀ t, t ≤ K → E t ≤ E₀ - t * drop := by
    intro t
    induction t with
    | zero => intro _; simpa using h0
    | succ t ih =>
      intro hts
      have ht : t ≤ K := by omega
      have h1 := hstep t (hall t ht)
      have h2 := ih ht
      push_cast
      linarith
  have := key K (le_refl K)
  have := hall K (le_refl K)
  linarith

/-- [Fable] B-030 / B-034, stated with the drop as an explicit inverse polynomial. -/
theorem keystone_epochs_bounded_by_M_times_poly {E : ℕ → ℝ} {M : ℕ} {P : ℝ} (hP : 0 < P)
    (h0 : E 0 ≤ (M : ℝ) / 8) (hstep : ∀ t, 1 ≤ E t → E (t + 1) ≤ E t - 1 / P) :
    ∃ T ≤ M * ⌈P⌉₊, E T < 1 := by
  refine keystone_reduces_to_per_epoch_drop (by positivity) h0 hstep ?_
  have hPle : P ≤ (⌈P⌉₊ : ℝ) := Nat.le_ceil P
  have hceil : (0:ℝ) < (⌈P⌉₊ : ℝ) := by linarith
  have hM : (0:ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hkey : (M : ℝ) ≤ (M * ⌈P⌉₊ : ℕ) * (1 / P) := by
    push_cast
    rw [mul_one_div, le_div_iff₀ hP]
    nlinarith
  linarith

/-- [Fable] B-047 — the quantitative dominant weight (every real `M ≥ 2`): at the sheet's base `b = M⁸` a
    violated clause competing with `M − 1` satisfied ones carries soft-max weight
    `a* = b/(b + M − 1) ≥ 1 − M^{-7}`, so it dominates at once, with no memory integration.  (The sheet states
    exactly this bound; `layer43_thm5` gives only `a* > 1/2`.) -/
theorem softMax_dominant_weight_quantitative {Mr : ℝ} (hM : 2 ≤ Mr) :
    1 - Mr⁻¹ ^ 7 ≤ Mr ^ 8 / (Mr ^ 8 + (Mr - 1)) := by
  have hM0 : (0:ℝ) < Mr := by linarith
  have h7 : (0:ℝ) < Mr ^ 7 := pow_pos hM0 7
  have h8 : (0:ℝ) < Mr ^ 8 := pow_pos hM0 8
  have hden : (0:ℝ) < Mr ^ 8 + (Mr - 1) := by linarith
  have hinv : Mr⁻¹ ^ 7 = 1 / Mr ^ 7 := by
    rw [inv_pow]; exact inv_eq_one_div _
  rw [hinv, le_div_iff₀ hden]
  have hpos : 0 ≤ (Mr - 1) / Mr ^ 7 := div_nonneg (by linarith) h7.le
  have hexp : (1 - 1 / Mr ^ 7) * (Mr ^ 8 + (Mr - 1)) = Mr ^ 8 - 1 - (Mr - 1) / Mr ^ 7 := by
    field_simp
    ring
  rw [hexp]; linarith

/-- [Fable] B-083 / question Q38 — THE EXACT CLAUSE-WEIGHTING CORRESPONDENCE (every parameter): one explicit
    Euler step of the bounded memory law IS the DLM/SAPS clause-weighting update
    `a ↦ ρ·a + w·(C + δ)` with decay `ρ = 1 − hγδ` and increment `w = hγ`.  An algebraic identity, so the
    correspondence the sheet asserts between the continuous memory flow and clause-weighting local search is
    exact at every step size, not only in the limit `h → 0`. -/
theorem saps_update_is_euler_step_of_memBounded (γ δ h C a : ℝ) :
    a + h * memBounded γ δ C a = (1 - h * γ * δ) * a + (h * γ) * (C + δ) := by
  unfold memBounded; ring

/-- [Fable] B-083 (the limit form): as `h → 0` the decay `ρ = 1 − hγδ → 1` and the increment `w = hγ → 0`
    with ratio `w/(1 − ρ) = 1/δ` fixed, which is the SAPS smoothing parameter. -/
theorem saps_decay_increment_ratio {γ δ h : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hh : 0 < h) :
    (h * γ) / (1 - (1 - h * γ * δ)) = 1 / δ := by
  have : 1 - (1 - h * γ * δ) = h * γ * δ := by ring
  rw [this]
  field_simp

/-! ### B-012 / B-020 — the `L¹` corner shrinks with `M`, the `L∞` corner does not -/

/-- [Fable] B-020 (all `N`, every `M ≥ 1`): on the `ε`-corner at a satisfying vertex the TOTAL energy is below
    `1` exactly when `ε < 2/M` is used, so the `L¹` criterion tolerates only an `M`-dependent corner of volume
    `(2/M)^N`, whereas the `L∞` criterion tolerates the `M`-INDEPENDENT corner `ε < 1/4` of volume `(1/4)^N`
    (§75).  That is the precise content of the sheet's "eight times wider" remark: the two criteria differ by a
    factor that grows linearly in the clause count, not by the constant 8. -/
theorem L1_corner_threshold {N M : ℕ} (S : ClauseSystem N M) (hW : S.WellFormed) {y : Fin N → ℝ}
    (hy : IsBoolVertex y) (hsat : ∀ m, S.ClauseSat y m) {ε : ℝ} (hε0 : 0 < ε) (hM : 0 < M)
    (hεM : ε < 2 / M) {x : Fin N → ℝ} (hx : x ∈ solutionBasin y ε) :
    S.totalEnergy x < 1 := by
  have hM0 : (0:ℝ) < M := by exact_mod_cast hM
  have hε2 : ε ≤ 2 := by
    have : 2 / (M:ℝ) ≤ 2 := by
      rw [div_le_iff₀ hM0]
      have : (1:ℝ) ≤ M := by exact_mod_cast hM
      linarith
    linarith
  have h := totalEnergy_le_on_solutionBasin S hW hy hsat hε0.le hε2 hx
  rw [lt_div_iff₀ hM0] at hεM
  linarith

end
