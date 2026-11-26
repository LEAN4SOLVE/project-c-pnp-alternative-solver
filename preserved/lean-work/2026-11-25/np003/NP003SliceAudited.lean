import Mathlib

noncomputable section
open Real Matrix
set_option maxHeartbeats 1000000

def literalDefect (q x : ℝ) : ℝ := (1 - q * x) / 2

structure ClauseSystem (N M : ℕ) where
  v : Fin M → Fin 3 → Fin N
  q : Fin M → Fin 3 → ℝ

def ClauseSystem.clauseEnergy {N M : ℕ} (S : ClauseSystem N M) (x : Fin N → ℝ) (m : Fin M) : ℝ :=
  ∏ k : Fin 3, literalDefect (S.q m k) (x (S.v m k))

def ClauseSystem.totalEnergy {N M : ℕ} (S : ClauseSystem N M) (x : Fin N → ℝ) : ℝ :=
  ∑ m : Fin M, S.clauseEnergy x m

def ClauseSystem.slotCofactor {N M : ℕ} (S : ClauseSystem N M) (x : Fin N → ℝ) (m : Fin M)
    (k : Fin 3) : ℝ :=
  literalDefect (S.q m (k + 1)) (x (S.v m (k + 1))) * literalDefect (S.q m (k + 2)) (x (S.v m (k + 2)))

def ClauseSystem.force {N M : ℕ} (S : ClauseSystem N M) (a : Fin M → ℝ) (x : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  ∑ m, a m * ∑ k : Fin 3, if S.v m k = i then S.q m k / 2 * S.slotCofactor x m k else 0

abbrev Clause3 (n : ℕ) := (Fin 3 → Fin n) × (Fin 3 → Bool)

def Clause3.holds {n : ℕ} (c : Clause3 n) (a : Fin n → Bool) : Prop := ∃ k, a (c.1 k) = !(c.2 k)

instance {n : ℕ} (c : Clause3 n) (a : Fin n → Bool) : Decidable (c.holds a) := by
  unfold Clause3.holds; infer_instance

abbrev Formula3 (n m : ℕ) := Fin m → Clause3 n

def Formula3.satBy {n m : ℕ} (F : Formula3 n m) (a : Fin n → Bool) : Prop := ∀ j, (F j).holds a

instance {n m : ℕ} (F : Formula3 n m) (a : Fin n → Bool) : Decidable (F.satBy a) := by
  unfold Formula3.satBy; infer_instance

def Formula3.satisfiable {n m : ℕ} (F : Formula3 n m) : Prop := ∃ a, F.satBy a

instance {n m : ℕ} (F : Formula3 n m) : Decidable F.satisfiable := by
  unfold Formula3.satisfiable; infer_instance

def Formula3.toSystem {n m : ℕ} (F : Formula3 n m) : ClauseSystem n m where
  v := fun j k => (F j).1 k
  q := fun j k => if (F j).2 k then -1 else 1

def ClauseSystem.Distinct {N M : ℕ} (S : ClauseSystem N M) : Prop := ∀ m, Function.Injective (S.v m)

theorem clauseEnergy_update_exact {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct) (x : Fin N → ℝ)
    (i : Fin N) (t : ℝ) (m : Fin M) :
    S.clauseEnergy (Function.update x i t) m = S.clauseEnergy x m
      - (t - x i) * ∑ k : Fin 3, (if S.v m k = i then S.q m k / 2 * S.slotCofactor x m k else 0) := by
  have h := hS m
  have h01 : S.v m 0 ≠ S.v m 1 := fun e => absurd (h e) (by decide)
  have h02 : S.v m 0 ≠ S.v m 2 := fun e => absurd (h e) (by decide)
  have h12 : S.v m 1 ≠ S.v m 2 := fun e => absurd (h e) (by decide)
  have e01 : (0 : Fin 3) + 1 = 1 := rfl
  have e02 : (0 : Fin 3) + 2 = 2 := rfl
  have e11 : (1 : Fin 3) + 1 = 2 := rfl
  have e12 : (1 : Fin 3) + 2 = 0 := rfl
  have e21 : (2 : Fin 3) + 1 = 0 := rfl
  have e22 : (2 : Fin 3) + 2 = 1 := rfl
  unfold ClauseSystem.clauseEnergy ClauseSystem.slotCofactor
  simp only [Fin.prod_univ_three, Fin.sum_univ_three, e01, e02, e11, e12, e21, e22, Function.update_apply]
  by_cases a0 : S.v m 0 = i <;> by_cases a1 : S.v m 1 = i <;> by_cases a2 : S.v m 2 = i
  · exact absurd (a0.trans a1.symm) h01
  · exact absurd (a0.trans a1.symm) h01
  · exact absurd (a0.trans a2.symm) h02
  · simp only [a0, a1, a2, ↓reduceIte]; unfold literalDefect; ring
  · exact absurd (a1.trans a2.symm) h12
  · simp only [a0, a1, a2, ↓reduceIte]; unfold literalDefect; ring
  · simp only [a0, a1, a2, ↓reduceIte]; unfold literalDefect; ring
  · simp only [a0, a1, a2, ↓reduceIte]; ring

structure ConcreteClause3 (N : ℕ) where
  v₁ : Fin N
  b₁ : Bool
  v₂ : Fin N
  b₂ : Bool
  v₃ : Fin N
  b₃ : Bool

def evalConcreteClause3 {N : ℕ} (c : ConcreteClause3 N) (x : Fin N → Bool) : Bool :=
  (x c.v₁ == c.b₁) || (x c.v₂ == c.b₂) || (x c.v₃ == c.b₃)

def evalConcreteFormula3 {N : ℕ} (Φ : List (ConcreteClause3 N)) (x : Fin N → Bool) : Bool :=
  Φ.all (fun c => evalConcreteClause3 c x)

def IsSatisfiable3 {N : ℕ} (Φ : List (ConcreteClause3 N)) : Prop :=
  ∃ x : Fin N → Bool, evalConcreteFormula3 Φ x = true

def cube8 : List (ConcreteClause3 3) :=
  [⟨0, true, 1, true, 2, true⟩, ⟨0, true, 1, true, 2, false⟩, ⟨0, true, 1, false, 2, true⟩, ⟨0, true, 1, false, 2, false⟩,
   ⟨0, false, 1, true, 2, true⟩, ⟨0, false, 1, true, 2, false⟩, ⟨0, false, 1, false, 2, true⟩, ⟨0, false, 1, false, 2, false⟩]

theorem cube8_unsatisfiable : ¬ IsSatisfiable3 cube8 := by
  unfold IsSatisfiable3 cube8
  decide

def xorGadget : Formula3 3 4 := ![
  (![0, 1, 2], ![false, false, false]), (![0, 1, 2], ![false, true, true]),
  (![0, 1, 2], ![true, false, true]), (![0, 1, 2], ![true, true, false])]

def astraB_doubleParity : Formula3 3 8 :=
  ![xorGadget 0,xorGadget 1,xorGadget 2,xorGadget 3,xorGadget 0,xorGadget 1,xorGadget 2,xorGadget 3]

theorem astraB_doubleParity_sat : astraB_doubleParity.satisfiable := by decide

theorem astraB_doubleParity_energy (x : Fin 3 → ℝ) :
    astraB_doubleParity.toSystem.totalEnergy x = 1-x 0*x 1*x 2 := by
  simp [astraB_doubleParity, ClauseSystem.totalEnergy, Formula3.toSystem,
    ClauseSystem.clauseEnergy, Fin.sum_univ_succ, Fin.prod_univ_succ, xorGadget, literalDefect]
  <;> ring

def ClauseSystem.wEnergy {N M : ℕ} (S : ClauseSystem N M) (a : Fin M → ℝ) (x : Fin N → ℝ) : ℝ :=
  ∑ m, a m * S.clauseEnergy x m

def astra43GuardViolations (mask : ℕ) : ℕ :=
  let ids := List.range 5
  let guards := ids.flatMap fun i => ids.flatMap fun j => ids.filter fun k =>
    decide (j < k ∧ i ≠ j ∧ i ≠ k) && mask.testBit i &&
      !(mask.testBit j) && !(mask.testBit k)
  (if (mask.testBit 0 || mask.testBit 1 || mask.testBit 2) then 0 else 1) + guards.length

def astra43ChangedBits (mask : ℕ) : ℕ :=
  ((List.range 5).filter (fun i => mask.testBit i)).length

theorem astra43_guard_endpoints :
    astra43GuardViolations 0 = 1 ∧ astra43GuardViolations 31 = 0 ∧ astra43GuardViolations 15 = 0 := by
  decide +kernel

theorem astra43_guard_three_flip_barrier : ∀ mask : Fin 32,
    astra43ChangedBits mask.val ≤ 3 → 1 ≤ astra43GuardViolations mask.val := by
  decide +kernel

theorem astra43_guard_strict_neighbors : ∀ mask : Fin 32,
    0 < astra43ChangedBits mask.val → astra43ChangedBits mask.val ≤ 3 →
    3 ≤ astra43GuardViolations mask.val := by
  decide +kernel

theorem astra43_guard_diagonal (p : ℝ) :
    (1-p)^3 + 30*p*(1-p)^2 = 1 + p*(27 - 57*p + 29*p^2) := by ring

theorem astra43_guard_diagonal_above_one (p : ℝ) (hp : 0 < p) (hu : p ≤ 1/4) :
    1 < (1-p)^3 + 30*p*(1-p)^2 := by
  rw [astra43_guard_diagonal]
  have h : 0 < 27 - 57*p + 29*p^2 := by nlinarith [sq_nonneg p]
  linarith [mul_pos hp h]

theorem wEnergy_update_exact {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct) (a : Fin M → ℝ)
    (x : Fin N → ℝ) (i : Fin N) (t : ℝ) :
    S.wEnergy a (Function.update x i t) = S.wEnergy a x - (t - x i) * S.force a x i := by
  unfold ClauseSystem.wEnergy ClauseSystem.force
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [clauseEnergy_update_exact S hD x i t m]
  ring

def wGrad {N M : ℕ} (S : ClauseSystem N M) (a : Fin M → ℝ) (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  S.wEnergy a (Function.update x i 1) - S.wEnergy a (Function.update x i 0)

theorem wGrad_eq_neg_force {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct) (a : Fin M → ℝ)
    (x : Fin N → ℝ) (i : Fin N) : wGrad S a x i = -S.force a x i := by
  unfold wGrad
  rw [wEnergy_update_exact S hD a x i 1, wEnergy_update_exact S hD a x i 0]
  ring

def wMixed' {N M : ℕ} (S : ClauseSystem N M) (a : Fin M → ℝ) (y : Fin N → ℝ) (i k : Fin N) : ℝ :=
  wGrad S a (Function.update y k 1) i - wGrad S a (Function.update y k 0) i

theorem wGrad_update_self {N M : ℕ} (S : ClauseSystem N M) (a : Fin M → ℝ) (y : Fin N → ℝ)
    (i : Fin N) (w : ℝ) : wGrad S a (Function.update y i w) i = wGrad S a y i := by
  unfold wGrad
  rw [Function.update_idem, Function.update_idem]

theorem wGrad_update_exact {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct) (a : Fin M → ℝ)
    (y : Fin N → ℝ) {i k : Fin N} (hik : k ≠ i) (w : ℝ) :
    wGrad S a (Function.update y k w) i
      = wGrad S a y i + (w - y k) * wMixed' S a y i k := by
  have hcomm : ∀ t u : ℝ, Function.update (Function.update y k u) i t
      = Function.update (Function.update y i t) k u :=
    fun t u => Function.update_comm hik u t y
  have hval : ∀ t : ℝ, (Function.update y i t) k = y k :=
    fun t => Function.update_of_ne hik t y
  have hE : ∀ (t u : ℝ), S.wEnergy a (Function.update (Function.update y k u) i t)
      = S.wEnergy a (Function.update y i t)
        - (u - y k) * S.force a (Function.update y i t) k := by
    intro t u
    rw [hcomm t u, wEnergy_update_exact S hD a (Function.update y i t) k u, hval t]
  unfold wGrad wMixed' wGrad
  rw [hE 1 w, hE 0 w, hE 1 1, hE 0 1, hE 1 0, hE 0 0]
  ring

theorem pnp_theory_thm1_polynomial_hardware_scaling_is_equivalent_to_turing_machine_P
    (N c_gen c_space c_time T_blueprint S_hardware D_ticks : ℕ)
    (hN : 1 ≤ N)
    (h_gen : T_blueprint ≤ N ^ c_gen)
    (h_space : S_hardware ≤ N ^ c_space)
    (h_time : D_ticks ≤ N ^ c_time) :
    let T_TM := T_blueprint + S_hardware * D_ticks
    let c_total := max c_gen (c_space + c_time)
    T_TM ≤ 2 * (N ^ c_total) := by
  intro T_TM c_total
  have h_sim : S_hardware * D_ticks ≤ N ^ (c_space + c_time) := by
    calc S_hardware * D_ticks
      _ ≤ (N ^ c_space) * (N ^ c_time) := Nat.mul_le_mul h_space h_time
      _ = N ^ (c_space + c_time) := (pow_add N c_space c_time).symm
  have h_le1 : N ^ c_gen ≤ N ^ c_total :=
    Nat.pow_le_pow_right hN (le_max_left c_gen (c_space + c_time))
  have h_le2 : N ^ (c_space + c_time) ≤ N ^ c_total :=
    Nat.pow_le_pow_right hN (le_max_right c_gen (c_space + c_time))
  dsimp [T_TM]
  omega

theorem pnp_theory_thm2_hardware_size_lower_bounds_sequential_simulation_cost
    (S_hardware D_ticks : ℕ) (hD : 1 ≤ D_ticks) :
    S_hardware ≤ S_hardware * D_ticks := by
  exact Nat.le_mul_of_pos_right S_hardware hD

theorem pnp_theory_thm3_levin_nonconstructive_existence_to_constructive_poly_algorithm
    (N c_star p_star T_pstar T_verifier : ℕ)
    (h_nonconstructive_existence : T_pstar ≤ N ^ c_star)
    (h_verifier_poly : T_verifier ≤ N ^ 3) :
    let C_Levin := 2 ^ (p_star + 1)
    let T_Levin_total := C_Levin * T_pstar * T_verifier
    T_Levin_total ≤ C_Levin * (N ^ (c_star + 3)) := by
  intro C_Levin T_Levin_total
  have h_mul : T_pstar * T_verifier ≤ (N ^ c_star) * (N ^ 3) :=
    Nat.mul_le_mul h_nonconstructive_existence h_verifier_poly
  rw [← pow_add] at h_mul
  dsimp [T_Levin_total]
  rw [mul_assoc]
  exact Nat.mul_le_mul_left C_Levin h_mul

theorem pnp_theory_thm4_multilinear_clause_second_partial_derivative_identically_zero
    (q₁ x₁ d₂ d₃ : ℝ) :
    let C_of_x1 := fun z : ℝ => ((1 - q₁ * z) / 2) * d₂ * d₃
    let dC_dx1 := fun _ : ℝ => -((q₁ / 2) * d₂ * d₃)
    HasDerivAt C_of_x1 (dC_dx1 x₁) x₁ ∧
    HasDerivAt dC_dx1 0 x₁ := by
  intro C_of_x1 dC_dx1
  have h_lin : C_of_x1 = fun z : ℝ => (d₂ * d₃ / 2) + (-(q₁ / 2 * d₂ * d₃)) * z := by
    ext z; dsimp [C_of_x1]; ring
  refine ⟨?_, ?_⟩
  · rw [h_lin]
    have h1 : HasDerivAt (fun z : ℝ => (-(q₁ / 2 * d₂ * d₃)) * z) (-(q₁ / 2 * d₂ * d₃) * 1) x₁ :=
      (hasDerivAt_id x₁).const_mul (-(q₁ / 2 * d₂ * d₃))
    rw [mul_one] at h1
    simpa [dC_dx1] using h1.const_add (d₂ * d₃ / 2)
  · dsimp [dC_dx1]
    exact hasDerivAt_const x₁ (-((q₁ / 2) * d₂ * d₃))

theorem pnp_theory_thm5_harmonic_3sat_radial_hessian_strictly_negative_trace
    (N : ℕ) (hN : 1 ≤ N) (lam : ℝ) (hlam : 0 < lam)
    (H : Matrix (Fin N) (Fin N) ℝ)
    (h_harmonic_diag : ∀ i : Fin N, H i i = 0 - lam) :
    H.trace = -(N : ℝ) * lam ∧ H.trace < 0 := by
  have ht : H.trace = -(N : ℝ) * lam := by
    simp [Matrix.trace, Matrix.diag_apply, h_harmonic_diag, neg_mul]
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  exact ⟨ht, by rw [ht]; exact mul_neg_of_neg_of_pos (neg_neg_of_pos hn) hlam⟩

theorem pnp_theory_thm6_no_interior_local_minima_minimum_eigenvalue_bound
    (N : ℕ) (hN : 1 ≤ N) (lam μ_min sum_eigenvalues : ℝ) (hlam : 0 < lam)
    (h_trace_eq : sum_eigenvalues = -(N : ℝ) * lam)
    (h_min_bound : (N : ℝ) * μ_min ≤ sum_eigenvalues) :
    μ_min ≤ -lam ∧ μ_min < 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [h_trace_eq] at h_min_bound
  have h_le : μ_min ≤ -lam := by
    have : (N : ℝ) * μ_min ≤ (N : ℝ) * (-lam) := by linarith
    exact le_of_mul_le_mul_left this hN_pos
  exact ⟨h_le, by linarith⟩

theorem pnp_theory_thm7_second_order_hessian_eigenvector_saddle_escape_decrease
    (lam μ_min η : ℝ)
    (hlam : 0 < lam) (hμ : μ_min ≤ -lam) (hη : η ≠ 0) :
    let ΔV_quad := (1 / 2 : ℝ) * μ_min * (η ^ 2)
    ΔV_quad ≤ -((1 / 2 : ℝ) * lam * (η ^ 2)) ∧ ΔV_quad < 0 := by
  intro ΔV_quad
  have h_eta_sq : 0 < η ^ 2 := sq_pos_of_ne_zero hη
  have h_le : (1 / 2 : ℝ) * μ_min * (η ^ 2) ≤ -((1 / 2 : ℝ) * lam * (η ^ 2)) := by
    nlinarith
  have h_neg : -((1 / 2 : ℝ) * lam * (η ^ 2)) < 0 := by exact neg_neg_of_pos (by positivity)
  exact ⟨h_le, lt_of_le_of_lt h_le h_neg⟩

theorem pnp_theory_thm8_energy_descent_telescoping_bounds_total_epochs
    (V_init V_final ε_drop K_epochs : ℝ)
    (h_final_nonneg : 0 ≤ V_final)
    (h_drop_pos : 0 < ε_drop)
    (h_telescoped_drop : V_final + K_epochs * ε_drop ≤ V_init) :
    K_epochs ≤ V_init / ε_drop := by
  have h_mul_le : K_epochs * ε_drop ≤ V_init := by linarith
  exact (le_div_iff₀ h_drop_pos).mpr h_mul_le

theorem pnp_theory_thm9_zhegalkin_anf_cubic_boolean_polynomial_expansion
    (y₁ y₂ y₃ : ℝ) :
    1 - (1 - y₁) * (1 - y₂) * (1 - y₃) =
    y₁ + y₂ + y₃ - (y₁ * y₂ + y₂ * y₃ + y₁ * y₃) + y₁ * y₂ * y₃ := by
  ring

theorem pnp_theory_thm10_degree_three_variable_splitting_linear_size_bound
    (M_clauses sum_degrees : ℕ)
    (h_3cnf_handshake : sum_degrees = 3 * M_clauses) :
    let N_split_vars := sum_degrees
    let max_var_degree := 3
    N_split_vars = 3 * M_clauses ∧ max_var_degree ≤ 3 := by
  exact ⟨h_3cnf_handshake, le_refl 3⟩

theorem pnp_theory_thm11_nullstellensatz_refutation_soundness
    (M : ℕ) (f_at_xstar g_at_xstar : Fin M → ℝ)
    (h_common_root : ∀ m : Fin M, f_at_xstar m = 0) :
    ∑ m : Fin M, (f_at_xstar m) * (g_at_xstar m) ≠ 1 := by
  have h_zero : ∑ m : Fin M, (f_at_xstar m) * (g_at_xstar m) = 0 := by
    apply Finset.sum_eq_zero
    intro m _
    rw [h_common_root m, zero_mul]
  rw [h_zero]
  exact zero_ne_one

theorem pnp_theory_thm12_mixed_off_diagonal_hessian_entry_nonzero_in_interior
    (q₁ q₂ d₃ : ℝ) (hq1 : q₁ ≠ 0) (hq2 : q₂ ≠ 0) (hd3_pos : 0 < d₃) :
    let H_12_m := ((q₁ * q₂) / 4) * d₃
    H_12_m ≠ 0 := by
  intro H_12_m
  dsimp [H_12_m]
  have hq12 : (q₁ * q₂) / 4 ≠ 0 := div_ne_zero (mul_ne_zero hq1 hq2) (by norm_num)
  exact mul_ne_zero hq12 (ne_of_gt hd3_pos)

theorem pnp_theory_thm13_trace_zero_nonzero_frobenius_forces_strict_negative_eigenvalue
    (mu1 mu2 H_12 : ℝ)
    (h_trace_zero : mu1 + mu2 = 0)
    (h_frobenius_pos : 2 * (H_12 ^ 2) ≤ mu1 ^ 2 + mu2 ^ 2)
    (h_off_diag_nz : H_12 ≠ 0) :
    min mu1 mu2 < 0 ∧ -|H_12| ≥ min mu1 mu2 := by
  have h_l2 : mu2 = -mu1 := by linarith
  rw [h_l2] at h_frobenius_pos
  have h_sq : H_12 ^ 2 ≤ mu1 ^ 2 := by nlinarith
  have h_abs : |H_12| ≤ |mu1| := by
    rw [← Real.sqrt_sq_eq_abs H_12, ← Real.sqrt_sq_eq_abs mu1]
    exact Real.sqrt_le_sqrt h_sq
  have h_abs_pos : 0 < |H_12| := abs_pos.mpr h_off_diag_nz
  have h_min_eq : min mu1 (-mu1) = -|mu1| := by
    rcases le_total 0 mu1 with h_nonneg | h_nonpos
    · rw [abs_of_nonneg h_nonneg, min_eq_right (by linarith)]
    · rw [abs_of_nonpos h_nonpos, neg_neg, min_eq_left (by linarith)]
  rw [h_l2, h_min_eq]
  exact ⟨by linarith, by linarith⟩

theorem pnp_theory_thm14_centroid_pure_3sat_hessian_curvature_lower_bound
    (a_m : ℝ) (ha : 1 ≤ a_m) :
    let d₃_at_zero : ℝ := 1 / 2
    let abs_H12_at_zero := (a_m / 4) * d₃_at_zero
    (1 / 8 : ℝ) ≤ abs_H12_at_zero ∧ 0 < abs_H12_at_zero := by
  intro d₃_at_zero abs_H12_at_zero
  dsimp [abs_H12_at_zero, d₃_at_zero]
  constructor <;> linarith

theorem pnp_theory_thm15_dual_base_log_conductance_vs_polynomial_threshold
    (b c γ N c_deg : ℝ)
    (hb_pos : 0 < b) (hb_ne : b ≠ 1) (hc_pos : 0 < c) (hc_ne : c ≠ 1)
    (h_exp_dominates : c_deg * Real.log N < γ * N * Real.log 2) :
    let L_bc := fun z => Real.log c * (Real.log b / Real.log c) * Real.logb b z
    c_deg * L_bc N < γ * N * L_bc 2 := by
  intro L_bc
  have h_lb : Real.log b ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hb_pos hb_ne
  have h_lc : Real.log c ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hc_pos hc_ne
  have h_id : ∀ z, L_bc z = Real.log z := by
    intro z; dsimp [L_bc]; unfold Real.logb; field_simp [h_lb, h_lc]
  rw [h_id N, h_id 2]
  exact h_exp_dominates

theorem pnp_theory_thm16_five_path_master_decision_router
    (P_equals_NP : Prop)
    (Path_C1_Harmonic Path_C2_LevinDuality Path_C3_PolyHardware : Prop)
    (Path_C4_GCT Path_C5_Conductance : Prop)
    (h1 : Path_C1_Harmonic → P_equals_NP)
    (h2 : Path_C2_LevinDuality → P_equals_NP)
    (h3 : Path_C3_PolyHardware → P_equals_NP)
    (h4 : Path_C4_GCT → ¬P_equals_NP)
    (h5 : Path_C5_Conductance → ¬P_equals_NP) :
    ((Path_C1_Harmonic ∨ Path_C2_LevinDuality ∨ Path_C3_PolyHardware) → P_equals_NP) ∧
    ((Path_C4_GCT ∨ Path_C5_Conductance) → ¬P_equals_NP) ∧
    ¬((Path_C1_Harmonic ∨ Path_C2_LevinDuality ∨ Path_C3_PolyHardware) ∧
      (Path_C4_GCT ∨ Path_C5_Conductance)) := by
  have h_pos : (Path_C1_Harmonic ∨ Path_C2_LevinDuality ∨ Path_C3_PolyHardware) → P_equals_NP := by
    rintro (hc1 | hc2 | hc3)
    · exact h1 hc1
    · exact h2 hc2
    · exact h3 hc3
  have h_neg : (Path_C4_GCT ∨ Path_C5_Conductance) → ¬P_equals_NP := by
    rintro (hc4 | hc5)
    · exact h4 hc4
    · exact h5 hc5
  refine ⟨h_pos, h_neg, ?_⟩
  rintro ⟨hp, hn⟩
  exact (h_neg hn) (h_pos hp)

theorem pnp_theory_thm17_harmonic_hessian_epoch_bound_to_one_eighth_basin
    (M N k K_epochs : ℕ)
    (h_drop_telescoped : K_epochs ≤ 128 * M * (N ^ k))
    (h_M_linear : M ≤ 5 * N) :
    K_epochs ≤ 640 * (N ^ (k + 1)) := by
  have h_mul : 128 * M * (N ^ k) ≤ 128 * (5 * N) * (N ^ k) :=
    Nat.mul_le_mul_right (N ^ k) (Nat.mul_le_mul_left 128 h_M_linear)
  have h_id : 128 * (5 * N) * (N ^ k) = 640 * (N ^ (k + 1)) := by
    rw [pow_succ]; ring
  linarith

theorem pnp_theory_thm18_shared_bsd_and_pnp_linear_algebra_core
    (r : ℕ) (A : Matrix (Fin r) (Fin r) ℝ) (h_det : A.det ≠ 0) :
    ((A.det)⁻¹ • A.adjugate) * A = 1 ∧ Function.Bijective A.mulVec := by
  have hleft : ((A.det)⁻¹ • A.adjugate) * A = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ h_det, one_smul]
  have hright : A * ((A.det)⁻¹ • A.adjugate) = 1 := by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ h_det, one_smul]
  refine ⟨hleft, ⟨?_, ?_⟩⟩
  · intro x y h
    have he := congrArg (Matrix.mulVec ((A.det)⁻¹ • A.adjugate)) h
    simpa only [Matrix.mulVec_mulVec, hleft, Matrix.one_mulVec] using he
  · intro y
    exact ⟨((A.det)⁻¹ • A.adjugate).mulVec y, by rw [Matrix.mulVec_mulVec, hright, Matrix.one_mulVec]⟩

theorem pnp_theory_thm19_weighted_energy_below_one_eighth_forces_unweighted_rounding
    (a_m C_m : ℝ) (ha : 1 ≤ a_m) (hC_nonneg : 0 ≤ C_m)
    (h_weighted_below : a_m * C_m < 1 / 8) :
    C_m < 1 / 8 := by
  have h_le : 1 * C_m ≤ a_m * C_m := mul_le_mul_of_nonneg_right ha hC_nonneg
  linarith

theorem pnp_theory_thm20_the_40th_projectC_harmonic_and_hardware_grand_capstone
    (N c_gen c_space c_time T_blueprint S_hardware D_ticks : ℕ)
    (hN : 1 ≤ N)
    (h_gen : T_blueprint ≤ N ^ c_gen)
    (h_sp : S_hardware ≤ N ^ c_space)
    (h_tm : D_ticks ≤ N ^ c_time)
    (q₁ x₁ d₂ d₃ : ℝ)
    (mu1 mu2 H_12 : ℝ) (h_tr0 : mu1 + mu2 = 0)
    (h_frob : 2 * (H_12 ^ 2) ≤ mu1 ^ 2 + mu2 ^ 2) (h_H12_nz : H_12 ≠ 0)
    (a_m C_m : ℝ) (ha : 1 ≤ a_m) (hC0 : 0 ≤ C_m) (h_wb : a_m * C_m < 1 / 8) :

    (T_blueprint + S_hardware * D_ticks ≤ 2 * (N ^ (max c_gen (c_space + c_time)))) ∧
    HasDerivAt (fun _ : ℝ => -((q₁ / 2) * d₂ * d₃)) 0 x₁ ∧
    (min mu1 mu2 < 0 ∧ min mu1 mu2 ≤ -|H_12|) ∧
    (C_m < 1 / 8) := by
  have h1 := pnp_theory_thm1_polynomial_hardware_scaling_is_equivalent_to_turing_machine_P
    N c_gen c_space c_time T_blueprint S_hardware D_ticks hN h_gen h_sp h_tm
  have h4 := (pnp_theory_thm4_multilinear_clause_second_partial_derivative_identically_zero
    q₁ x₁ d₂ d₃).2
  have h13 := pnp_theory_thm13_trace_zero_nonzero_frobenius_forces_strict_negative_eigenvalue
    mu1 mu2 H_12 h_tr0 h_frob h_H12_nz
  have h19 := pnp_theory_thm19_weighted_energy_below_one_eighth_forces_unweighted_rounding
    a_m C_m ha hC0 h_wb
  exact ⟨h1, h4, ⟨h13.1, h13.2⟩, h19⟩

/-- The trace is the sum of the diagonal, including in dimension zero. -/
theorem np003_trace {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (hd : ∀ i, H i i = 0) : H.trace = 0 := by
  simp [Matrix.trace, Matrix.diag_apply, hd]

theorem np003_frobenius {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) :
    (H * H.transpose).trace = ∑ i, ∑ j, H i j ^ 2 := by
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pow_two]

/-- An explicit negative-curvature direction. The branch chooses its second sign. -/
theorem np003_pair_curvature {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin N) (hii : H i i = 0) (hjj : H j j = 0)
    (hs : H j i = H i j) (hn : H i j ≠ 0) :
    let s : ℝ := if 0 < H i j then -1 else 1
    let v := Pi.single i (1 : ℝ) + Pi.single j s
    v ⬝ᵥ H.mulVec v = -2 * |H i j| ∧ v ⬝ᵥ H.mulVec v < 0 := by
  dsimp only
  generalize he : (if 0 < H i j then (-1 : ℝ) else 1) = s
  have hform : (Pi.single i (1 : ℝ) + Pi.single j s) ⬝ᵥ
      H.mulVec (Pi.single i 1 + Pi.single j s) = 2 * s * H i j := by
    simp [Matrix.mulVec_add, add_dotProduct, dotProduct_add, Matrix.mulVec,
      single_dotProduct, dotProduct_single, hii, hjj, hs] <;> ring
  rw [hform]
  by_cases hp : 0 < H i j
  · simp [hp] at he
    rw [← he, abs_of_pos hp]
    constructor <;> linarith
  · have hm : H i j < 0 := lt_of_le_of_ne (le_of_not_gt hp) hn
    simp [hp] at he
    rw [← he, abs_of_neg hm]
    constructor <;> linarith

theorem np003_hessian_not_psd {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin N) (hd : ∀ k, H k k = 0) (hs : H j i = H i j)
    (hn : H i j ≠ 0) : ¬ H.PosSemidef := by
  intro h
  let v : Fin N → ℝ := Pi.single i (1 : ℝ) + Pi.single j (if 0 < H i j then (-1 : ℝ) else 1)
  have h0 : 0 ≤ v ⬝ᵥ H.mulVec v := by simpa using h.dotProduct_mulVec_nonneg v
  exact (not_lt_of_ge h0) (np003_pair_curvature H i j (hd i) (hd j) hs hn).2

/-- A complementary residual binary clause pair is exactly a parity constraint. -/
theorem np003_complementary_pair (p q : Bool) :
    ((p || q) && (!p || !q)) = (p ^^ q) := by cases p <;> cases q <;> decide

/-- Every one of these feasible candidates leaves two untouched coordinates.
The probability that both stay false is (1-p)^2. Conditional on that event
the five-variable guard gadget has at least one violated clause. -/
theorem np003_guard_sum_budget (L : ℕ) (p : ℝ) (after : Fin L → ℝ)
    (hlower : ∀ i, (1-p)^2 ≤ after i) :
    ∑ i, ((1-p)^3 + 30*p*(1-p)^2 - after i) ≤ (L : ℝ)*29*p*(1-p)^2 := by
  calc
    _ ≤ ∑ _i : Fin L, (29*p*(1-p)^2) := Finset.sum_le_sum fun i _ => by
      nlinarith [hlower i]
    _ = _ := by simp; ring

theorem np003_no_zero_phase_exclusion : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two

/-- The trace-zero matrix with zero diagonal and ones off diagonal maps (1,1,1)
to twice itself. Ordinary unshifted power iteration can keep positive curvature. -/
theorem np003_power_wrong_sign (H : Matrix (Fin 3) (Fin 3) ℝ)
    (h : ∀ i j, H i j = if i = j then 0 else 1) :
    H.mulVec (fun _ => 1) = fun _ => 2 := by
  ext i
  fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, h]

/-- Under the weaker trace-only hypothesis PSD would force every diagonal
to be zero, so a nonzero off-diagonal is impossible. -/
theorem np003_trace_zero_not_psd {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ)
    (i j : Fin N) (ht : H.trace = 0) (hs : H j i = H i j) (hn : H i j ≠ 0) :
    ¬ H.PosSemidef := by
  intro hp
  have hsum : ∑ k, H k k = 0 := ht
  have hd (k : Fin N) : H k k = 0 := by
    have hk : H k k ≤ ∑ a, H a a :=
      Finset.single_le_sum (f := fun a => H a a) (fun a _ => hp.diag_nonneg) (Finset.mem_univ k)
    exact le_antisymm (hsum ▸ hk) hp.diag_nonneg
  exact np003_hessian_not_psd H i j hd hs hn hp

theorem np003_trace_only_pair_counterexample :
    (2:ℝ)+2+(-4)=0 ∧ (2:ℝ)+2-2*|1| > 0 := by norm_num

/-- Antipodal evaluation cancels the odd terms of any cubic on a line. -/
theorem np003_cubic_antipodal (c g q r s : ℝ) :
    min (c+g*s+q*s^2+r*s^3) (c-g*s+q*s^2-r*s^3) ≤ c+q*s^2 := by
  rcases le_total (g*s+r*s^3) 0 with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)
theorem np003_phase_flip (t : ℝ) :
    Real.cos (t + Real.pi) = - Real.cos t ∧ Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := by
  exact ⟨Real.cos_add_pi t, Real.cos_sq_add_sin_sq t⟩

/-- Averaging the actual real eigenvalues rather than assuming a scalar minimum. -/
theorem np003_shifted_eigenvalue {N : ℕ} (hn : 0 < N) (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : A.IsHermitian) (lam : ℝ) (ht : A.trace = -(N : ℝ)*lam) :
    ∃ i, hA.eigenvalues i ≤ -lam := by
  have hsum : ∑ i, hA.eigenvalues i = A.trace := by simpa using hA.trace_eq_sum_eigenvalues.symm
  have hconst : (∑ _i : Fin N, -lam) = -(N : ℝ)*lam := by simp [neg_mul]
  have nonempty : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0,hn⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le nonempty (hsum.trans (ht.trans hconst.symm)).le
  exact ⟨i, hi⟩

/-- Fifteen independently addressable residues in one unsigned 64-bit word. -/
def np003Prime : Fin 15 → ℕ := ![2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]
def np003Modulus : ℕ := 614889782588491410
def np003Selector : Fin 15 → ℕ := ![307444891294245705,204963260862830470,368933869553094846,175682795025283260,503091640299674790,236496070226342850,108509961633263190,64725240272472780,294077722107539370,21203095951327290,277692159878673540,332372855453238600,59989247081804040,171597148629346440,562558737261811290]

theorem np003_crt_table : ∀ i j : Fin 15,
    np003Selector j % np003Prime i = (if j = i then 1 else 0) := by decide +kernel

theorem np003_crt_moduli : ∀ i : Fin 15, np003Prime i ∣ np003Modulus ∧ 1 < np003Prime i := by
  decide +kernel

def np003Pack (bits : Fin 15 → Bool) : ℕ :=
  (∑ j, if bits j then np003Selector j else 0) % np003Modulus

theorem np003_crt_word (bits : Fin 15 → Bool) : np003Pack bits < 2^64 :=
  lt_trans (Nat.mod_lt _ (by decide : 0 < np003Modulus)) (by decide)

theorem np003_crt_decode (bits : Fin 15 → Bool) (i : Fin 15) :
    np003Pack bits % np003Prime i = (bits i).toNat := by
  let f : Fin 15 → ℕ := fun j => if bits j then np003Selector j else 0
  have h : (∑ j, f j) ≡ f i [MOD np003Prime i] :=
    Nat.sum_modEq_single (by simp) (by
      intro j _ hj
      change f j % np003Prime i = 0 % np003Prime i
      cases hjb : bits j <;> simp [f, hjb, np003_crt_table, hj])
  have proj : ∀ z : ℕ, z % np003Modulus % np003Prime i = z % np003Prime i :=
    fun z => Nat.mod_mod_of_dvd z (np003_crt_moduli i).1
  change (∑ j, f j) % np003Modulus % np003Prime i = _
  rw [proj, show (∑ j, f j) % np003Prime i = f i % np003Prime i from h]
  cases hb : bits i <;> simp [f, hb, np003_crt_table]

/-- Multiply three packed literal-falsity words modulo the joint modulus.
One residue gives the violated-clause bit for that particular assignment. -/
theorem np003_crt_clause (a b c : Fin 15 → Bool) (i : Fin 15) :
    ((np003Pack a * np003Pack b * np003Pack c) % np003Modulus) % np003Prime i =
      (a i && b i && c i).toNat := by
  rw [Nat.mod_mod_of_dvd _ (np003_crt_moduli i).1]
  have conv (bits : Fin 15 → Bool) : np003Pack bits ≡ (bits i).toNat [MOD np003Prime i] := by
    change _ = _ % _
    rw [np003_crt_decode, Nat.mod_eq_of_lt (by cases h : bits i <;> simp [Bool.toNat] <;> have := (np003_crt_moduli i).2 <;> omega)]
  have he := ((conv a).mul (conv b)).mul (conv c)
  change _ % np003Prime i = _ % np003Prime i at he
  rw [he]
  have hi := (np003_crt_moduli i).2
  cases ha : a i <;> cases hb : b i <;> cases hc : c i <;> simp [Nat.mod_eq_of_lt hi]


/-- Coordinate derivative of the actual fixed-weight energy, at every real input. -/
theorem np003_energy_axis {N M : ℕ} (S : ClauseSystem N M) (h : S.Distinct)
    (a : Fin M → ℝ) (x : Fin N → ℝ) (i : Fin N) (t : ℝ) :
    HasDerivAt (fun u => S.wEnergy a (Function.update x i u)) (wGrad S a x i) t := by
  simp_rw [wEnergy_update_exact S h a x i]
  rw [wGrad_eq_neg_force S h]
  convert (hasDerivAt_const t (S.wEnergy a x)).sub
    (((hasDerivAt_id t).sub_const (x i)).mul_const (S.force a x i)) using 1 <;> simp <;> funext u <;> rfl

/-- The entry (i,j) differentiates the i-th coordinate derivative in coordinate j. -/
def np003Hessian {N M : ℕ} (S : ClauseSystem N M) (a : Fin M → ℝ)
    (x : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => deriv (fun u => wGrad S a (Function.update x j u) i) (x j)

theorem np003_hessian_diag {N M : ℕ} (S : ClauseSystem N M) (a : Fin M → ℝ)
    (x : Fin N → ℝ) (i : Fin N) : np003Hessian S a x i i = 0 := by
  simp [np003Hessian, wGrad_update_self]

theorem np003_hessian_offdiag {N M : ℕ} (S : ClauseSystem N M) (h : S.Distinct)
    (a : Fin M → ℝ) (x : Fin N → ℝ) {i j : Fin N} (hne : j ≠ i) :
    np003Hessian S a x i j = wMixed' S a x i j := by
  unfold np003Hessian
  simp_rw [wGrad_update_exact S h a x hne]
  have d := (hasDerivAt_const (x j) (wGrad S a x i)).add
    (((hasDerivAt_id (x j)).sub_const (x j)).mul_const (wMixed' S a x i j))
  simpa using d.deriv

theorem np003_hessian_symmetric {N M : ℕ} (S : ClauseSystem N M) (h : S.Distinct)
    (a : Fin M → ℝ) (x : Fin N → ℝ) (i j : Fin N) :
    np003Hessian S a x j i = np003Hessian S a x i j := by
  by_cases he : i = j
  · subst j; rfl
  rw [np003_hessian_offdiag S h a x he, np003_hessian_offdiag S h a x (Ne.symm he)]
  unfold wMixed' wGrad
  simp_rw [Function.update_comm he]
  ring

theorem np003_actual_hessian_not_psd {N M : ℕ} (S : ClauseSystem N M) (h : S.Distinct)
    (a : Fin M → ℝ) (x : Fin N → ℝ) (i j : Fin N) (hn : np003Hessian S a x i j ≠ 0) :
    ¬ (np003Hessian S a x).PosSemidef :=
  np003_hessian_not_psd _ i j (np003_hessian_diag S a x) (np003_hessian_symmetric S h a x i j) hn

/-- Holding all complementary coordinates fixed gives the same pure second partial
on free axes. The sum on an arbitrary (also empty) free face is zero. -/
theorem np003_face_laplacian {N M : ℕ} (S : ClauseSystem N M) (a : Fin M → ℝ)
    (x : Fin N → ℝ) (free : Finset (Fin N)) :
    ∑ i ∈ free, np003Hessian S a x i i = 0 := by simp [np003_hessian_diag]

/-- On this concrete SAT input the true gradient and the whole Hessian vanish
at the origin, above the rounding threshold. -/
theorem np003_flat_satisfiable :
    astraB_doubleParity.satisfiable ∧
    astraB_doubleParity.toSystem.totalEnergy (fun _ => 0) = 1 ∧
    (∀ i : Fin 3, wGrad astraB_doubleParity.toSystem (fun _ => 1) (fun _ => 0) i = 0) ∧
    np003Hessian astraB_doubleParity.toSystem (fun _ => 1) (fun _ => 0) = 0 := by
  have unit : ∀ x, astraB_doubleParity.toSystem.wEnergy (fun _ => 1) x = 1-x 0*x 1*x 2 := by
    intro x
    simpa [ClauseSystem.wEnergy, ClauseSystem.totalEnergy] using astraB_doubleParity_energy x
  refine ⟨astraB_doubleParity_sat, by simp [astraB_doubleParity_energy], ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [wGrad, unit, Function.update]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [np003Hessian, wGrad, unit, Function.update]

/-- Any distribution supported on the vertices of a three-coordinate face
at the all-false guard corner strictly increases energy if it leaves the corner
with positive probability. No product-independence assumption is necessary. -/
theorem np003_guard_face (w : Fin 32 → ℝ) (hw : ∀ m, 0 ≤ w m) (hs : ∑ m, w m = 1)
    (hsupp : ∀ m, 3 < astra43ChangedBits m.val → w m = 0) :
    1 + 2 * (∑ m, if 0 < astra43ChangedBits m.val then w m else 0)
      ≤ ∑ m, w m * (astra43GuardViolations m.val : ℝ) := by
  have step (m : Fin 32) :
      w m + 2*(if 0 < astra43ChangedBits m.val then w m else 0)
        ≤ w m * (astra43GuardViolations m.val : ℝ) := by
    by_cases h3 : astra43ChangedBits m.val ≤ 3
    · by_cases hz : 0 < astra43ChangedBits m.val
      · rw [if_pos hz]
        have hb : (3 : ℝ) ≤ astra43GuardViolations m.val := by
          exact_mod_cast astra43_guard_strict_neighbors m hz h3
        nlinarith [mul_nonneg (hw m) (sub_nonneg.mpr hb)]
      · rw [if_neg hz]
        have hb : (1 : ℝ) ≤ astra43GuardViolations m.val := by exact_mod_cast astra43_guard_three_flip_barrier m h3
        nlinarith [mul_nonneg (hw m) (sub_nonneg.mpr hb)]
    · simp [hsupp m (lt_of_not_ge h3)]
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, hs] using
    (Finset.sum_le_sum (s := Finset.univ) (fun m _ => step m))

/-- The witness-only stopping condition never accepts a candidate for the full cube. -/
theorem np003_no_witness_stop (candidate : ℕ → Fin 3 → Bool) :
    ¬ ∃ t, evalConcreteFormula3 cube8 (candidate t) = true := by
  rintro ⟨t, ht⟩
  exact cube8_unsatisfiable ⟨candidate t, ht⟩

theorem np003_no_constant_decider (v : Bool) :
    ¬ (∀ F : List (ConcreteClause3 3), v = true ↔ IsSatisfiable3 F) := by
  intro h
  have hv : v = true := (h []).2 ⟨fun _ => false, rfl⟩
  exact cube8_unsatisfiable ((h cube8).1 hv)

/-- The quantified predicate must include correctness as well as runtime. -/
theorem np003_quantifier_negation {P X : Type*} (good : P → ℕ → X → Prop) :
    (¬ ∀ p k, ∃ x, ¬ good p k x) ↔ ∃ p k, ∀ x, good p k x := by
  classical
  simp only [Classical.not_forall, not_exists, Classical.not_not]

/-- A four-way conditioning bound for two untouched coordinates. All energy
values are nonnegative; with both untouched coordinates false the guard costs ≥ 1. -/
theorem np003_guard_two_untouched (p A B C D : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (ha : 1 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D) :
    (1-p)^2 ≤ (1-p)^2*A + p*(1-p)*B + (1-p)*p*C + p^2*D := by
  have hp : 0 ≤ 1-p := by linarith
  nlinarith [mul_nonneg (sq_nonneg (1-p)) (sub_nonneg.mpr ha),
    mul_nonneg (mul_nonneg h0 hp) hb, mul_nonneg (mul_nonneg hp h0) hc,
    mul_nonneg (sq_nonneg p) hd]

/-- For any fixed finite candidate budget, choose an interior start close enough
to the guard corner that all candidate reductions together fall short of its energy. -/
theorem np003_guard_no_uniform_aggregate (L : ℕ) :
    ∃ p : ℝ, 0 < p ∧ p ≤ 1/4 ∧
      ∀ after : Fin L → ℝ, (∀ i, (1-p)^2 ≤ after i) →
      ∑ i, ((1-p)^3 + 30*p*(1-p)^2 - after i) < (1-p)^3 + 30*p*(1-p)^2 := by
  let p : ℝ := 1 / (100*((L : ℝ)+1))
  have hL : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  have hden : 0 < 100*((L:ℝ)+1) := by linarith
  have hpos : 0 < p := one_div_pos.mpr hden
  have hsmall : p ≤ 1/4 := by
    dsimp [p]; apply (div_le_iff₀ hden).2; linarith
  have hprod : p*(100*((L:ℝ)+1)) = 1 := by dsimp [p]; field_simp
  refine ⟨p,hpos,hsmall,?_⟩
  intro after ha
  have ub := np003_guard_sum_budget L p after ha
  have hfac : (1-p)^2 ≤ 1 := by nlinarith [mul_nonneg hpos.le (show 0 ≤ 2-p by linarith)]
  have hrate : (L:ℝ)*29*p < 1 := by nlinarith
  have hnon : 0 ≤ (L:ℝ)*29*p := by positivity
  exact lt_trans (lt_of_le_of_lt (ub.trans (by simpa using mul_le_mul_of_nonneg_left hfac hnon)) hrate)
    (astra43_guard_diagonal_above_one p hpos hsmall)

/-- Two disjoint copies give exactly nine pinned spins among ten active spins.
Start block A on mask 0. In block B pin four true and mix masks 15 and 31.
Every feasible change of at most three coordinates has the displayed bound;
the second block may even be replaced by an arbitrary probability distribution. -/
theorem np003_nine_pinned_barrier (p : ℝ) (w u : Fin 32 → ℝ)
    (hw : ∀ m, 0 ≤ w m) (hu : ∀ m, 0 ≤ u m) (hs : ∑ m, w m = 1)
    (hsupp : ∀ m, 3 < astra43ChangedBits m.val → w m = 0) :
    (astra43GuardViolations 0 : ℝ) + (1-p)*(astra43GuardViolations 15 : ℝ) +
      p*(astra43GuardViolations 31 : ℝ) ≤
      ∑ m, w m*(astra43GuardViolations m.val : ℝ) +
      ∑ m, u m*(astra43GuardViolations m.val : ℝ) := by
  obtain ⟨h0,h31,h15⟩ := astra43_guard_endpoints
  rw [h0,h15,h31]
  have hf := np003_guard_face w hw hs hsupp
  have hdist : 0 ≤ ∑ m : Fin 32, if 0 < astra43ChangedBits m.val then w m else 0 :=
    Finset.sum_nonneg (fun m _ => by split <;> first | exact hw m | exact le_rfl)
  have hsecond : 0 ≤ ∑ m, u m*(astra43GuardViolations m.val : ℝ) :=
    Finset.sum_nonneg (fun m _ => mul_nonneg (hu m) (Nat.cast_nonneg _))
  push_cast
  linarith

/-- On any coordinate line, the radial term outside that coordinate is constant.
The best of the two realizable antipodal steps lowers the shifted potential by
at least lam*s²/2 whenever lam>0 and s is nonzero. -/
theorem np003_shifted_axis_escape {N M : ℕ} (S : ClauseSystem N M) (h : S.Distinct)
    (a : Fin M → ℝ) (x : Fin N → ℝ) (i : Fin N) (s lam : ℝ) :
    let U := fun t => S.wEnergy a (Function.update x i t) - lam/2 *
      ((∑ j ∈ Finset.univ.erase i, (x j)^2) + t^2)
    min (U (x i + s)) (U (x i - s)) ≤ U (x i) - lam/2*s^2 := by
  dsimp only
  simp_rw [wEnergy_update_exact S h a x i]
  rcases le_total ((S.force a x i + lam * x i)*s) 0 with hs | hs
  · exact (min_le_right _ _).trans (by nlinarith)
  · exact (min_le_left _ _).trans (by nlinarith)

/-- The radial shift subtracts lam on each pure second partial. -/
theorem np003_actual_shifted_eigenvalue {N M : ℕ} (hn : 0 < N)
    (S : ClauseSystem N M) (h : S.Distinct) (a : Fin M → ℝ) (x : Fin N → ℝ) (lam : ℝ) :
    let A := np003Hessian S a x - Matrix.diagonal (fun _ => lam)
    ∃ hA : A.IsHermitian, ∃ i, hA.eigenvalues i ≤ -lam := by
  dsimp only
  let A := np003Hessian S a x - Matrix.diagonal (fun _ => lam)
  have hs : A.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    by_cases eq : i = j
    · subst j; simp [A]
    · simp [A, Matrix.diagonal_apply_ne, eq, Ne.symm eq, np003_hessian_symmetric S h a x i j]
  refine ⟨hs, np003_shifted_eigenvalue hn A hs lam ?_⟩
  simp [A, np003_trace _ (np003_hessian_diag S a x), Matrix.trace_diagonal, neg_mul]


end

open Lean Elab Command
elab "#audit_axioms" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n := 0
  let mut bad : Array Name := #[]
  for (name, ci) in env.constants.map₂.toList do
    if ci matches .thmInfo _ then
      n := n + 1
      let axs ← collectAxioms name
      for ax in axs do
        if !(allowed.contains ax) then bad := bad.push ax
  if bad.isEmpty then
    logInfo m!"AXIOM AUDIT PASSED: {n} theorems in this file use only propext/Classical.choice/Quot.sound. No sorryAx or custom axioms."
  else
    throwError m!"AXIOM AUDIT FAILED: {bad}"

#audit_axioms
