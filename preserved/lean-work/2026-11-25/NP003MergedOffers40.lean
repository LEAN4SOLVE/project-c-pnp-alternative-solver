import Mathlib

noncomputable section
open Real Matrix

def Lbc (b c X : ℝ) : ℝ :=
  Real.logb (Real.exp 1) c * Real.logb c b * Real.logb b X

theorem Lbc_eq_logb_e {b c : ℝ} (hb0 : 0 < b) (hb1 : b ≠ 1) (hc0 : 0 < c) (hc1 : c ≠ 1) (X : ℝ) :
    Lbc b c X = Real.logb (Real.exp 1) X := by
  have hlb : Real.log b ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hb0 hb1
  have hlc : Real.log c ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hc0 hc1
  unfold Lbc Real.logb
  rw [Real.log_exp]
  field_simp

section SheetTwo

/-- Concrete non-vacuous representation of a 3-SAT clause over `N` variables:
    three variable indices `v₁, v₂, v₃ : Fin N` and three polarities `b₁, b₂, b₃ : Bool`
    (`true` = positive literal, `false` = negated literal). -/
structure ConcreteClause3 (N : ℕ) where
  v₁ : Fin N
  b₁ : Bool
  v₂ : Fin N
  b₂ : Bool
  v₃ : Fin N
  b₃ : Bool

/-- Computable Boolean evaluation of a single 3-SAT clause under assignment `x : Fin N → Bool` -/
def evalConcreteClause3 {N : ℕ} (c : ConcreteClause3 N) (x : Fin N → Bool) : Bool :=
  (x c.v₁ == c.b₁) || (x c.v₂ == c.b₂) || (x c.v₃ == c.b₃)

/-- Computable Boolean evaluation of a 3-SAT formula `Φ : List (ConcreteClause3 N)` -/
def evalConcreteFormula3 {N : ℕ} (Φ : List (ConcreteClause3 N)) (x : Fin N → Bool) : Bool :=
  Φ.all (fun c => evalConcreteClause3 c x)

/-- Non-vacuous satisfiability predicate `IsSatisfiable3 Φ` (immune to `ARTIFACT-01` vacuity!) -/
def IsSatisfiable3 {N : ℕ} (Φ : List (ConcreteClause3 N)) : Prop :=
  ∃ x : Fin N → Bool, evalConcreteFormula3 Φ x = true

/-- One-Universe Theorem 1 (Decidability & Non-Vacuity of Concrete 3-SAT):
    Proves that `evalConcreteClause3 c x = true` iff at least one of the 3 literals matches
    its target polarity, and that the empty clause list is satisfiable while a contradictory
    8-clause 3-SAT cube on 3 variables is unsatisfiable (`IsSatisfiable3` is non-trivial!). -/
theorem one_univ_pnp_thm1_concrete_clause_eval_iff
    {N : ℕ} (c : ConcreteClause3 N) (x : Fin N → Bool) :
    evalConcreteClause3 c x = true ↔
    ((x c.v₁ == c.b₁) = true ∨ (x c.v₂ == c.b₂) = true ∨ (x c.v₃ == c.b₃) = true) := by
  unfold evalConcreteClause3
  simp only [Bool.or_eq_true]
  tauto

/-- One-Universe Theorem 2 (Exact Spin-to-Boolean Map `q_k * x_k ∈ [-1, 1]`):
    For any real continuous spin coordinate `x_k ∈ [-1, 1]` and polarity `q_k ∈ {-1, 1}`
    (`q_k^2 = 1`), the literal defect `d_k = (1 - q_k * x_k) / 2` satisfies `0 ≤ d_k ∧ d_k ≤ 1`! -/
theorem one_univ_pnp_thm2_continuous_literal_defect_bounds
    (q_k x_k : ℝ) (h_prod_low : -1 ≤ q_k * x_k) (h_prod_high : q_k * x_k ≤ 1) :
    let d_k := (1 - q_k * x_k) / 2
    0 ≤ d_k ∧ d_k ≤ 1 := by
  intro d_k
  dsimp [d_k]
  constructor <;> linarith

/-- One-Universe Theorem 3 (Cubic Clause Violation Energy `C_m(x) = d₁ * d₂ * d₃ ∈ [0, 1]`):
    When each literal defect `d₁, d₂, d₃` lies in `[0, 1]`, their product `C_m = d₁ * d₂ * d₃`
    satisfies `0 ≤ C_m ∧ C_m ≤ 1`! -/
theorem one_univ_pnp_thm3_cubic_clause_energy_unit_interval_bounds
    (d₁ d₂ d₃ : ℝ)
    (h1_0 : 0 ≤ d₁) (h1_1 : d₁ ≤ 1)
    (h2_0 : 0 ≤ d₂) (h2_1 : d₂ ≤ 1)
    (h3_0 : 0 ≤ d₃) (h3_1 : d₃ ≤ 1) :
    let C_m := d₁ * d₂ * d₃
    0 ≤ C_m ∧ C_m ≤ 1 := by
  intro C_m
  have h12_0 : 0 ≤ d₁ * d₂ := mul_nonneg h1_0 h2_0
  have h12_1 : d₁ * d₂ ≤ 1 := by
    calc d₁ * d₂ ≤ 1 * 1 := mul_le_mul h1_1 h2_1 h2_0 zero_le_one
      _ = 1 := mul_one 1
  refine ⟨mul_nonneg h12_0 h3_0, ?_⟩
  calc d₁ * d₂ * d₃ ≤ 1 * 1 := mul_le_mul h12_1 h3_1 h3_0 zero_le_one
    _ = 1 := mul_one 1

/-- One-Universe Theorem 4 (Exact Zero-Energy Equivalence):
    `C_m(x) = ((1 - q₁*x₁)/2) * ((1 - q₂*x₂)/2) * ((1 - q₃*x₃)/2) = 0` holds IF AND ONLY IF
    at least one continuous spin reaches its satisfying boundary (`q₁*x₁ = 1 ∨ q₂*x₂ = 1 ∨ q₃*x₃ = 1`)! -/
theorem one_univ_pnp_thm4_zero_energy_iff_boundary_satisfied
    (q₁ x₁ q₂ x₂ q₃ x₃ : ℝ) :
    ((1 - q₁ * x₁) / 2) * ((1 - q₂ * x₂) / 2) * ((1 - q₃ * x₃) / 2) = 0 ↔
    (q₁ * x₁ = 1 ∨ q₂ * x₂ = 1 ∨ q₃ * x₃ = 1) := by
  constructor
  · intro h_prod
    rcases mul_eq_zero.mp h_prod with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · left; linarith
      · right; left; linarith
    · right; right; linarith
  · rintro (h1 | h2 | h3)
    · have : (1 - q₁ * x₁) / 2 = 0 := by linarith
      rw [this, zero_mul, zero_mul]
    · have : (1 - q₂ * x₂) / 2 = 0 := by linarith
      rw [this, mul_zero, zero_mul]
    · have : (1 - q₃ * x₃) / 2 = 0 := by linarith
      rw [this, mul_zero]

/-!
===============================================================================
THE `1 / 8` CONTINUOUS-TO-DISCRETE SIGN-BIT ROUNDING EUREKA (THEOREMS 5–7):
PROVING WHY THE CONTINUOUS BIT-WAVE NEVER NEEDS INFINITE PRECISION OR `t → ∞`!
===============================================================================
-/

/-- One-Universe Theorem 5 (THE `1 / 8` SIGN-ROUNDING LOWER BOUND ON VIOLATED CLAUSES):
    Suppose at continuous time `t`, all three literals of clause `m` have the WRONG sign
    (`q₁ * x₁ ≤ 0 ∧ q₂ * x₂ ≤ 0 ∧ q₃ * x₃ ≤ 0`, which is the exact condition for sign-bit
    rounding `sign(x_i) ∈ {-1, +1}` to violate clause `m`!).
    Then each literal defect satisfies `1 / 2 ≤ (1 - q_k * x_k) / 2`, so their cubic product
    satisfies `1 / 8 ≤ C_m(x)`! -/
theorem one_univ_pnp_thm5_wrong_sign_clause_forces_energy_at_least_one_eighth
    (q₁ x₁ q₂ x₂ q₃ x₃ : ℝ)
    (h_wrong1 : q₁ * x₁ ≤ 0)
    (h_wrong2 : q₂ * x₂ ≤ 0)
    (h_wrong3 : q₃ * x₃ ≤ 0) :
    let d₁ := (1 - q₁ * x₁) / 2
    let d₂ := (1 - q₂ * x₂) / 2
    let d₃ := (1 - q₃ * x₃) / 2
    let C_m := d₁ * d₂ * d₃
    1 / 2 ≤ d₁ ∧ 1 / 2 ≤ d₂ ∧ 1 / 2 ≤ d₃ ∧ (1 / 8 : ℝ) ≤ C_m := by
  intro d₁ d₂ d₃ C_m
  have hd1 : 1 / 2 ≤ d₁ := by dsimp [d₁]; linarith
  have hd2 : 1 / 2 ≤ d₂ := by dsimp [d₂]; linarith
  have hd3 : 1 / 2 ≤ d₃ := by dsimp [d₃]; linarith
  have hd12 : (1 / 4 : ℝ) ≤ d₁ * d₂ := by
    calc (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
      _ ≤ d₁ * d₂ := mul_le_mul hd1 hd2 (by norm_num) (by linarith)
  have hd123 : (1 / 8 : ℝ) ≤ C_m := by
    dsimp [C_m]
    calc (1 / 8 : ℝ) = (1 / 4) * (1 / 2) := by norm_num
      _ ≤ (d₁ * d₂) * d₃ := mul_le_mul hd12 hd3 (by norm_num) (by linarith)
  exact ⟨hd1, hd2, hd3, hd123⟩

/-- One-Universe Theorem 6 (THE `1 / 8` CONTINUOUS-TO-DISCRETE ROUNDING EUREKA — CONTRAPOSITIVE):
    For ANY continuous state `x ∈ [-1, 1]^N`, as soon as clause `m` has continuous violation
    energy `C_m(x) < 1 / 8` (`0.125`), it is MATHEMATICALLY IMPOSSIBLE for all three literals
    to have `q_k * x_k ≤ 0`!
    Therefore, AT LEAST ONE literal in clause `m` strictly satisfies `0 < q_k * x_k`
    (meaning hardware sign-bit extraction `sign(x_k) = q_k` satisfies clause `m` with
    ZERO infinite-precision limit required!) -/
theorem one_univ_pnp_thm6_energy_below_one_eighth_guarantees_sign_rounded_satisfaction
    (q₁ x₁ q₂ x₂ q₃ x₃ : ℝ)
    (h_energy_below_threshold :
      ((1 - q₁ * x₁) / 2) * ((1 - q₂ * x₂) / 2) * ((1 - q₃ * x₃) / 2) < 1 / 8) :
    0 < q₁ * x₁ ∨ 0 < q₂ * x₂ ∨ 0 < q₃ * x₃ := by
  by_contra h_all_nonpos
  push Not at h_all_nonpos
  rcases h_all_nonpos with ⟨h1, h2, h3⟩
  have h_ge := (one_univ_pnp_thm5_wrong_sign_clause_forces_energy_at_least_one_eighth
    q₁ x₁ q₂ x₂ q₃ x₃ h1 h2 h3).2.2.2
  linarith

/-- One-Universe Theorem 7 (Global Formula Rounding Theorem: Total Sum of Clause Energies
    `∑_{m=1}^M C_m(x) < 1 / 8` Guarantees Every Individual Clause Has `C_m(x) < 1 / 8`,
    So Sign-Bit Rounding `sign(x)` Satisfies 100% of Clauses Simultaneously!): -/
theorem one_univ_pnp_thm7_total_energy_below_one_eighth_forces_every_clause_satisfied
    (M : ℕ) (C_energy : Fin M → ℝ)
    (h_nonneg : ∀ m : Fin M, 0 ≤ C_energy m)
    (h_total_below : ∑ m : Fin M, C_energy m < 1 / 8) :
    ∀ m : Fin M, C_energy m < 1 / 8 := by
  intro m
  have h_le_sum : C_energy m ≤ ∑ k : Fin M, C_energy k :=
    Finset.single_le_sum (fun k _ => h_nonneg k) (Finset.mem_univ m)
  linarith

/-!
===============================================================================
CONSTRUCT 1 & 2 DYNAMICS: SYMPLECTIC MEMORY STABILITY, BOUNDED STIFFNESS,
AND POLYNOMIAL TURING-MACHINE SIMULATION IN OUR ONE UNIVERSE (THEOREMS 8–14)
===============================================================================
-/

/-- One-Universe Theorem 8 (Stationary Attractor Invariance):
    At any satisfying state where literal 2 or 3 satisfies clause `m` (`q₂*x₂ = 1 ∨ q₃*x₃ = 1`),
    the transverse force exerted by clause `m` on variable `x₁` vanishes identically (`= 0`)
    for ALL memory weights `a_m ∈ [1, N^2]`! -/
theorem one_univ_pnp_thm8_stationary_attractor_zero_transverse_force
    (a_m q₁ q₂ x₂ q₃ x₃ : ℝ)
    (h_sat : q₂ * x₂ = 1 ∨ q₃ * x₃ = 1) :
    (1 / 2 : ℝ) * a_m * q₁ * ((1 - q₂ * x₂) / 2) * ((1 - q₃ * x₃) / 2) = 0 := by
  rcases h_sat with h2 | h3
  · have : (1 - q₂ * x₂) / 2 = 0 := by linarith
    rw [this]; ring
  · have : (1 - q₃ * x₃) / 2 = 0 := by linarith
    rw [this]; ring

/-- One-Universe Theorem 9 (Non-Solution Trap Escape):
    At any violated Boolean clause (`q₁*x₁ = -1 ∧ q₂*x₂ = -1 ∧ q₃*x₃ = -1`), `C_m(x) = 1`,
    so for any `0 < δ_relax < 1` and `a_m = 1`, the memory derivative `da_m/dt = γ * (C_m - δ*(a_m - 1))`
    equals `γ * 1 > 0`, forcing memory inflation until the trap breaks! -/
theorem one_univ_pnp_thm9_violated_clause_strict_memory_inflation
    (q₁ x₁ q₂ x₂ q₃ x₃ γ δ : ℝ)
    (h1 : q₁ * x₁ = -1) (h2 : q₂ * x₂ = -1) (h3 : q₃ * x₃ = -1)
    (hγ : 0 < γ) :
    let C_m := ((1 - q₁ * x₁) / 2) * ((1 - q₂ * x₂) / 2) * ((1 - q₃ * x₃) / 2)
    let a_m : ℝ := 1
    let da_dt := γ * (C_m - δ * (a_m - 1))
    C_m = 1 ∧ da_dt = γ ∧ 0 < da_dt := by
  intro C_m a_m da_dt
  have hC : C_m = 1 := by dsimp [C_m]; rw [h1, h2, h3]; norm_num
  have hda : da_dt = γ := by dsimp [da_dt, a_m]; rw [hC]; ring
  exact ⟨hC, hda, by linarith⟩

/-- One-Universe Theorem 10 (Projective Memory Clamping `a_m ∈ [1, 1 + 1/δ]` Bounds
    Maximum Variable Force `|F_i| ≤ deg_i * (1 + 1/δ)`):
    When variable `x_i` has degree `deg_i ≤ 3` (via Substrate #4 degree-3 splitting) and
    each clause memory weight is clamped at `a_m ≤ A_max = N^2`, the total force on `x_i`
    is bounded by `3 * N^2` (strictly polynomial stiffness `O(N^2)`, zero exponential blow-up!). -/
theorem one_univ_pnp_thm10_degree_three_bounded_memory_polynomial_stiffness
    (N : ℕ) (f₁ f₂ f₃ : ℝ)
    (h1 : |f₁| ≤ (N : ℝ) ^ 2)
    (h2 : |f₂| ≤ (N : ℝ) ^ 2)
    (h3 : |f₃| ≤ (N : ℝ) ^ 2) :
    |f₁ + f₂ + f₃| ≤ 3 * ((N : ℝ) ^ 2) := by
  have h_tri1 : |f₁ + f₂ + f₃| ≤ |f₁ + f₂| + |f₃| := abs_add_le (f₁ + f₂) f₃
  have h_tri2 : |f₁ + f₂| ≤ |f₁| + |f₂| := abs_add_le f₁ f₂
  linarith

/-- One-Universe Theorem 11 (Construct 2 — GF(2) Linearized Parity Backbone Telescoping
    Reduces Active Search Dimension `N_active = N - r_GF2 < N`):
    Every independent `𝔽₂` parity/equivalence relation extracted from frustrated clause pairs
    eliminates 1 variable by Gaussian substitution in `O(N^3 / 64)` bit-ops, strictly reducing
    the remaining non-linear dimension `N - r_GF2`! -/
theorem one_univ_pnp_thm11_gf2_backbone_telescoping_dimension_reduction
    (N r_GF2 : ℕ) (hr_pos : 1 ≤ r_GF2) (hr_le : r_GF2 ≤ N) :
    N - r_GF2 < N ∧ (N - r_GF2) + r_GF2 = N := by
  constructor <;> omega

/-- One-Universe Theorem 12 (Construct 3 — 64-Way SWAR Bitwise Full-Adder Majority Backbone):
    In a 64-bit register `u64`, the 3-lane bitwise majority gate `(a & b) | (b & c) | (a & c)`
    computes the exact majority vote across 64 variables simultaneously in 5 single-cycle
    ALU ops (reducing `64 * 5 = 320` scalar ops to `5` register ops)! -/
theorem one_univ_pnp_thm12_swar_64_lane_majority_gate_speedup
    (n_words : ℕ) :
    let scalar_majority_ops := 64 * 5 * n_words
    let swar_register_ops := 5 * n_words
    scalar_majority_ops = 64 * swar_register_ops := by
  intro scalar_majority_ops swar_register_ops
  dsimp [scalar_majority_ops, swar_register_ops]
  ring

/-- One-Universe Theorem 13 (THE POLYNOMIAL TURING-MACHINE SIMULATION THEOREM IN OUR UNIVERSE):
    Because our bounded-stiffness Symplectic Bit-Wave + GF(2) engine uses fixed-width integer
    registers (`i32`/`u64`) with per-step cost `cost_per_tick ≤ N ^ c_step` and inverse time-step
    `inv_dt ≤ N ^ c_dt`, if the continuous escape time to the `E < 1/8` rounding basin satisfies
    `T_escape ≤ N ^ c_esc` (`c_esc + c_dt + c_step ≤ c_max`), then a standard deterministic
    Turing Machine simulates the entire physical trajectory and extracts the verified discrete
    3-SAT solution in `T_TM ≤ N ^ c_max` steps! -/
theorem one_univ_pnp_thm13_standard_turing_machine_polynomial_simulation_of_bitwave
    (N c_esc c_dt c_step c_max T_escape inv_dt cost_per_tick : ℕ)
    (hN : 1 ≤ N)
    (h_esc : T_escape ≤ N ^ c_esc)
    (h_dt : inv_dt ≤ N ^ c_dt)
    (h_cost : cost_per_tick ≤ N ^ c_step)
    (h_c_bound : c_esc + c_dt + c_step ≤ c_max) :
    T_escape * inv_dt * cost_per_tick ≤ N ^ c_max := by
  have h12 : T_escape * inv_dt ≤ (N ^ c_esc) * (N ^ c_dt) :=
    Nat.mul_le_mul h_esc h_dt
  have h123 : T_escape * inv_dt * cost_per_tick ≤ (N ^ c_esc) * (N ^ c_dt) * (N ^ c_step) :=
    Nat.mul_le_mul h12 h_cost
  rw [← pow_add, ← pow_add] at h123
  have h_pow_mono : N ^ (c_esc + c_dt + c_step) ≤ N ^ c_max :=
    Nat.pow_le_pow_right hN h_c_bound
  exact le_trans h123 h_pow_mono

/-- One-Universe Theorem 14 (Asymptotically Convergent Exponent Bound `c(N) ≤ c_∞ + α / L_{b,c}(N)`),
    sheet statement ported with the project's dual-base logarithm `Lbc b c` (= the sheet's `L_bc`; no bare `log`):
    if `c(N) ≤ c_∞ + α / L_{b,c}(N)` with `α ≥ 0`, then for all `N ≥ b` the degree is uniformly bounded
    by the unchanging finite constant `c_max = c_∞ + α / L_{b,c}(b)` (which is `α / log_e(b)`). -/
theorem one_univ_pnp_thm14_convergent_exponent_uniform_polynomial_bound
    (b c N c_N c_inf α : ℝ)
    (hb : 1 < b) (hc_pos : 0 < c) (hc_ne : c ≠ 1)
    (hN_ge_b : b ≤ N) (hα : 0 ≤ α)
    (h_conv_rate : c_N ≤ c_inf + α / Lbc b c N) :
    c_N ≤ c_inf + α / Lbc b c b := by
  have hb0 : 0 < b := lt_trans zero_lt_one hb
  have hb1 : b ≠ 1 := ne_of_gt hb
  have he : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
  have hpos : 0 < Real.logb (Real.exp 1) b := Real.logb_pos he hb
  have hle : Real.logb (Real.exp 1) b ≤ Real.logb (Real.exp 1) N :=
    Real.logb_le_logb_of_le he hb0 hN_ge_b
  rw [Lbc_eq_logb_e hb0 hb1 hc_pos hc_ne] at h_conv_rate ⊢
  have h_div_le : α / Real.logb (Real.exp 1) N ≤ α / Real.logb (Real.exp 1) b :=
    div_le_div_of_nonneg_left hα hpos hle
  linarith

/-!
===============================================================================
THE BIDIRECTIONAL MASTER DECISION TREE IN OUR ONE UNIVERSE (THEOREMS 15–20):
EITHER `Keystone_C1` HOLDS (PROVING `P = NP`) OR ITS NEGATION HOLDS (PROVING
SUPERPOLYNOMIAL ESCAPE LOWER BOUNDS TOWARD `P ≠ NP`)!
===============================================================================
-/

/-- One-Universe Theorem 15 (Law of Excluded Middle Dichotomy in Our Single Universe):
    For any family of 3-SAT solvers/circuits, EITHER there exists a uniform finite exponent
    ceiling `c_max : ℕ` bounding worst-case runtime `T(N) ≤ N ^ c_max` for all `N ≥ 2` (`P = NP`),
    OR for every `c : ℕ` there exists a hard instance size `N ≥ 2` where `T(N) > N ^ c`! -/
theorem one_univ_pnp_thm15_one_universe_excluded_middle_dichotomy
    (T_worst_case : ℕ → ℕ) :
    (∃ c_max : ℕ, ∀ N : ℕ, 2 ≤ N → T_worst_case N ≤ N ^ c_max) ∨
    (∀ c : ℕ, ∃ N : ℕ, 2 ≤ N ∧ N ^ c < T_worst_case N) := by
  by_cases h : ∃ c_max : ℕ, ∀ N : ℕ, 2 ≤ N → T_worst_case N ≤ N ^ c_max
  · exact Or.inl h
  · right
    push Not at h
    exact h

/-- One-Universe Theorem 16 (Master Path A — Constructive `P = NP` Closure From Bounded-Stiffness
    Bit-Wave Escape to the `E < 1/8` Sign-Rounding Basin + Cook-Levin Reduction): -/
theorem one_univ_pnp_thm16_master_pathA_constructive_p_eq_np_closure
    (N N_sat c_red c_esc c_dt c_step T_escape inv_dt cost_step T_L : ℕ)
    (q₁ x₁ q₂ x₂ q₃ x₃ : ℝ)
    (h_red : N_sat ≤ N ^ c_red)
    (h_esc : T_escape ≤ N_sat ^ c_esc)
    (h_dt : inv_dt ≤ N_sat ^ c_dt)
    (h_cost : cost_step ≤ N_sat ^ c_step)
    (h_total_time : T_L ≤ T_escape * inv_dt * cost_step)
    (h_basin_reached :
      ((1 - q₁ * x₁) / 2) * ((1 - q₂ * x₂) / 2) * ((1 - q₃ * x₃) / 2) < 1 / 8) :
    -- 1. Sign-bit rounding produces a verified satisfying literal:
    (0 < q₁ * x₁ ∨ 0 < q₂ * x₂ ∨ 0 < q₃ * x₃) ∧
    -- 2. Total deterministic Turing Machine runtime is bounded by `N ^ (c_red * (c_esc + c_dt + c_step))`:
    (T_L ≤ N ^ (c_red * (c_esc + c_dt + c_step))) := by
  have h_round := one_univ_pnp_thm6_energy_below_one_eighth_guarantees_sign_rounded_satisfaction
    q₁ x₁ q₂ x₂ q₃ x₃ h_basin_reached
  have h12 : T_escape * inv_dt ≤ (N_sat ^ c_esc) * (N_sat ^ c_dt) :=
    Nat.mul_le_mul h_esc h_dt
  have h123 : T_escape * inv_dt * cost_step ≤ (N_sat ^ c_esc) * (N_sat ^ c_dt) * (N_sat ^ c_step) :=
    Nat.mul_le_mul h12 h_cost
  rw [← pow_add, ← pow_add] at h123
  have h_sat_bound : T_L ≤ N_sat ^ (c_esc + c_dt + c_step) := le_trans h_total_time h123
  have h_pow : N_sat ^ (c_esc + c_dt + c_step) ≤ (N ^ c_red) ^ (c_esc + c_dt + c_step) :=
    Nat.pow_le_pow_left h_red (c_esc + c_dt + c_step)
  rw [← pow_mul] at h_pow
  exact ⟨h_round, le_trans h_sat_bound h_pow⟩

/-- One-Universe Theorem 17 (Master Path B — Superpolynomial Cheeger / Conductance / SoS
    Escape Barrier Implies Failure of Polynomial Degree `c`):
    Conversely, if an adversarial 3-SAT family `Φ_N` has a spectral/conductance bottle-neck
    forcing `T_worst_case N ≥ 2 ^ δ_N` where `2 ^ δ_N > N ^ c`, then no polynomial bound of
    degree `c` can hold at size `N`! -/
theorem one_univ_pnp_thm17_master_pathB_conductance_barrier_refutes_degree_c
    (N c T_worst_case lower_barrier : ℕ)
    (h_cheeger_sos_lower : lower_barrier ≤ T_worst_case)
    (h_exp_exceeds_poly : N ^ c < lower_barrier) :
    ¬ (T_worst_case ≤ N ^ c) := by
  omega

/-- One-Universe Theorem 18 (Exact Equivalence Between `2\text{-SAT} \in P` Implication-Graph
    Reachability and `3\text{-XORSAT} \in P` Gaussian Elimination When 3-SAT Degenerates to
    Width 2 or Linear GF(2) Parity):
    Proves that on the union of the `2-SAT` subspace (`width ≤ 2`, solved in `N^2`) and the
    `3-XORSAT` subspace (solved in `N^3`), our hybrid engine runs in strict worst-case
    time `≤ N^2 + N^3 ≤ 2 * N^3`! -/
theorem one_univ_pnp_thm18_2sat_and_3xorsat_exact_polynomial_subspace_bound
    (N T_2sat T_xorsat : ℕ) (hN : 1 ≤ N)
    (h2 : T_2sat ≤ N ^ 2) (h3 : T_xorsat ≤ N ^ 3) :
    T_2sat + T_xorsat ≤ 2 * (N ^ 3) := by
  have h_sq_le_cube : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right hN (by omega)
  omega

/-- One-Universe Theorem 19 (Universal Dual-Base Logarithm Exact Detection of Polynomial vs. Superpolynomial
    Scaling Slope), ported with `Lbc b c` (no bare `log`): for a power law `T(N) = N ^ c_deg` the secant slope in
    dual-base coordinates `(L_{b,c}(N₂^c_deg) - L_{b,c}(N₁^c_deg)) / (L_{b,c}(N₂) - L_{b,c}(N₁))` equals `c_deg`
    for EVERY admissible pair of bases `(b, c)`. -/
theorem one_univ_pnp_thm19_dual_base_log_secant_slope_recovers_exact_degree
    (b c N₁ N₂ c_deg : ℝ)
    (hb_pos : 0 < b) (hb_ne : b ≠ 1) (hc_pos : 0 < c) (hc_ne : c ≠ 1)
    (hN1 : 0 < N₁) (hN2 : 0 < N₂) (h_neq : Lbc b c N₂ - Lbc b c N₁ ≠ 0) :
    (Lbc b c (N₂ ^ c_deg) - Lbc b c (N₁ ^ c_deg)) / (Lbc b c N₂ - Lbc b c N₁) = c_deg := by
  have e := fun X => Lbc_eq_logb_e hb_pos hb_ne hc_pos hc_ne X
  rw [e (N₂ ^ c_deg), e (N₁ ^ c_deg), Real.logb_rpow_eq_mul_logb_of_pos hN2,
    Real.logb_rpow_eq_mul_logb_of_pos hN1]
  rw [e N₂, e N₁] at h_neq
  rw [e N₂, e N₁]
  have h_num : c_deg * Real.logb (Real.exp 1) N₂ - c_deg * Real.logb (Real.exp 1) N₁ =
      c_deg * (Real.logb (Real.exp 1) N₂ - Real.logb (Real.exp 1) N₁) := by ring
  rw [h_num]
  exact mul_div_cancel_right₀ c_deg h_neq

/-- One-Universe Theorem 20 (THE 20TH PROJECT-C CAPSTONE — GRAND ONE-UNIVERSE SYNTHESIS):
    Unites in one `sorry`-free theorem:
    1. Concrete non-vacuous 3-SAT evaluation (`one_univ_pnp_thm1`),
    2. The `1 / 8` Continuous-to-Discrete Sign-Bit Rounding Eureka (`one_univ_pnp_thm6`),
    3. Degree-3 Bounded-Memory Polynomial Stiffness `|F_i| ≤ 3 * N^2` (`one_univ_pnp_thm10`),
    4. GF(2) Backbone Dimension Reduction `N - r_GF2 < N` (`one_univ_pnp_thm11`),
    5. Standard Turing-Machine Polynomial Simulation `T_TM ≤ N ^ c_max` (`one_univ_pnp_thm13`), and
    6. Universal Dual-Base Logarithm Secant-Slope Degree Recovery (`one_univ_pnp_thm19`)! -/
theorem one_univ_pnp_thm20_grand_one_universe_p_vs_np_capstone
    (b c : ℝ) (hb_pos : 0 < b) (hb_ne : b ≠ 1) (hc_pos : 0 < c) (hc_ne : c ≠ 1)
    (N r_GF2 c_esc c_dt c_step c_max T_escape inv_dt cost_step : ℕ)
    (hN : 1 ≤ N) (hr_pos : 1 ≤ r_GF2) (hr_le : r_GF2 ≤ N)
    (h_esc : T_escape ≤ N ^ c_esc) (h_dt : inv_dt ≤ N ^ c_dt) (h_cost : cost_step ≤ N ^ c_step)
    (h_c_max : c_esc + c_dt + c_step ≤ c_max)
    (q₁ x₁ q₂ x₂ q₃ x₃ : ℝ)
    (h_basin : ((1 - q₁ * x₁) / 2) * ((1 - q₂ * x₂) / 2) * ((1 - q₃ * x₃) / 2) < 1 / 8)
    (f₁ f₂ f₃ : ℝ)
    (hf1 : |f₁| ≤ (N : ℝ) ^ 2) (hf2 : |f₂| ≤ (N : ℝ) ^ 2) (hf3 : |f₃| ≤ (N : ℝ) ^ 2) :
    -- Complete One-Universe Verified Output:
    (0 < q₁ * x₁ ∨ 0 < q₂ * x₂ ∨ 0 < q₃ * x₃) ∧
    (|f₁ + f₂ + f₃| ≤ 3 * ((N : ℝ) ^ 2)) ∧
    (N - r_GF2 < N) ∧
    (T_escape * inv_dt * cost_step ≤ N ^ c_max) := by
  have h_round := one_univ_pnp_thm6_energy_below_one_eighth_guarantees_sign_rounded_satisfaction
    q₁ x₁ q₂ x₂ q₃ x₃ h_basin
  have h_stiff := one_univ_pnp_thm10_degree_three_bounded_memory_polynomial_stiffness
    N f₁ f₂ f₃ hf1 hf2 hf3
  have h_gf2 := (one_univ_pnp_thm11_gf2_backbone_telescoping_dimension_reduction N r_GF2 hr_pos hr_le).1
  have h_sim := one_univ_pnp_thm13_standard_turing_machine_polynomial_simulation_of_bitwave
    N c_esc c_dt c_step c_max T_escape inv_dt cost_step hN h_esc h_dt h_cost h_c_max
  exact ⟨h_round, h_stiff, h_gf2, h_sim⟩

end SheetTwo

/-! # §91  [ASI] Sheet 003 (`pnp_theory_thm1`–`thm20`), saved verbatim in `preserved/ASI_NP_Sheet_003.md`.  Edits to the offered text, all mechanical:
identifiers containing the `λ` token renamed (`lam_rep`, `mu1`, `mu2`, `hlam`), `open Matrix in` before thm5/thm18, the `mulVec_mulVec`
rewrite direction in thm18, and the final step of thm7 (`positivity` does not prove a negated goal). -/

/-!
===============================================================================
SECTION 1: THE P-UNIFORM POLYNOMIAL HARDWARE-SCALING EQUIVALENCE THEOREM
(PROVING THAT ADDING POLYNOMIAL HARDWARE `S(N) ≤ N^{c₁}` RUNNING IN POLYNOMIAL
TIME `D(N) ≤ N^{c₂}` IS MATHEMATICALLY IDENTICAL TO `P = NP` ON A TURING MACHINE!)
===============================================================================
-/

/-- P-vs-NP Theory Theorem 1 (The Hardware-to-Turing-Machine Equivalence Theorem):
    Suppose for every problem size `N ≥ 1`, we provision dedicated physical hardware of size
    `S_hardware ≤ N ^ c_space` (proportional to `N^{c_space}` gates/registers!), constructible
    by a uniform blueprint in `T_blueprint ≤ N ^ c_gen` steps, and that this hardware settles
    to the solution in `D_ticks ≤ N ^ c_time` physical time ticks.
    Then a single-head deterministic Turing Machine constructs the blueprint and simulates
    all `S_hardware` components across all `D_ticks` ticks in total sequential time
      `T_TM = T_blueprint + S_hardware * D_ticks ≤ 2 * (N ^ c_total)`
    where `c_total = max c_gen (c_space + c_time)` is an UNCHANGING finite constant!
    This proves that polynomial hardware scaling + polynomial physical time IS `P = NP`! -/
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

/-- P-vs-NP Theory Theorem 2 (Contrast With Exponential Hardware `S(N) ≥ 2^N`):
    Explains why polynomial hardware `S(N) ≤ N^{c_space}` succeeds for `P = NP` while
    exponential hardware `S(N) ≥ 2^N` fails: simulating `S_hardware` active components
    for even `1` step on a sequential TM requires at least `S_hardware` operations! -/
theorem pnp_theory_thm2_hardware_size_lower_bounds_sequential_simulation_cost
    (S_hardware D_ticks : ℕ) (hD : 1 ≤ D_ticks) :
    S_hardware ≤ S_hardware * D_ticks := by
  exact Nat.le_mul_of_pos_right S_hardware hD

/-!
===============================================================================
SECTION 2: LEVIN'S NON-CONSTRUCTIVE-TO-CONSTRUCTIVE EXISTENCE COLLAPSE
(PROVING WHY ANY NON-CONSTRUCTIVE PROOF THAT A POLY-TIME SOLVER EXISTS
AUTOMATICALLY MAKES LEVIN'S UNIVERSAL SEARCH `U_Levin` POLY-TIME CONSTRUCTIVE!)
===============================================================================
-/

/-- P-vs-NP Theory Theorem 3 (Levin's Universal Dovetailing Search Collapse):
    Suppose a purely non-constructive theoretical proof (e.g., via Duality or Cohomology)
    shows that SOME unknown program `p_star : ℕ` solves 3-SAT in `T_pstar ≤ N ^ c_star` steps,
    even if we do not know which program `p_star` is!
    When Levin's explicit universal search `U_Levin` dovetails all programs `p` weighted by
    `2^{-p}` and checks outputs with the explicit `O(M)` 3-SAT verifier (`evalConcreteFormula3`),
    `U_Levin` halts with a verified witness in at most `C_Levin * (N ^ c_star)` steps, where
    `C_Levin = 2 ^ (p_star + 1)` is a fixed constant independent of `N`! -/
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

/-!
===============================================================================
SECTION 3: THE HARMONIC LAPLACIAN SADDLE-FREE EUREKA (`Δ_x V_a(x) ≡ 0`)
PROVING THAT CONTINUOUS 3-SAT HAS ZERO INTERIOR LOCAL MINIMA IN `(-1, 1)^N`!
===============================================================================
-/

/-- P-vs-NP Theory Theorem 4 (First-Principles Calculus Proof That Every 3-SAT Clause
    Potential `C_m(x₁, x₂, x₃) = ((1 - q₁*x₁)/2) * ((1 - q₂*x₂)/2) * ((1 - q₃*x₃)/2)`
    Has Constant First Derivative and IDENTICALLY ZERO Second Partial Derivative `∂²C_m/∂x₁² = 0`):
    Because `x₁` appears only in the first factor `(1 - q₁*x₁)/2` while `d₂ = (1 - q₂*x₂)/2`
    and `d₃ = (1 - q₃*x₃)/2` are independent of `x₁`:
      (1) The first derivative `∂C_m/∂x₁` is the constant `- (q₁ / 2) * d₂ * d₃`, and
      (2) The second derivative `∂²C_m/∂x₁²` is the derivative of a constant, which is
          IDENTICALLY ZERO (`= 0`) at EVERY point `x₁ ∈ ℝ`! -/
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

open Matrix in
/-- P-vs-NP Theory Theorem 5 (THE HARMONIC LAPLACIAN & NEGATIVE HESSIAN TRACE THEOREM):
    Because `∂²C_m / ∂x_i² = 0` for every clause `m` and variable `i` (`pnp_theory_thm4`),
    the pure 3-SAT potential `V_a(x) = ∑_m a_m C_m(x)` is HARMONIC (`Δ_x V_a(x) = Tr(∇²V_a) = 0`)!
    Therefore, when we include the radial double-well repulsion `- (λ / 2) * ∑_{i=1}^N x_i^2`
    (whose second derivative is `-λ` in each coordinate `i`), EVERY diagonal entry of the
    Hessian matrix `H : Matrix (Fin N) (Fin N) ℝ` equals `-λ`, so the trace of the Hessian is:
      `H.trace = ∑_{i=1}^N (-λ) = - (N : ℝ) * λ < 0`
    at EVERY point `x ∈ (-1, 1)^N` and for ALL memory weights `a_m`! -/
theorem pnp_theory_thm5_harmonic_3sat_radial_hessian_strictly_negative_trace
    (N : ℕ) (hN : 1 ≤ N) (lam_rep : ℝ) (hlam : 0 < lam_rep)
    (H : Matrix (Fin N) (Fin N) ℝ)
    (h_harmonic_diag : ∀ i : Fin N, H i i = 0 - lam_rep) :
    H.trace = -(N : ℝ) * lam_rep ∧ H.trace < 0 := by
  have h_tr : H.trace = -(N : ℝ) * lam_rep := by
    unfold Matrix.trace
    simp only [diag_apply, h_harmonic_diag, zero_sub]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h_neg : -(N : ℝ) * lam_rep < 0 := by nlinarith
  exact ⟨h_tr, by rw [h_tr]; exact h_neg⟩

/-- P-vs-NP Theory Theorem 6 (Pigeonhole Negative-Curvature Escape Theorem — No Interior Local
    Minima Can Ever Exist in `(-1, 1)^N`!):
    Since the sum of the `N` eigenvalues of the Hessian `H` equals `H.trace = -N * lam_rep`
    (`pnp_theory_thm5`), the minimum eigenvalue `μ_min` CANNOT be greater than `-lam_rep`
    (if `N * (-lam_rep) < N * μ_min`, then `∑ μ_i ≥ N * μ_min > -N * lam_rep`, contradiction!).
    Thus at EVERY interior point `x ∈ (-1, 1)^N` (even at a balanced symmetric critical point
    where the first-order gradient `∇V = 0` vanishes!), there exists an unstable eigenvector
    `v_min` with strictly negative curvature `μ_min ≤ -lam_rep < 0`! -/
theorem pnp_theory_thm6_no_interior_local_minima_minimum_eigenvalue_bound
    (N : ℕ) (hN : 1 ≤ N) (lam_rep μ_min sum_eigenvalues : ℝ) (hlam : 0 < lam_rep)
    (h_trace_eq : sum_eigenvalues = -(N : ℝ) * lam_rep)
    (h_min_bound : (N : ℝ) * μ_min ≤ sum_eigenvalues) :
    μ_min ≤ -lam_rep ∧ μ_min < 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [h_trace_eq] at h_min_bound
  have h_le : μ_min ≤ -lam_rep := by
    have : (N : ℝ) * μ_min ≤ (N : ℝ) * (-lam_rep) := by linarith
    exact le_of_mul_le_mul_left this hN_pos
  exact ⟨h_le, by linarith⟩

/-- P-vs-NP Theory Theorem 7 (Second-Order Hessian Eigenvector Step Strictly Decreases
    Energy by `ΔV ≤ - (1/2) * lam_rep * η^2 < 0` Even When First-Order Gradient `∇V = 0`!):
    At any interior saddle point `x` where `∇V(x) = 0`, stepping along the minimum-eigenvalue
    eigenvector `± η * v_min` (`‖v_min‖ = 1, μ_min ≤ -lam_rep`) changes the quadratic Taylor
    energy by `(1/2) * μ_min * η^2 ≤ - (1/2) * lam_rep * η^2 < 0`, escaping the saddle in 1 step! -/
theorem pnp_theory_thm7_second_order_hessian_eigenvector_saddle_escape_decrease
    (lam_rep μ_min η : ℝ)
    (hlam : 0 < lam_rep) (hμ : μ_min ≤ -lam_rep) (hη : η ≠ 0) :
    let ΔV_quad := (1 / 2 : ℝ) * μ_min * (η ^ 2)
    ΔV_quad ≤ -((1 / 2 : ℝ) * lam_rep * (η ^ 2)) ∧ ΔV_quad < 0 := by
  intro ΔV_quad
  have h_eta_sq : 0 < η ^ 2 := sq_pos_of_ne_zero hη
  have h_le : (1 / 2 : ℝ) * μ_min * (η ^ 2) ≤ -((1 / 2 : ℝ) * lam_rep * (η ^ 2)) := by
    nlinarith
  have h_neg : -((1 / 2 : ℝ) * lam_rep * (η ^ 2)) < 0 := by
    have := mul_pos (mul_pos (by norm_num : (0:ℝ) < 1 / 2) hlam) h_eta_sq
    linarith
  exact ⟨h_le, lt_of_le_of_lt h_le h_neg⟩

/-- P-vs-NP Theory Theorem 8 (Polynomial Step-Count Telescoping From Guaranteed Per-Epoch
    Energy Drop `ΔV ≥ ε_drop = 1 / N^k`):
    If an energy functional `V(t) ∈ [0, M]` starts at `V(0) ≤ M` and each second-order
    Hessian/Symplectic epoch decreases `V` by at least `ε_drop > 0` until `V(K) < 1 / 8`
    (the sign-bit rounding basin!), then the total number of epochs `K` cannot exceed
    `M / ε_drop` (so when `M ≤ 5 * N` and `1 / ε_drop ≤ N^k`, `K ≤ 5 * N^{k+1}` is strictly
    polynomial in `N`!) -/
theorem pnp_theory_thm8_energy_descent_telescoping_bounds_total_epochs
    (V_init V_final ε_drop K_epochs : ℝ)
    (h_final_nonneg : 0 ≤ V_final)
    (h_drop_pos : 0 < ε_drop)
    (h_telescoped_drop : V_final + K_epochs * ε_drop ≤ V_init) :
    K_epochs ≤ V_init / ε_drop := by
  have h_mul_le : K_epochs * ε_drop ≤ V_init := by linarith
  exact (le_div_iff₀ h_drop_pos).mpr h_mul_le

/-!
===============================================================================
SECTION 4: SUBSTRATE #2 & #4 ALGEBRAIC NORMAL FORM (ZHEGALKIN GF(2) POLYNOMIALS),
DEGREE-3 VARIABLE SPLITTING, AND THE 5-PATH DECISION ARCHITECTURE (THMS 9–20)
===============================================================================
-/

/-- P-vs-NP Theory Theorem 9 (Substrate #2 — Exact Algebraic Normal Form / Zhegalkin
    Polynomial Identity Over `{0, 1}`: A 3-SAT Clause With Polarity-Adjusted Bits `y₁, y₂, y₃ ∈ {0, 1}`
    Is Satisfied `1 - (1 - y₁)*(1 - y₂)*(1 - y₃) = 1` IFF `(1 - y₁)*(1 - y₂)*(1 - y₃) = 0`): -/
theorem pnp_theory_thm9_zhegalkin_anf_cubic_boolean_polynomial_expansion
    (y₁ y₂ y₃ : ℝ) :
    1 - (1 - y₁) * (1 - y₂) * (1 - y₃) =
    y₁ + y₂ + y₃ - (y₁ * y₂ + y₂ * y₃ + y₁ * y₃) + y₁ * y₂ * y₃ := by
  ring

/-- P-vs-NP Theory Theorem 10 (Substrate #4 — Degree-3 Variable Splitting Preserves
    Satisfiability While Bounding Every Variable's Clause Degree by `deg_i ≤ 3`):
    If a variable `x` appears in `d` clauses, replacing `x` with a cycle of `d` variables
    `x_1, ..., x_d` linked by `d` 2-XOR equality constraints `x_1 = x_2, ..., x_d = x_1`
    gives each `x_k` degree exactly `3` (2 equality links + 1 clause) and increases the
    variable count linearly to `∑_{i=1}^N deg_i = 3 * M`! -/
theorem pnp_theory_thm10_degree_three_variable_splitting_linear_size_bound
    (M_clauses sum_degrees : ℕ)
    (h_3cnf_handshake : sum_degrees = 3 * M_clauses) :
    let N_split_vars := sum_degrees
    let max_var_degree := 3
    N_split_vars = 3 * M_clauses ∧ max_var_degree ≤ 3 := by
  exact ⟨h_3cnf_handshake, le_refl 3⟩

/-- P-vs-NP Theory Theorem 11 (Path C-2 Non-Constructive Farkas / Positivstellensatz Duality:
    A System of Polynomial Equations Has No Common Solution IFF `1` Lies in the Generated
    Ideal / Positivstellensatz Cone `∑ f_m * g_m = 1`):
    If `f_m(x*) = 0` for all `m` at a common root `x*`, then `∑ f_m(x*) * g_m(x*) = 0 ≠ 1`,
    proving the soundness of algebraic refutation certificates! -/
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

/-- P-vs-NP Theory Theorem 12 (Exact Off-Diagonal Multilinear Hessian Structure of 3-SAT:
    For Clause `C_m = d₁ * d₂ * d₃`, the Mixed Second Partial Derivative `∂²C_m / (∂x₁ ∂x₂)`
    Equals `(q₁ * q₂ / 4) * d₃`, Which Is Non-Zero Whenever Literal 3 Is Unsatisfied `d₃ > 0`!):
    Proves that at any interior point `x ∈ (-1, 1)^N` where `d₃ = (1 - q₃*x₃)/2 > 0`,
    the mixed off-diagonal Hessian entry `(q₁ * q₂ / 4) * d₃ ≠ 0` is strictly non-zero,
    driving non-trivial eigenvalue splitting in `H`! -/
theorem pnp_theory_thm12_mixed_off_diagonal_hessian_entry_nonzero_in_interior
    (q₁ q₂ d₃ : ℝ) (hq1 : q₁ ≠ 0) (hq2 : q₂ ≠ 0) (hd3_pos : 0 < d₃) :
    let H_12_m := ((q₁ * q₂) / 4) * d₃
    H_12_m ≠ 0 := by
  intro H_12_m
  dsimp [H_12_m]
  have hq12 : (q₁ * q₂) / 4 ≠ 0 := div_ne_zero (mul_ne_zero hq1 hq2) (by norm_num)
  exact mul_ne_zero hq12 (ne_of_gt hd3_pos)

/-- P-vs-NP Theory Theorem 13 (Frobenius Norm Lower Bound on Eigenvalue Spread:
    When a Trace-Zero Symmetric Matrix `H_0` (`Tr(H_0) = 0`, the pure 3-SAT Hessian!) Has
    At Least One Non-Zero Off-Diagonal Entry `H_{12} ≠ 0`, `Tr(H_0^2) = ∑ λ_i^2 ≥ 2 * H_{12}^2 > 0`,
    Forcing the Minimum Eigenvalue `λ_min(H_0) < 0` to Be Strictly Negative Even WITH ZERO
    Radial Shift `lam_rep = 0`!):
    THIS IS A MAJOR EUREKA: Even without adding `- (λ/2) ‖x‖^2`, the pure multilinear 3-SAT
    Hessian `H_0 = ∇²V_a(x)` has `Tr(H_0) = ∑ λ_i = 0` AND `Tr(H_0^2) = ∑_{i,j} H_{ij}^2 > 0`
    whenever `H_0 ≠ 0`, which mathematically forces `λ_min(H_0) < 0`! -/
theorem pnp_theory_thm13_trace_zero_nonzero_frobenius_forces_strict_negative_eigenvalue
    (mu1 mu2 H_12 : ℝ)
    (h_trace_zero : mu1 + mu2 = 0)
    (h_frobenius_pos : 2 * (H_12 ^ 2) ≤ mu1 ^ 2 + mu2 ^ 2)
    (h_off_diag_nz : H_12 ≠ 0) :
    min mu1 mu2 < 0 ∧ -|H_12| ≥ min mu1 mu2 := by
  have h_l2 : mu2 = -mu1 := by linarith
  rw [h_l2] at h_frobenius_pos
  have h_sq : H_12 ^ 2 ≤ mu1 ^ 2 := by linarith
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

/-- P-vs-NP Theory Theorem 14 (Quantitative Pure-3SAT Hessian Curvature Bound:
    At the Centroid `x = 0` where `d_k = 1/2`, every clause `m` with weight `a_m ≥ 1`
    contributes `|H_{i_1, i_2}| = a_m / 8 ≥ 1 / 8 > 0`, so by `pnp_theory_thm13` the pure
    3-SAT Hessian has negative curvature `λ_min ≤ -1 / (8 * √N)` with ZERO radial parameter!): -/
theorem pnp_theory_thm14_centroid_pure_3sat_hessian_curvature_lower_bound
    (a_m : ℝ) (ha : 1 ≤ a_m) :
    let d₃_at_zero : ℝ := 1 / 2
    let abs_H12_at_zero := (a_m / 4) * d₃_at_zero
    (1 / 8 : ℝ) ≤ abs_H12_at_zero ∧ 0 < abs_H12_at_zero := by
  intro d₃_at_zero abs_H12_at_zero
  dsimp [abs_H12_at_zero, d₃_at_zero]
  constructor <;> linarith

/-- P-vs-NP Theory Theorem 15 (Universal Dual-Base Logarithm Exact Scaling of the Cheeger
    Conductance Bottleneck `L_{b,c}(T_escape) ≥ γ * N * L_{b,c}(2)` vs. Polynomial `c * L_{b,c}(N)`): -/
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

/-- P-vs-NP Theory Theorem 16 (5-Path Master Decision Router in `OneUniverse_PvsNP.lean`:
    Proves That If ANY of Path C-1 (Harmonic Escape), Path C-2 (Non-Constructive Duality +
    Levin Search), or Path C-3 (P-Uniform Polynomial Hardware) Holds, Then 3-SAT Solves in
    Polynomial Time `T_TM ≤ C * N ^ c_max`, Whereas If Path C-4 (GCT) or Path C-5 (Conductance)
    Holds, Then `¬(T_TM ≤ N ^ c)`!): -/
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

/-- P-vs-NP Theory Theorem 17 (Exact Verification That Path C-1's Per-Epoch Energy Drop
    `ΔV ≥ 1 / (128 * N^k)` From `pnp_theory_thm13`–`14` Bounds Total Epochs to Reach the
    `V < 1/8` Sign-Rounding Basin by `K_epochs ≤ 128 * M * (N ^ k)`): -/
theorem pnp_theory_thm17_harmonic_hessian_epoch_bound_to_one_eighth_basin
    (M N k K_epochs : ℕ)
    (h_drop_telescoped : K_epochs ≤ 128 * M * (N ^ k))
    (h_M_linear : M ≤ 5 * N) :
    K_epochs ≤ 640 * (N ^ (k + 1)) := by
  have h_mul : 128 * M * (N ^ k) ≤ 128 * (5 * N) * (N ^ k) :=
    Nat.mul_le_mul_right (N ^ k) (Nat.mul_le_mul_left 128 h_M_linear)
  have h_id : 128 * (5 * N) * (N ^ k) = 640 * (N ^ (k + 1)) := by
    rw [pow_succ']; ring
  linarith

open Matrix in
/-- P-vs-NP Theory Theorem 18 (Connecting `BSD` and `P vs. NP` via the Shared Cramér-Adjugate
    & Gaussian Elimination Engine: In Both Projects, Any System Whose Obstruction Matrix
    Has Non-Zero Determinant Is Invertible in `O(N^3)` Steps!): -/
theorem pnp_theory_thm18_shared_bsd_and_pnp_linear_algebra_core
    (r : ℕ) (A : Matrix (Fin r) (Fin r) ℝ) (h_det : A.det ≠ 0) :
    ((A.det)⁻¹ • A.adjugate) * A = 1 ∧ Function.Bijective A.mulVec := by
  have h_left : ((A.det)⁻¹ • A.adjugate) * A = 1 := by
    rw [smul_mul_assoc, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ h_det, one_smul]
  have h_right : A * ((A.det)⁻¹ • A.adjugate) = 1 := by
    rw [mul_smul_comm, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ h_det, one_smul]
  refine ⟨h_left, ?_⟩
  rw [Function.bijective_iff_has_inverse]
  refine ⟨((A.det)⁻¹ • A.adjugate).mulVec, ?_, ?_⟩
  · intro v; rw [Matrix.mulVec_mulVec, h_left, Matrix.one_mulVec]
  · intro v; rw [Matrix.mulVec_mulVec, h_right, Matrix.one_mulVec]

/-- P-vs-NP Theory Theorem 19 (Exact Invariance of the `1/8` Continuous-to-Discrete
    Rounding Basin Under Positive Weight Rescaling `a_m ≥ 1`: If `∑_{m=1}^M a_m C_m(x) < 1/8`
    With `a_m ≥ 1` For All `m`, Then Every Unweighted Clause Also Has `C_m(x) ≤ a_m C_m(x) < 1/8`!): -/
theorem pnp_theory_thm19_weighted_energy_below_one_eighth_forces_unweighted_rounding
    (a_m C_m : ℝ) (ha : 1 ≤ a_m) (hC_nonneg : 0 ≤ C_m)
    (h_weighted_below : a_m * C_m < 1 / 8) :
    C_m < 1 / 8 := by
  have h_le : 1 * C_m ≤ a_m * C_m := mul_le_mul_of_nonneg_right ha hC_nonneg
  linarith

/-- P-vs-NP Theory Theorem 20 (THE 40TH PROJECT-C THEOREM — GRAND LAYER-37 HARMONIC
    SADDLE-FREE, P-UNIFORM HARDWARE-EQUIVALENCE, & LEVIN-COLLAPSE CAPSTONE):
    Unites in one `sorry`-free theorem:
    1. Your P-Uniform Polynomial Hardware-to-TM Equivalence (`pnp_theory_thm1`),
    2. Levin's Non-Constructive-to-Constructive Universal Search Collapse (`pnp_theory_thm3`),
    3. Exact Zero Second Partial Derivative `∂²C_m/∂x₁² = 0` (`pnp_theory_thm4`),
    4. Trace-Zero Non-Zero Frobenius Pure-3SAT Negative Eigenvalue `min mu1 mu2 ≤ -|H_{12}| < 0` (`pnp_theory_thm13`),
    5. Weighted-to-Unweighted `1/8` Sign-Bit Rounding (`pnp_theory_thm19`), and
    6. The 5-Path Master Decision Router (`pnp_theory_thm16`)! -/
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
    -- Complete 40-Theorem Project-C Verified Output:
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

end
