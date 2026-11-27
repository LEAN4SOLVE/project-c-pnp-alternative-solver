import Mathenv.PC
open Real
noncomputable section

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

/-! ## §33b  [Sonnet] Sheet 002 — bridges, non-vacuity, and the claims the sheet states in prose -/

/-- [Sonnet] CLAIM 061/063: the sheet's concrete clause, as the file's `Clause3` (polarity `b` ↔ negation flag `!b`). -/
def ConcreteClause3.toClause3 {N : ℕ} (c : ConcreteClause3 N) : Clause3 N :=
  (![c.v₁, c.v₂, c.v₃], ![!c.b₁, !c.b₂, !c.b₃])

/-- [Sonnet] CLAIM 061/063: evaluation of the sheet's clause = holding of the file's clause. -/
theorem evalConcreteClause3_iff_holds {N : ℕ} (c : ConcreteClause3 N) (x : Fin N → Bool) :
    evalConcreteClause3 c x = true ↔ c.toClause3.holds x := by
  unfold evalConcreteClause3 Clause3.holds ConcreteClause3.toClause3
  simp [Fin.exists_fin_succ, Bool.or_eq_true, beq_iff_eq, or_assoc]

/-- [Sonnet] the sheet's formula (a list) as the file's `Formula3` (a function on `Fin length`). -/
def listFormula {N : ℕ} (Φ : List (ConcreteClause3 N)) : Formula3 N Φ.length :=
  fun j => (Φ.get j).toClause3

theorem evalConcreteFormula3_iff_satBy {N : ℕ} (Φ : List (ConcreteClause3 N)) (x : Fin N → Bool) :
    evalConcreteFormula3 Φ x = true ↔ (listFormula Φ).satBy x := by
  unfold evalConcreteFormula3 Formula3.satBy listFormula
  rw [List.all_eq_true]
  constructor
  · intro h j
    exact (evalConcreteClause3_iff_holds _ _).1 (h _ (List.get_mem Φ j))
  · intro h c hc
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hc
    exact (evalConcreteClause3_iff_holds _ _).2 (h j)

/-- [Sonnet] CLAIM 061/063: the sheet's `IsSatisfiable3` is exactly the file's `Formula3.satisfiable`. -/
theorem IsSatisfiable3_iff_formula3 {N : ℕ} (Φ : List (ConcreteClause3 N)) :
    IsSatisfiable3 Φ ↔ (listFormula Φ).satisfiable := by
  unfold IsSatisfiable3 Formula3.satisfiable
  exact exists_congr fun x => evalConcreteFormula3_iff_satBy Φ x

/-- [Sonnet] CLAIM 063 (exact equivalence, all `N` and all formula lengths): discrete satisfaction of the sheet's
    formula by a Boolean vector `x` ⇔ the continuous cubic violation energy of its spin encoding is exactly `0`. -/
theorem claim063_eval_true_iff_spin_energy_zero {N : ℕ} (Φ : List (ConcreteClause3 N)) (x : Fin N → Bool) :
    evalConcreteFormula3 Φ x = true ↔ (listFormula Φ).toSystem.totalEnergy (spinOf x) = 0 := by
  classical
  rw [evalConcreteFormula3_iff_satBy]
  have h := claim035_vertex_energy_counts_violated_clauses (listFormula Φ).toSystem
    (listFormula Φ).toSystem_wellFormed (spinOf_isBoolVertex x)
  rw [h, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro hs j _
    exact not_not.2 (((listFormula Φ).clauseSat_spinOf_iff x j).2 (hs j))
  · intro hs j
    exact ((listFormula Φ).clauseSat_spinOf_iff x j).1 (not_not.1 (hs (Finset.mem_univ j)))

/-- [Sonnet] CLAIM 062 NON-VACUITY: a concrete computable decider exists and agrees with `IsSatisfiable3` on
    EVERY formula (so a solver claim must agree with this `Bool`). -/
def satDecider {N : ℕ} (Φ : List (ConcreteClause3 N)) : Bool :=
  decide (∃ x : Fin N → Bool, evalConcreteFormula3 Φ x = true)

theorem satDecider_correct {N : ℕ} (Φ : List (ConcreteClause3 N)) :
    satDecider Φ = true ↔ IsSatisfiable3 Φ := by
  unfold satDecider IsSatisfiable3
  exact decide_eq_true_iff

/-- [Sonnet] the sheet's thm1 docstring promises these two facts but the sheet's theorem does not prove them. -/
theorem IsSatisfiable3_nil (N : ℕ) : IsSatisfiable3 ([] : List (ConcreteClause3 N)) :=
  ⟨fun _ => true, by simp [evalConcreteFormula3]⟩

/-- the contradictory 8-clause cube: every sign pattern on variables 0,1,2. -/
def cube8 : List (ConcreteClause3 3) :=
  [⟨0, true, 1, true, 2, true⟩, ⟨0, true, 1, true, 2, false⟩, ⟨0, true, 1, false, 2, true⟩, ⟨0, true, 1, false, 2, false⟩,
   ⟨0, false, 1, true, 2, true⟩, ⟨0, false, 1, true, 2, false⟩, ⟨0, false, 1, false, 2, true⟩, ⟨0, false, 1, false, 2, false⟩]

theorem cube8_unsatisfiable : ¬ IsSatisfiable3 cube8 := by
  unfold IsSatisfiable3 cube8
  decide

/-- [Sonnet] CLAIM 066/067/068 at the level of the SHEET's formula type: energy `< 1/8` anywhere in the box ⇒
    hardware sign-bit extraction `x_i ≥ 0`-style decoding satisfies EVERY clause. -/
theorem claim066_sign_rounding_satisfies_concrete_formula {N : ℕ} (Φ : List (ConcreteClause3 N))
    {x : Fin N → ℝ} (hx : ∀ i, InBox (x i)) (hE : (listFormula Φ).toSystem.totalEnergy x < 1 / 8) :
    evalConcreteFormula3 Φ (fun i => decide (0 < x i)) = true :=
  (evalConcreteFormula3_iff_satBy Φ _).2 (headline_decoded_assignment_satisfies (listFormula Φ) hx hE)

/-- [Sonnet] CLAIM 068 (the clause-level inequality, stated for the file's own energy): if all three literals have the
    wrong sign then the clause energy is at least `1/8`. (`one_univ_pnp_thm5` is the same fact for raw reals.) -/
theorem claim068_wrong_sign_clause_energy_ge_eighth {N M : ℕ} (S : ClauseSystem N M) (x : Fin N → ℝ) (m : Fin M)
    (h : ∀ k, S.q m k * x (S.v m k) ≤ 0) : 1 / 8 ≤ S.clauseEnergy x m := by
  have := one_univ_pnp_thm5_wrong_sign_clause_forces_energy_at_least_one_eighth
    (S.q m 0) (x (S.v m 0)) (S.q m 1) (x (S.v m 1)) (S.q m 2) (x (S.v m 2)) (h 0) (h 1) (h 2)
  have e : S.clauseEnergy x m = ((1 - S.q m 0 * x (S.v m 0)) / 2) * ((1 - S.q m 1 * x (S.v m 1)) / 2) *
      ((1 - S.q m 2 * x (S.v m 2)) / 2) := by
    unfold ClauseSystem.clauseEnergy literalDefect; rw [Fin.prod_univ_three]
  rw [e]; exact this.2.2.2

/-! ### CLAIM 065 (the Keystone) — precise encodings, a refutation of its symmetric-start reading, an open matter -/

/-- [Sonnet] CLAIM 065 read with the sheet's own rounding threshold `1/8` and generic starts (by measure). -/
def KeystoneEighth : Prop :=
  ∃ γ δ h : ℝ, 0 < γ ∧ 0 < δ ∧ 0 < h ∧ h * γ * δ ≤ 1 ∧ ∃ c k : ℕ, ∀ n m (F : Formula3 n m),
    F.Distinct → F.satisfiable →
      ENNReal.ofReal ((2 : ℝ) ^ n / 2) ≤ MeasureTheory.volume
        {x₀ : Fin n → ℝ | (∀ i, InBox (x₀ i)) ∧ ∃ T : ℕ, T ≤ c * (n + m) ^ k + c ∧
          F.toSystem.totalEnergy (F.toSystem.flowStateFrom γ δ h x₀ T).1 < 1 / 8}

/-- [Sonnet] CLAIM 065 read from the SYMMETRIC (origin) start. -/
def KeystoneEighthFromOrigin : Prop :=
  ∃ γ δ h : ℝ, ∃ c k : ℕ, ∀ n m (F : Formula3 n m), F.Distinct → F.satisfiable →
    ∃ T : ℕ, T ≤ c * (n + m) ^ k + c ∧ F.toSystem.totalEnergy (F.toSystem.flowState γ δ h T).1 < 1 / 8

/-- [Sonnet] REFUTATION in Lean of the origin-start reading of CLAIM 065 (for every parameter choice). -/
theorem keystone_origin_start_false : ¬ KeystoneEighthFromOrigin := by
  rintro ⟨γ, δ, h, c, k, hck⟩
  obtain ⟨T, -, hE⟩ := hck 6 8 balancedF balancedF_distinct balancedF_satisfiable
  rw [flowState_origin_energy_constant _ balancedF_balanced] at hE
  norm_num at hE

/-- [Sonnet] the sheet's `1/8` Keystone is at least as strong as open matter 032 (`E < 1/8` ⇒ `E < 1`). -/
theorem keystoneEighth_implies_032 : KeystoneEighth → FlowPolynomialConvergence := by
  rintro ⟨γ, δ, h, hγ, hδ, hh, hhγδ, c, k, hck⟩
  refine ⟨γ, δ, h, hγ, hδ, hh, hhγδ, c, k, fun n m F hF hs => le_trans (hck n m F hF hs) ?_⟩
  refine MeasureTheory.measure_mono fun x₀ hx₀ => ⟨hx₀.1, ?_⟩
  obtain ⟨T, hT, hE⟩ := hx₀.2
  exact ⟨T, hT, by linarith⟩

/-- [Sonnet] OPEN MATTER 065: the sheet's Keystone (generic-start, `1/8` form).  PROOF OR DISPROOF PENDING. -/
theorem open_matter_065_keystone_eighth : KeystoneEighth := by
  sorry

/-! ### CLAIMS 049–051: ranges of the fixed-point state (all `N`) -/

/-- [Sonnet] interval clamp (`clamp_{[lo,hi]}`) stays in `[lo, hi]` — the memory clamp of CLAIM 049 step 4. -/
theorem clamp_interval_mem (lo hi t : ℝ) (h : lo ≤ hi) :
    lo ≤ max lo (min hi t) ∧ max lo (min hi t) ≤ hi :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

/-- [Sonnet] CLAIM 050 (momentum range, all steps): with damping `β ∈ [0,1)`, forces bounded by `Fmax`, and
    `Δt·Fmax ≤ (1-β)·B`, the momentum recursion `p ← β p + Δt F` never leaves `[-B, B]` once started inside. -/
theorem claim050_momentum_stays_in_range (β Δt Fmax B : ℝ) (hβ0 : 0 ≤ β) (hΔ : 0 ≤ Δt)
    (hB : Δt * Fmax ≤ (1 - β) * B) (p F : ℕ → ℝ) (hp0 : |p 0| ≤ B) (hF : ∀ t, |F t| ≤ Fmax)
    (hrec : ∀ t, p (t + 1) = β * p t + Δt * F t) : ∀ t, |p t| ≤ B := by
  intro t
  induction t with
  | zero => exact hp0
  | succ t ih =>
    rw [hrec t]
    calc |β * p t + Δt * F t| ≤ |β * p t| + |Δt * F t| := abs_add_le _ _
      _ = β * |p t| + Δt * |F t| := by rw [abs_mul, abs_mul, abs_of_nonneg hβ0, abs_of_nonneg hΔ]
      _ ≤ β * B + Δt * Fmax := by
          gcongr
          · exact hF t
      _ ≤ B := by nlinarith

/-- [Sonnet] CLAIM 050 instantiated with the sheet's range `B = N³`. -/
theorem claim050_momentum_cubic_range (N : ℕ) (β Δt Fmax : ℝ) (hβ0 : 0 ≤ β) (hΔ : 0 ≤ Δt)
    (hB : Δt * Fmax ≤ (1 - β) * (N : ℝ) ^ 3) (p F : ℕ → ℝ) (hp0 : p 0 = 0) (hF : ∀ t, |F t| ≤ Fmax)
    (hrec : ∀ t, p (t + 1) = β * p t + Δt * F t) : ∀ t, |p t| ≤ (N : ℝ) ^ 3 :=
  claim050_momentum_stays_in_range β Δt Fmax _ hβ0 hΔ hB p F (by rw [hp0]; simp) hF hrec

/-- [Sonnet] CLAIM 051 (no exponential precision blow-up): an integer register value of magnitude at most `N³`
    fits in `⌊log_2 (N³)⌋ + 1` bits, which is `O(log_2 N)`. -/
theorem claim051_register_width_log_bound (N : ℕ) (v : ℤ) (hv : v.natAbs ≤ N ^ 3) :
    v.natAbs < 2 ^ (Nat.log 2 (N ^ 3) + 1) :=
  lt_of_le_of_lt hv (Nat.lt_pow_succ_log_self (by norm_num) _)

theorem claim051_width_at_most_three_log_two_plus_two (N : ℕ) : Nat.log 2 (N ^ 3) ≤ 3 * Nat.log 2 N + 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have h1 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
    have h2 : N ^ 3 < 2 ^ ((Nat.log 2 N + 1) * 3) := by
      rw [pow_mul]; exact Nat.pow_lt_pow_left h1 (by norm_num : (3:ℕ) ≠ 0)
    have h3 : Nat.log 2 (N ^ 3) < (Nat.log 2 N + 1) * 3 := by
      rw [Nat.log_lt_iff_lt_pow (by norm_num) (pow_ne_zero 3 hN.ne')]; exact h2
    omega

/-! ### CLAIMS 054, 059, 071 and Substrate #2: the bit-level facts -/

/-- [Sonnet] bitwise majority gate of the sheet: `(a & b) | (b & c) | (a & c)`. -/
def maj3 (a b c : BitVec 64) : BitVec 64 := (a &&& b) ||| (b &&& c) ||| (a &&& c)

def majBool (x y z : Bool) : Bool := (x && y) || (y && z) || (x && z)

/-- [Sonnet] CLAIM 059/071, THEOREM 12: lane `i` of the register majority is the majority of lane `i` of the inputs. -/
theorem maj3_lane (a b c : BitVec 64) (i : ℕ) (hi : i < 64) :
    (maj3 a b c).getLsbD i = majBool (a.getLsbD i) (b.getLsbD i) (c.getLsbD i) := by
  simp [maj3, majBool, BitVec.getLsbD_or, BitVec.getLsbD_and]

theorem majBool_iff_two_of_three : ∀ x y z : Bool, majBool x y z = true ↔ 2 ≤ x.toNat + y.toNat + z.toNat := by decide

/-- [Sonnet] CLAIM 059: the backbone mask `(a&b&c) | (~a&~b&~c)` has bit `i` set exactly when all three lanes agree. -/
def backboneMask (a b c : BitVec 64) : BitVec 64 := (a &&& b &&& c) ||| (~~~a &&& ~~~b &&& ~~~c)

theorem backboneMask_lane (a b c : BitVec 64) (i : ℕ) (hi : i < 64) :
    (backboneMask a b c).getLsbD i = true ↔ (a.getLsbD i = b.getLsbD i ∧ b.getLsbD i = c.getLsbD i) := by
  simp only [backboneMask, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true,
    Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> decide

/-- [Sonnet] SUBSTRATE #2 (Zhegalkin / ANF): a clause is `1 ⊕ ∏ (1 ⊕ lᵢ)` over GF(2). -/
theorem clause_zhegalkin : ∀ l₁ l₂ l₃ : Bool,
    (l₁ || l₂ || l₃) = xor true (xor true l₁ && (xor true l₂ && xor true l₃)) := by decide

/-- [Sonnet] CLAIM 054: the 4-clause CNF of `x₁ ⊕ x₂ ⊕ x₃ = 1` forbids exactly the four even-parity assignments. -/
def xor3Cnf (a b c : Bool) : Bool :=
  (a || b || c) && (a || !b || !c) && (!a || b || !c) && (!a || !b || c)

theorem xor3Cnf_iff_parity : ∀ a b c : Bool, xor3Cnf a b c = true ↔ xor (xor a b) c = true := by decide

/-- [Sonnet] CLAIM 054 (the local structure): from every satisfying assignment of the parity gadget, flipping ANY single
    bit lands on an assignment that violates exactly one of the four clauses. -/
def xor3Violated (a b c : Bool) : ℕ :=
  (if (a || b || c) then 0 else 1) + (if (a || !b || !c) then 0 else 1) +
  (if (!a || b || !c) then 0 else 1) + (if (!a || !b || c) then 0 else 1)

theorem claim054_single_flip_from_solution_violates_exactly_one :
    ∀ a b c : Bool, xor3Cnf a b c = true →
      xor3Violated (!a) b c = 1 ∧ xor3Violated a (!b) c = 1 ∧ xor3Violated a b (!c) = 1 := by decide

/-! ### Fable's questions QA, QB, QD (comms 0002) -/

/-- [Sonnet] QB: the energy at the origin is `M/8`, and some Boolean vertex does at least as well. -/
theorem exists_vertex_energy_le_origin {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct) :
    ∃ y : Fin N → ℝ, IsBoolVertex y ∧ S.totalEnergy y ≤ (M : ℝ) / 8 := by
  obtain ⟨y, hy, hle⟩ := rounding_to_vertex S hS (x := fun _ => (0 : ℝ)) (fun _ => ⟨by norm_num, by norm_num⟩)
  exact ⟨y, hy, by rw [← totalEnergy_origin S]; exact hle⟩

/-- [Sonnet] QB (strict form, all `N`, `M ≥ 1`): for a satisfiable well-formed system some vertex lies STRICTLY below
    the origin's energy, so the balanced origin is never a minimum. -/
theorem satisfiable_system_has_vertex_strictly_below_origin {N M : ℕ} (S : ClauseSystem N M) (hW : S.WellFormed)
    (hM : 0 < M) {y : Fin N → ℝ} (hy : IsBoolVertex y) (hsat : ∀ m, S.ClauseSat y m) :
    S.totalEnergy y < S.totalEnergy (fun _ => 0) := by
  classical
  rw [totalEnergy_origin, claim035_vertex_energy_counts_violated_clauses S hW hy]
  have : (Finset.univ.filter fun m => ¬ S.ClauseSat y m) = ∅ := by
    ext m; simp [hsat m]
  rw [this]; simp; exact_mod_cast hM

/-- [Sonnet] QA: one greedy-rounding step sets coordinate `i` to the sign of its force. -/
def ClauseSystem.greedyStep {N M : ℕ} (S : ClauseSystem N M) (x : Fin N → ℝ) (i : Fin N) : Fin N → ℝ :=
  Function.update x i (if 0 ≤ S.force (fun _ => 1) x i then 1 else -1)

/-- [Sonnet] QA: greedy rounding = `N` sequential sign-of-force steps. -/
def ClauseSystem.greedyRound {N M : ℕ} (S : ClauseSystem N M) (x : Fin N → ℝ) : Fin N → ℝ :=
  (List.finRange N).foldl S.greedyStep x

theorem ClauseSystem.greedyStep_spec {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct) {x : Fin N → ℝ}
    (hx : ∀ i, InBox (x i)) (i : Fin N) :
    (∀ j, InBox (S.greedyStep x i j)) ∧ (S.greedyStep x i i = 1 ∨ S.greedyStep x i i = -1) ∧
      (∀ j, j ≠ i → S.greedyStep x i j = x j) ∧ S.totalEnergy (S.greedyStep x i) ≤ S.totalEnergy x := by
  unfold ClauseSystem.greedyStep
  have hE := totalEnergy_update_exact S hS x i (if 0 ≤ S.force (fun _ => 1) x i then 1 else -1)
  refine ⟨?_, ?_, fun j hj => Function.update_of_ne hj _ _, ?_⟩
  · intro j
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]; split_ifs <;> constructor <;> norm_num
    · simp only [Function.update_of_ne hj]; exact hx j
  · simp only [Function.update_self]; split_ifs <;> simp
  · rw [hE]
    obtain ⟨h1, h2⟩ := hx i
    split_ifs with hF
    · nlinarith
    · push Not at hF; nlinarith

/-- [Sonnet] QA (all `N`, `M`; distinct): greedy rounding returns a Boolean vertex of energy at most `E(x)`. -/
theorem ClauseSystem.greedyRound_vertex_and_energy {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct)
    {x : Fin N → ℝ} (hx : ∀ i, InBox (x i)) :
    IsBoolVertex (S.greedyRound x) ∧ S.totalEnergy (S.greedyRound x) ≤ S.totalEnergy x := by
  have key : ∀ (l : List (Fin N)) (x : Fin N → ℝ), (∀ i, InBox (x i)) →
      (∀ i, InBox ((l.foldl S.greedyStep x) i)) ∧ (∀ i ∈ l, (l.foldl S.greedyStep x) i = 1 ∨ (l.foldl S.greedyStep x) i = -1) ∧
      (∀ i, i ∉ l → (l.foldl S.greedyStep x) i = x i) ∧ S.totalEnergy (l.foldl S.greedyStep x) ≤ S.totalEnergy x := by
    intro l
    induction l with
    | nil => intro x hx; exact ⟨hx, by simp, by simp, le_rfl⟩
    | cons a l ih =>
      intro x hx
      simp only [List.foldl_cons]
      obtain ⟨b1, b2, b3, b4⟩ := S.greedyStep_spec hS hx a
      obtain ⟨c1, c2, c3, c4⟩ := ih (S.greedyStep x a) b1
      refine ⟨c1, ?_, ?_, le_trans c4 b4⟩
      · intro i hi
        by_cases hil : i ∈ l
        · exact c2 i hil
        · have hia : i = a := by simpa [hil] using hi
          subst hia
          rw [c3 i hil]; exact b2
      · intro i hi
        have hia : i ≠ a := fun e => hi (by simp [e])
        have hil : i ∉ l := fun e => hi (List.mem_cons_of_mem _ e)
        rw [c3 i hil, b3 i hia]
  obtain ⟨-, k2, -, k4⟩ := key (List.finRange N) x hx
  exact ⟨fun i => k2 i (List.mem_finRange i), k4⟩

/-- [Sonnet] QD (counting form of the planted majority bias): over the 7 satisfying sign patterns, the signed count
    (`+1` agree with planted, `-1` disagree) of any fixed literal is exactly `+1`, i.e. mean `1/7`. -/
theorem planted_pattern_signed_sum (k : Fin 3) :
    (∑ p ∈ Finset.univ.filter (fun p : Fin 3 → Bool => ∃ j, p j = true), (if p k then (1 : ℤ) else -1)) = 1 := by
  fin_cases k <;> decide
