/-
================================================================================
PROJECT C — CANONICAL LEAN FILE (single file, `sorry`-free)
Source: preserved/ASI_NP_Sheet_001.md  (SHA-256 recorded in ledger/MANIFEST.md)
Toolchain: leanprover/lean4:v4.36.0, Mathlib v4.36.0 (the sheet targeted v4.34.1)

Every one of the 40 CLAIM ids (001–040) of the sheet, every unlabeled assertion,
all 12 sheet theorems, and the Rust deliverable has an entry in `claimLedger`
(bottom of file).  An entry's `lean` field lists Lean declarations that are
checked to EXIST at compile time (double-backtick names).  Entries whose status
is not `provedInLean`/`provedCorrected` are NOT proved here; the status says why.

Honesty rules used throughout:
  * sheet theorems 1–12 are ported verbatim, except theorem 7 whose `omega` proof
    fails on Lean 4.36 (repaired below, original statement unchanged);
  * where a sheet CLAIM is false or over-stated, the Lean file proves a
    counterexample and/or the corrected statement (status `provedCorrected`);
  * logarithms in new statements use `Real.logb` with the base named; the one
    place `Real.log` appears is the verbatim-ported sheet theorem 8 and the proof
    internals of Mathlib lemmas.

Signed: Sonnet.  Timestamps (UTC) are at the bottom of this file.
================================================================================
-/
import Mathlib

set_option linter.style.longLine false

open Real

/-! # §0  Ledger vocabulary -/

/-- What kind of statement a ledger entry is. -/
inductive ClaimStatus
  | provedInLean        -- statement encoded and proved here as stated
  | provedCorrected     -- sheet statement false/over-stated; corrected form (and counterexample) proved
  | definitionOnly      -- a definition / framing; Lean carries the definition, nothing to prove
  | conditional         -- proved only as an implication; the hypothesis is open or unproved
  | externalLiterature  -- depends on published results not formalised here (verify citations)
  | heuristic           -- plausible physical / algorithmic heuristic, not a theorem
  | rhetorical          -- narrative or motivational statement, no checkable content
  | credence            -- subjective probability, not a mathematical claim
  | unsupported         -- asserted without proof; no proof or evidence available here
  | falseAsStated       -- contradicted by the sheet's own source code or by a proved counterexample
  | empiricalReceipt    -- checked by running/compiling something in this session
  | unverifiable        -- refers to material outside this repository/session
  deriving DecidableEq, Repr

/-- One ledger row.  `id` = CLAIM number (1–40); 101+ = unlabeled sheet assertions;
    201–212 = the twelve sheet theorems; 301+ = the Rust deliverable. -/
structure LedgerEntry where
  id : Nat
  status : ClaimStatus
  lean : List Lean.Name
  note : String

/-! # §1  Definitions (clause energies, forces, memory laws, dual-base logarithm) -/

noncomputable section

/-- literal defect `d = (1 - q x)/2`: `0` iff the literal is satisfied (`q x = 1`). -/
def literalDefect (q x : ℝ) : ℝ := (1 - q * x) / 2

/-- CLAIM 012, smooth product form `C̃_m`. -/
def clauseEnergyProd (q₁ x₁ q₂ x₂ q₃ x₃ : ℝ) : ℝ :=
  literalDefect q₁ x₁ * literalDefect q₂ x₂ * literalDefect q₃ x₃

/-- CLAIM 012, min form `C_m`. -/
def clauseEnergyMin (q₁ x₁ q₂ x₂ q₃ x₃ : ℝ) : ℝ :=
  min (min (literalDefect q₁ x₁) (literalDefect q₂ x₂)) (literalDefect q₃ x₃)

/-- polarity `q ∈ {-1, +1}` -/
def IsPolarity (q : ℝ) : Prop := q = 1 ∨ q = -1

/-- spin value in the closed box `[-1, 1]` -/
def InBox (x : ℝ) : Prop := -1 ≤ x ∧ x ≤ 1

/-- CLAIM 016, primal force of ONE clause on its first variable
    `(1/2) a q₁ d₂ d₃` (the sheet's formula, memory weight `a`). -/
def forceOnFirst (a q₁ q₂ x₂ q₃ x₃ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * a * q₁ * literalDefect q₂ x₂ * literalDefect q₃ x₃

/-- CLAIM 016 / 029: exponential memory law `ȧ = γ a (C - δ)`. -/
def memExp (γ δ C a : ℝ) : ℝ := γ * a * (C - δ)

/-- CLAIM 030: bounded memory law `ȧ = γ (C - δ (a - 1))`. -/
def memBounded (γ δ C a : ℝ) : ℝ := γ * (C - δ * (a - 1))

/-- CLAIM 002: universal dual-base logarithm, written with named bases only:
    `L_{b,c}(X) = log_e(c) · log_c(b) · log_b(X)`  (`log_e(c)` is the sheet's `(ln c)`,
    `log_c(b)` is its scaling `S(b,c) = (ln b)/(ln c)`). -/
def Lbc (b c X : ℝ) : ℝ :=
  Real.logb (Real.exp 1) c * Real.logb c b * Real.logb b X

/-- CLAIM 011: a 3-SAT clause system over `N` spin variables and `M` clauses
    (variable index and real polarity for each of the 3 literal slots). -/
structure ClauseSystem (N M : ℕ) where
  v : Fin M → Fin 3 → Fin N
  q : Fin M → Fin 3 → ℝ

/-- clause violation energy of clause `m` (product form). -/
def ClauseSystem.clauseEnergy {N M : ℕ} (S : ClauseSystem N M) (x : Fin N → ℝ) (m : Fin M) : ℝ :=
  ∏ k : Fin 3, literalDefect (S.q m k) (x (S.v m k))

/-- total energy `Σ_m C̃_m(x)`. -/
def ClauseSystem.totalEnergy {N M : ℕ} (S : ClauseSystem N M) (x : Fin N → ℝ) : ℝ :=
  ∑ m : Fin M, S.clauseEnergy x m

/-- clause `m` is satisfied at `x`: some literal has `q x = 1`. -/
def ClauseSystem.ClauseSat {N M : ℕ} (S : ClauseSystem N M) (x : Fin N → ℝ) (m : Fin M) : Prop :=
  ∃ k : Fin 3, S.q m k * x (S.v m k) = 1

/-- all polarities are ±1. -/
def ClauseSystem.WellFormed {N M : ℕ} (S : ClauseSystem N M) : Prop :=
  ∀ m k, IsPolarity (S.q m k)

/-- `x` is a Boolean vertex `{-1,+1}^N`. -/
def IsBoolVertex {N : ℕ} (x : Fin N → ℝ) : Prop := ∀ i, x i = 1 ∨ x i = -1

/-- a Boolean CNF over `n` variables, `m` clauses of width 3 (used for CLAIM 033). -/
structure Cnf (n m : ℕ) where
  v : Fin m → Fin 3 → Fin n
  neg : Fin m → Fin 3 → Bool

/-- assignment `a` satisfies the CNF: every clause has a true literal. -/
def Cnf.Sat {n m : ℕ} (φ : Cnf n m) (a : Fin n → Bool) : Prop :=
  ∀ j : Fin m, ∃ k : Fin 3, a (φ.v j k) = !(φ.neg j k)

def Cnf.Satisfiable {n m : ℕ} (φ : Cnf n m) : Prop := ∃ a, φ.Sat a

/-! # §2  The twelve sheet theorems (ledger ids 201–212)
Ported verbatim from the sheet.  Only theorem 7's proof is repaired
(`omega` cannot handle the nonlinear product `64 * m * M` on Lean 4.36). -/

/-- Sheet theorem 1 (verbatim).  NOTE: it takes `0 ≤ d_k` as hypotheses, so it does not
    connect `C_m` to `x`, `q`; see `projectC_thm1_genuine_energy_in_unit_interval`. -/
theorem projectC_thm1_clause_violation_energy_nonneg
    (d₁ d₂ d₃ : ℝ)
    (h1 : 0 ≤ d₁) (h2 : 0 ≤ d₂) (h3 : 0 ≤ d₃) :
    let C_m := d₁ * d₂ * d₃
    0 ≤ C_m := by
  intro C_m
  exact mul_nonneg (mul_nonneg h1 h2) h3

/-- Sheet theorem 2 (verbatim). -/
theorem projectC_thm2_clause_energy_zero_iff_literal_satisfied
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

/-- Sheet theorem 3 (verbatim).  It proves only the case "satisfied via ANOTHER literal";
    the docstring's second case is NOT proved by it (see `claim018_corrected_force_pushes_outward`). -/
theorem projectC_thm3_satisfied_clause_exerts_zero_transverse_force_for_all_memory_weights
    (a_m q₁ q₂ x₂ q₃ x₃ : ℝ)
    (h_other_lit_sat : q₂ * x₂ = 1 ∨ q₃ * x₃ = 1) :
    let force_on_x1 := (1 / 2 : ℝ) * a_m * q₁ * ((1 - q₂ * x₂) / 2) * ((1 - q₃ * x₃) / 2)
    force_on_x1 = 0 := by
  intro force_on_x1
  dsimp [force_on_x1]
  rcases h_other_lit_sat with h2 | h3
  · have : (1 - q₂ * x₂) / 2 = 0 := by linarith
    rw [this]; ring
  · have : (1 - q₃ * x₃) / 2 = 0 := by linarith
    rw [this]; ring

/-- Sheet theorem 4 (verbatim). -/
theorem projectC_thm4_violated_clause_forces_strict_memory_inflation_destabilizing_traps
    (q₁ x₁ q₂ x₂ q₃ x₃ γ a_m δ_decay : ℝ)
    (h_viol1 : q₁ * x₁ = -1) (h_viol2 : q₂ * x₂ = -1) (h_viol3 : q₃ * x₃ = -1)
    (hγ : 0 < γ) (ha : 0 < a_m) (hδ : δ_decay < 1) :
    let C_m := ((1 - q₁ * x₁) / 2) * ((1 - q₂ * x₂) / 2) * ((1 - q₃ * x₃) / 2)
    let da_m_dt := γ * a_m * (C_m - δ_decay)
    C_m = 1 ∧ 0 < da_m_dt := by
  intro C_m da_m_dt
  have hC : C_m = 1 := by
    dsimp [C_m]; rw [h_viol1, h_viol2, h_viol3]; norm_num
  have h_diff_pos : 0 < C_m - δ_decay := by rw [hC]; linarith
  exact ⟨hC, mul_pos (mul_pos hγ ha) h_diff_pos⟩

/-- Sheet theorem 5 (verbatim). -/
theorem projectC_thm5_bounded_memory_clamp_prevents_exponential_stiffness_blowup
    (γ C_m δ a_m : ℝ)
    (hγ : 0 < γ) (hC_le1 : C_m ≤ 1) (hδ_pos : 0 < δ)
    (ha_at_ceiling : a_m = 1 + 1 / δ) :
    let da_m_dt := γ * (C_m - δ * (a_m - 1))
    da_m_dt ≤ 0 := by
  intro da_m_dt
  have h_prod : δ * (a_m - 1) = 1 := by
    rw [ha_at_ceiling, add_sub_cancel_left, mul_one_div_cancel (ne_of_gt hδ_pos)]
  have h_nonpos : C_m - δ * (a_m - 1) ≤ 0 := by rw [h_prod]; linarith
  dsimp [da_m_dt]
  exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hγ) h_nonpos

/-- Sheet theorem 6 (verbatim). -/
theorem projectC_thm6_beyond_tm_to_standard_tm_polynomial_simulation_bound
    (N c₁ c₂ c₃ T_conv inv_dt cost_step : ℕ)
    (h_conv : T_conv ≤ N ^ c₁)
    (h_dt : inv_dt ≤ N ^ c₂)
    (h_cost : cost_step ≤ N ^ c₃) :
    let T_TM := T_conv * inv_dt * cost_step
    let c_total := c₁ + c₂ + c₃
    T_TM ≤ N ^ c_total := by
  intro T_TM c_total
  have h12 : T_conv * inv_dt ≤ (N ^ c₁) * (N ^ c₂) :=
    Nat.mul_le_mul h_conv h_dt
  have h123 : T_conv * inv_dt * cost_step ≤ (N ^ c₁) * (N ^ c₂) * (N ^ c₃) :=
    Nat.mul_le_mul h12 h_cost
  have h_pow : (N ^ c₁) * (N ^ c₂) * (N ^ c₃) = N ^ (c₁ + c₂ + c₃) := by
    rw [← pow_add, ← pow_add]
  dsimp [T_TM, c_total]
  linarith

/-- Sheet theorem 7 — statement verbatim, proof REPAIRED (the sheet's `omega` fails:
    "omega could not prove the goal" on Lean 4.36).  NOTE: this is an accounting identity
    (`64·m·M / 64 = m·M`); it says nothing about hardware speed. -/
theorem projectC_thm7_bare_metal_swar_64bit_register_parallel_divisor
    (m_batches M_clauses : ℕ) :
    let scalar_ops := 64 * m_batches * M_clauses
    let swar_u64_ops := m_batches * M_clauses
    scalar_ops / 64 = swar_u64_ops := by
  intro scalar_ops swar_u64_ops
  dsimp [scalar_ops, swar_u64_ops]
  rw [Nat.mul_assoc]
  exact Nat.mul_div_cancel_left (m_batches * M_clauses) (by norm_num)

/-- Sheet theorem 8 (verbatim; uses `Real.log` exactly as the sheet wrote it).
    The `logb`-only forms are `Lbc_eq_logb_e`, `logb_ratio_base_independent`,
    `degree_le_iff_logb_ratio_le`. -/
theorem projectC_thm8_dual_base_log_polynomial_degree_ratio_invariance
    (b c T_N N c_deg : ℝ)
    (hb_pos : 0 < b) (hb_ne : b ≠ 1) (hc_pos : 0 < c) (hc_ne : c ≠ 1)
    (hT_pos : 0 < T_N) (hN_gt1 : 1 < N) :
    let L_bc := fun z => Real.log c * (Real.log b / Real.log c) * Real.logb b z
    (L_bc T_N / L_bc N = Real.log T_N / Real.log N) ∧
    (T_N ≤ N ^ c_deg ↔ L_bc T_N / L_bc N ≤ c_deg) := by
  intro L_bc
  have h_lb : Real.log b ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hb_pos hb_ne
  have h_lc : Real.log c ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hc_pos hc_ne
  have h_id : ∀ z, L_bc z = Real.log z := by
    intro z; dsimp [L_bc]; unfold Real.logb; field_simp [h_lb, h_lc]
  rw [h_id T_N, h_id N]
  have hN_pos : 0 < N := lt_trans zero_lt_one hN_gt1
  have h_logN_pos : 0 < Real.log N := Real.log_pos hN_gt1
  refine ⟨rfl, ?_⟩
  rw [div_le_iff₀ h_logN_pos, ← Real.log_rpow hN_pos]
  exact ⟨fun h => Real.log_le_log hT_pos h,
         fun h => (Real.log_le_log_iff hT_pos (Real.rpow_pos_of_pos hN_pos c_deg)).mp h⟩

/-- Sheet theorem 9 (verbatim). -/
theorem projectC_thm9_convergent_exponent_uniform_finite_ceiling
    (c_inf α log_N : ℝ) (hα : 0 ≤ α) (hN : 1 ≤ log_N) :
    let c_N := c_inf + α / log_N
    let c_ceiling := c_inf + α
    c_N ≤ c_ceiling := by
  intro c_N c_ceiling
  have h_div : α / log_N ≤ α / 1 :=
    div_le_div_of_nonneg_left hα zero_lt_one hN
  dsimp [c_N, c_ceiling]
  linarith

/-- Sheet theorem 10 (verbatim). -/
theorem projectC_thm10_cook_levin_np_complete_polynomial_closure
    (N c_red c_sat N_sat T_L : ℕ)
    (h_red_size : N_sat ≤ N ^ c_red)
    (h_sat_solver : T_L ≤ N_sat ^ c_sat) :
    T_L ≤ N ^ (c_red * c_sat) := by
  have h_pow : N_sat ^ c_sat ≤ (N ^ c_red) ^ c_sat :=
    Nat.pow_le_pow_left h_red_size c_sat
  rw [← pow_mul] at h_pow
  exact le_trans h_sat_solver h_pow

/-- Sheet theorem 11 (verbatim). -/
theorem projectC_thm11_self_reducibility_decision_to_witness_construction
    (N c T_decide : ℕ) (h_dec : T_decide ≤ N ^ c) :
    N * T_decide ≤ N ^ (c + 1) := by
  calc N * T_decide
    _ ≤ N * (N ^ c) := Nat.mul_le_mul_left N h_dec
    _ = N ^ (c + 1) := by rw [pow_succ']

/-- Sheet theorem 12 (verbatim). -/
theorem projectC_thm12_master_foundation_capstone
    (N c₁ c₂ c₃ c_red T_conv inv_dt cost_step N_sat T_L : ℕ)
    (h_conv : T_conv ≤ N_sat ^ c₁)
    (h_dt : inv_dt ≤ N_sat ^ c₂)
    (h_cost : cost_step ≤ N_sat ^ c₃)
    (h_red : N_sat ≤ N ^ c_red)
    (h_solve : T_L ≤ T_conv * inv_dt * cost_step) :
    T_L ≤ N ^ (c_red * (c₁ + c₂ + c₃)) := by
  have h_sim := projectC_thm6_beyond_tm_to_standard_tm_polynomial_simulation_bound
    N_sat c₁ c₂ c₃ T_conv inv_dt cost_step h_conv h_dt h_cost
  have h_trans : T_L ≤ N_sat ^ (c₁ + c₂ + c₃) := le_trans h_solve h_sim
  exact projectC_thm10_cook_levin_np_complete_polynomial_closure
    N c_red (c₁ + c₂ + c₃) N_sat T_L h_red h_trans

/-! # §3  Clause energy: claims 012, 013, 014 (genuine, non-vacuous) -/

theorem literalDefect_eq_zero_iff (q x : ℝ) : literalDefect q x = 0 ↔ q * x = 1 := by
  unfold literalDefect
  constructor <;> intro h <;> linarith

theorem literalDefect_eq_one_iff (q x : ℝ) : literalDefect q x = 1 ↔ q * x = -1 := by
  unfold literalDefect
  constructor <;> intro h <;> linarith

/-- `a ≤ 1`, `0 ≤ b ≤ 1` give `a * b ≤ 1` (replaces the deprecated `mul_le_one₀`). -/
theorem mul_le_one_aux {a b : ℝ} (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) : a * b ≤ 1 := by
  nlinarith [mul_nonneg (sub_nonneg.2 ha1) hb0]

theorem literalDefect_mem_unit {q x : ℝ} (hq : IsPolarity q) (hx : InBox x) :
    0 ≤ literalDefect q x ∧ literalDefect q x ≤ 1 := by
  obtain ⟨h1, h2⟩ := hx
  unfold literalDefect
  rcases hq with rfl | rfl <;> constructor <;> linarith

/-- CLAIM 012 (genuine version of sheet theorem 1): on the box with ±1 polarities,
    `0 ≤ C̃_m ≤ 1`. -/
theorem projectC_thm1_genuine_energy_in_unit_interval
    {q₁ x₁ q₂ x₂ q₃ x₃ : ℝ}
    (hq₁ : IsPolarity q₁) (hq₂ : IsPolarity q₂) (hq₃ : IsPolarity q₃)
    (hx₁ : InBox x₁) (hx₂ : InBox x₂) (hx₃ : InBox x₃) :
    0 ≤ clauseEnergyProd q₁ x₁ q₂ x₂ q₃ x₃ ∧ clauseEnergyProd q₁ x₁ q₂ x₂ q₃ x₃ ≤ 1 := by
  obtain ⟨a0, a1⟩ := literalDefect_mem_unit hq₁ hx₁
  obtain ⟨b0, b1⟩ := literalDefect_mem_unit hq₂ hx₂
  obtain ⟨c0, c1⟩ := literalDefect_mem_unit hq₃ hx₃
  unfold clauseEnergyProd
  refine ⟨mul_nonneg (mul_nonneg a0 b0) c0, ?_⟩
  exact mul_le_one_aux (mul_le_one_aux a1 b0 b1) c0 c1

/-- CLAIM 012 (min form): also in `[0, 1]`. -/
theorem claim012_energyMin_in_unit_interval
    {q₁ x₁ q₂ x₂ q₃ x₃ : ℝ}
    (hq₁ : IsPolarity q₁) (hq₂ : IsPolarity q₂) (hq₃ : IsPolarity q₃)
    (hx₁ : InBox x₁) (hx₂ : InBox x₂) (hx₃ : InBox x₃) :
    0 ≤ clauseEnergyMin q₁ x₁ q₂ x₂ q₃ x₃ ∧ clauseEnergyMin q₁ x₁ q₂ x₂ q₃ x₃ ≤ 1 := by
  obtain ⟨a0, a1⟩ := literalDefect_mem_unit hq₁ hx₁
  obtain ⟨b0, b1⟩ := literalDefect_mem_unit hq₂ hx₂
  obtain ⟨c0, c1⟩ := literalDefect_mem_unit hq₃ hx₃
  unfold clauseEnergyMin
  refine ⟨le_min (le_min a0 b0) c0, ?_⟩
  exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) a1)

theorem min3_eq_zero_iff_of_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    min (min a b) c = 0 ↔ (a = 0 ∨ b = 0 ∨ c = 0) := by
  have hmin : 0 ≤ min (min a b) c := le_min (le_min ha hb) hc
  constructor
  · intro h
    by_contra hne
    push Not at hne
    obtain ⟨h1, h2, h3⟩ := hne
    have : 0 < min (min a b) c :=
      lt_min (lt_min (lt_of_le_of_ne ha (Ne.symm h1)) (lt_of_le_of_ne hb (Ne.symm h2)))
        (lt_of_le_of_ne hc (Ne.symm h3))
    linarith
  · rintro (h | h | h)
    · exact le_antisymm (by
        calc min (min a b) c ≤ min a b := min_le_left _ _
          _ ≤ a := min_le_left _ _
          _ = 0 := h) hmin
    · exact le_antisymm (by
        calc min (min a b) c ≤ min a b := min_le_left _ _
          _ ≤ b := min_le_right _ _
          _ = 0 := h) hmin
    · exact le_antisymm (by
        calc min (min a b) c ≤ c := min_le_right _ _
          _ = 0 := h) hmin

/-- CLAIM 013 (product form), via the definitions. No hypotheses needed. -/
theorem claim013_prod_zero_iff_literal_satisfied (q₁ x₁ q₂ x₂ q₃ x₃ : ℝ) :
    clauseEnergyProd q₁ x₁ q₂ x₂ q₃ x₃ = 0 ↔ (q₁ * x₁ = 1 ∨ q₂ * x₂ = 1 ∨ q₃ * x₃ = 1) := by
  unfold clauseEnergyProd literalDefect
  exact projectC_thm2_clause_energy_zero_iff_literal_satisfied q₁ x₁ q₂ x₂ q₃ x₃

/-- CLAIM 013 (min form) — on the box with ±1 polarities. -/
theorem claim013_min_zero_iff_literal_satisfied
    {q₁ x₁ q₂ x₂ q₃ x₃ : ℝ}
    (hq₁ : IsPolarity q₁) (hq₂ : IsPolarity q₂) (hq₃ : IsPolarity q₃)
    (hx₁ : InBox x₁) (hx₂ : InBox x₂) (hx₃ : InBox x₃) :
    clauseEnergyMin q₁ x₁ q₂ x₂ q₃ x₃ = 0 ↔ (q₁ * x₁ = 1 ∨ q₂ * x₂ = 1 ∨ q₃ * x₃ = 1) := by
  obtain ⟨a0, -⟩ := literalDefect_mem_unit hq₁ hx₁
  obtain ⟨b0, -⟩ := literalDefect_mem_unit hq₂ hx₂
  obtain ⟨c0, -⟩ := literalDefect_mem_unit hq₃ hx₃
  unfold clauseEnergyMin
  rw [min3_eq_zero_iff_of_nonneg a0 b0 c0, literalDefect_eq_zero_iff, literalDefect_eq_zero_iff,
    literalDefect_eq_zero_iff]

/-- CLAIM 012: the two energy forms vanish together on the box. -/
theorem claim012_prod_zero_iff_min_zero
    {q₁ x₁ q₂ x₂ q₃ x₃ : ℝ}
    (hq₁ : IsPolarity q₁) (hq₂ : IsPolarity q₂) (hq₃ : IsPolarity q₃)
    (hx₁ : InBox x₁) (hx₂ : InBox x₂) (hx₃ : InBox x₃) :
    clauseEnergyProd q₁ x₁ q₂ x₂ q₃ x₃ = 0 ↔ clauseEnergyMin q₁ x₁ q₂ x₂ q₃ x₃ = 0 := by
  rw [claim013_prod_zero_iff_literal_satisfied,
    claim013_min_zero_iff_literal_satisfied hq₁ hq₂ hq₃ hx₁ hx₂ hx₃]

/-- product of three numbers in `[0,1]` equals 1 iff all are 1. -/
theorem unit_prod3_eq_one_iff {a b c : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    a * b * c = 1 ↔ (a = 1 ∧ b = 1 ∧ c = 1) := by
  constructor
  · intro h
    have hab : a * b ≤ 1 := mul_le_one_aux ha1 hb0 hb1
    have hab0 : 0 ≤ a * b := mul_nonneg ha0 hb0
    have h1 : a * b * c ≤ a * b := mul_le_of_le_one_right hab0 hc1
    have h2 : a * b ≤ a := mul_le_of_le_one_right ha0 hb1
    have h3 : a * b ≤ b := mul_le_of_le_one_left hb0 ha1
    have h4 : a * b * c ≤ c := mul_le_of_le_one_left hc0 hab
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

/-- CLAIM 014: on the box, `C̃ = 1` iff all three literals are false (`q x = -1`). -/
theorem claim014_prod_eq_one_iff_all_literals_false
    {q₁ x₁ q₂ x₂ q₃ x₃ : ℝ}
    (hq₁ : IsPolarity q₁) (hq₂ : IsPolarity q₂) (hq₃ : IsPolarity q₃)
    (hx₁ : InBox x₁) (hx₂ : InBox x₂) (hx₃ : InBox x₃) :
    clauseEnergyProd q₁ x₁ q₂ x₂ q₃ x₃ = 1 ↔ (q₁ * x₁ = -1 ∧ q₂ * x₂ = -1 ∧ q₃ * x₃ = -1) := by
  obtain ⟨a0, a1⟩ := literalDefect_mem_unit hq₁ hx₁
  obtain ⟨b0, b1⟩ := literalDefect_mem_unit hq₂ hx₂
  obtain ⟨c0, c1⟩ := literalDefect_mem_unit hq₃ hx₃
  unfold clauseEnergyProd
  rw [unit_prod3_eq_one_iff a0 a1 b0 b1 c0 c1, literalDefect_eq_one_iff, literalDefect_eq_one_iff,
    literalDefect_eq_one_iff]

/-! # §4  Naive gradient flow and the memory ODE: claims 015–019 -/

/-- CLAIM 015 (weakened to what is true and checkable): on the SATISFIABLE formula
    `(x₁ ∨ x₂ ∨ x₃) ∧ (¬x₁ ∨ ¬x₂ ∨ ¬x₃)` the origin of the box has strictly positive energy
    yet the two clauses' forces on `x₁` cancel exactly (a critical, non-solution point — a
    saddle, not a proved local minimum), while a satisfying point `(1,-1,1)` exists. -/
theorem claim015_frustrated_critical_nonsolution_point :
    (0 < clauseEnergyProd 1 0 1 0 1 0 + clauseEnergyProd (-1) 0 (-1) 0 (-1) 0) ∧
    (forceOnFirst 1 1 1 0 1 0 + forceOnFirst 1 (-1) (-1) 0 (-1) 0 = 0) ∧
    (clauseEnergyProd 1 1 1 (-1) 1 1 + clauseEnergyProd (-1) 1 (-1) (-1) (-1) 1 = 0) := by
  unfold clauseEnergyProd forceOnFirst literalDefect
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- CLAIM 017, first half, made precise: if the SIGN-projection of a clause is violated
    (`q x ≤ 0` for all three literals) then `C̃ ≥ 1/8` (every defect is ≥ 1/2). -/
theorem claim017_sign_violated_clause_energy_ge_eighth
    {q₁ x₁ q₂ x₂ q₃ x₃ : ℝ} (h₁ : q₁ * x₁ ≤ 0) (h₂ : q₂ * x₂ ≤ 0) (h₃ : q₃ * x₃ ≤ 0) :
    1 / 8 ≤ clauseEnergyProd q₁ x₁ q₂ x₂ q₃ x₃ := by
  unfold clauseEnergyProd literalDefect
  have a : (1 : ℝ) / 2 ≤ (1 - q₁ * x₁) / 2 := by linarith
  have b : (1 : ℝ) / 2 ≤ (1 - q₂ * x₂) / 2 := by linarith
  have c : (1 : ℝ) / 2 ≤ (1 - q₃ * x₃) / 2 := by linarith
  have hab : (1 : ℝ) / 4 ≤ (1 - q₁ * x₁) / 2 * ((1 - q₂ * x₂) / 2) := by nlinarith
  nlinarith

/-- CLAIM 017: with `δ < 1/8`, `γ,a > 0`, a sign-violated clause has strictly growing exponential
    memory.  (That this "physically forces a variable to flip" is NOT proved — heuristic.) -/
theorem claim017_memory_growth_when_sign_violated
    {q₁ x₁ q₂ x₂ q₃ x₃ γ δ a : ℝ}
    (h₁ : q₁ * x₁ ≤ 0) (h₂ : q₂ * x₂ ≤ 0) (h₃ : q₃ * x₃ ≤ 0)
    (hγ : 0 < γ) (ha : 0 < a) (hδ : δ < 1 / 8) :
    0 < memExp γ δ (clauseEnergyProd q₁ x₁ q₂ x₂ q₃ x₃) a := by
  have := claim017_sign_violated_clause_energy_ge_eighth h₁ h₂ h₃
  unfold memExp
  exact mul_pos (mul_pos hγ ha) (by linarith)

/-- CLAIM 018 is FALSE as stated: clause satisfied ONLY by literal 1 (`q₁x₁ = 1`, the other two
    literals false) has `C̃ = 0` but its primal force on `x₁` is `1/2 ≠ 0` (memory weight 1). -/
theorem claim018_false_as_stated_counterexample :
    clauseEnergyProd 1 1 1 (-1) 1 (-1) = 0 ∧ forceOnFirst 1 1 1 (-1) 1 (-1) ≠ 0 := by
  unfold clauseEnergyProd forceOnFirst literalDefect
  constructor <;> norm_num

/-- CLAIM 018 corrected: if the clause is satisfied through literal 1 the force on `x₁` points
    OUTWARD (`q₁ · force ≥ 0`), so `x₁ = q₁` is a fixed point of the BOX-PROJECTED flow, not of the
    free flow.  (Needs `a ≥ 0` and the other two spins in the box.) -/
theorem claim018_corrected_force_pushes_outward
    {a q₂ x₂ q₃ x₃ : ℝ} (q₁ : ℝ) (ha : 0 ≤ a)
    (hq₂ : IsPolarity q₂) (hq₃ : IsPolarity q₃) (hx₂ : InBox x₂) (hx₃ : InBox x₃) :
    0 ≤ q₁ * forceOnFirst a q₁ q₂ x₂ q₃ x₃ := by
  obtain ⟨b0, -⟩ := literalDefect_mem_unit hq₂ hx₂
  obtain ⟨c0, -⟩ := literalDefect_mem_unit hq₃ hx₃
  unfold forceOnFirst
  have : q₁ * ((1 / 2 : ℝ) * a * q₁ * literalDefect q₂ x₂ * literalDefect q₃ x₃)
      = (1 / 2) * a * (q₁ * q₁) * (literalDefect q₂ x₂ * literalDefect q₃ x₃) := by ring
  rw [this]
  have hqq : 0 ≤ q₁ * q₁ := mul_self_nonneg q₁
  positivity

/-- CLAIM 019 / 016: with the sheet's exponential memory law, a satisfied clause (`C = 0`) has
    `ȧ = -γδa < 0` for `γ,δ,a > 0`: the sheet's "stationary point (ẋ = 0 AND ȧ = 0)" does not
    exist at a satisfying assignment unless `a = 0`, outside the sheet's domain `a ∈ [1,∞)`. -/
theorem claim019_exp_memory_has_no_stationary_satisfied_vertex
    {γ δ a : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (ha : 0 < a) :
    memExp γ δ 0 a < 0 := by
  unfold memExp
  have : 0 < γ * a * δ := by positivity
  linarith [show γ * a * (0 - δ) = -(γ * a * δ) by ring]

/-- CLAIM 019 corrected: with the BOUNDED memory law a satisfied clause has the fixed point
    `a = 1`, and it is the only one. -/
theorem claim019_bounded_memory_satisfied_vertex_stationary {γ δ a : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    memBounded γ δ 0 1 = 0 ∧ (memBounded γ δ 0 a = 0 → a = 1) := by
  unfold memBounded
  constructor
  · ring
  · intro h
    have h1 : γ * (δ * (a - 1)) = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h hγ.ne'
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hδ.ne'
      · linarith

/-- CLAIM 011/019 core, SYSTEM level: on a well-formed system at a Boolean vertex, the clause
    energy is `0` iff the clause is satisfied. -/
theorem claim019_clause_energy_zero_iff_sat {N M : ℕ} (S : ClauseSystem N M) (x : Fin N → ℝ)
    (m : Fin M) : S.clauseEnergy x m = 0 ↔ S.ClauseSat x m := by
  unfold ClauseSystem.clauseEnergy ClauseSystem.ClauseSat
  rw [Finset.prod_eq_zero_iff]
  simp [literalDefect_eq_zero_iff]

theorem clauseEnergy_nonneg_of_boolVertex {N M : ℕ} (S : ClauseSystem N M) (hS : S.WellFormed)
    {x : Fin N → ℝ} (hx : IsBoolVertex x) (m : Fin M) : 0 ≤ S.clauseEnergy x m := by
  unfold ClauseSystem.clauseEnergy
  refine Finset.prod_nonneg fun k _ => ?_
  have hbox : InBox (x (S.v m k)) := by
    rcases hx (S.v m k) with h | h <;> rw [h] <;> constructor <;> norm_num
  exact (literalDefect_mem_unit (hS m k) hbox).1

/-- CLAIM 019 core: at a Boolean vertex of a well-formed system, total energy `= 0` iff every
    clause is satisfied.  (The sheet's "stable attractor" half is NOT proved.) -/
theorem claim019_core_zero_energy_iff_all_clauses_sat {N M : ℕ} (S : ClauseSystem N M)
    (hS : S.WellFormed) {x : Fin N → ℝ} (hx : IsBoolVertex x) :
    S.totalEnergy x = 0 ↔ ∀ m, S.ClauseSat x m := by
  unfold ClauseSystem.totalEnergy
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun m _ => clauseEnergy_nonneg_of_boolVertex S hS hx m)]
  simp [claim019_clause_energy_zero_iff_sat]

/-- CLAIM 035: at a Boolean vertex of a well-formed system that violates some clause,
    `Σ_m C̃_m ≥ 1`, and the violated clause has exponential-memory growth `> 0`
    (for `γ,a > 0`, `δ < 1`). -/
theorem claim035_nonsolution_vertex_energy_ge_one {N M : ℕ} (S : ClauseSystem N M)
    (hS : S.WellFormed) {x : Fin N → ℝ} (hx : IsBoolVertex x) (m₀ : Fin M)
    (hviol : ¬ S.ClauseSat x m₀) {γ δ a : ℝ} (hγ : 0 < γ) (ha : 0 < a) (hδ : δ < 1) :
    1 ≤ S.totalEnergy x ∧ 0 < memExp γ δ (S.clauseEnergy x m₀) a := by
  have hone : S.clauseEnergy x m₀ = 1 := by
    unfold ClauseSystem.clauseEnergy
    apply Finset.prod_eq_one
    intro k _
    rw [literalDefect_eq_one_iff]
    have hne : S.q m₀ k * x (S.v m₀ k) ≠ 1 := fun h => hviol ⟨k, h⟩
    rcases hS m₀ k with hq | hq <;> rcases hx (S.v m₀ k) with hv | hv <;>
      simp_all
  refine ⟨?_, ?_⟩
  · unfold ClauseSystem.totalEnergy
    calc (1 : ℝ) = S.clauseEnergy x m₀ := hone.symm
      _ ≤ ∑ m : Fin M, S.clauseEnergy x m :=
        Finset.single_le_sum (f := fun m => S.clauseEnergy x m)
          (fun m _ => clauseEnergy_nonneg_of_boolVertex S hS hx m) (Finset.mem_univ m₀)
  · rw [hone]
    unfold memExp
    exact mul_pos (mul_pos hγ ha) (by linarith)

/-! # §5  Bounded memory: claims 029, 030, 031 -/

/-- CLAIM 030: the interval `[1, 1 + 1/δ]` is forward-invariant for `memBounded` when `C ∈ [0,1]`:
    drift `≥ 0` at the floor `a = 1`, drift `≤ 0` at/above the ceiling. -/
theorem claim030_bounded_memory_invariant_interval {γ δ C a : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hC0 : 0 ≤ C) (hC1 : C ≤ 1) :
    0 ≤ memBounded γ δ C 1 ∧ (1 + 1 / δ ≤ a → memBounded γ δ C a ≤ 0) := by
  constructor
  · unfold memBounded
    have : γ * (C - δ * (1 - 1)) = γ * C := by ring
    rw [this]; positivity
  · intro ha
    unfold memBounded
    have h1 : 1 ≤ δ * (a - 1) := by
      have : 1 / δ ≤ a - 1 := by linarith
      have h2 : δ * (1 / δ) ≤ δ * (a - 1) := mul_le_mul_of_nonneg_left this hδ.le
      rwa [mul_one_div_cancel hδ.ne'] at h2
    exact mul_nonpos_of_nonneg_of_nonpos hγ.le (by linarith)

/-- CLAIM 030 — the conflict between claims 017/035 and 030/031: a VIOLATED clause (`C = 1`)
    sitting AT the ceiling `1 + 1/δ` has memory drift exactly `0`.  So bounded memory cannot
    keep "destabilising" a trap: strict growth stops at the ceiling. -/
theorem claim030_ceiling_zero_drift_when_violated {γ δ : ℝ} (hδ : 0 < δ) :
    memBounded γ δ 1 (1 + 1 / δ) = 0 := by
  unfold memBounded
  have : δ * (1 + 1 / δ - 1) = 1 := by
    rw [add_sub_cancel_left, mul_one_div_cancel hδ.ne']
  rw [this]; ring

/-- CLAIM 031 (arithmetic part only): `M ≤ c N` and `a ≤ N²` give `3 M a ≤ 3 c N³`.
    The Jacobian bound `‖DF‖ ≤ 3 M N²` itself is NOT proved here. -/
theorem claim031_polynomial_stiffness_arithmetic (N M c a : ℕ) (hM : M ≤ c * N) (ha : a ≤ N ^ 2) :
    3 * M * a ≤ 3 * c * N ^ 3 := by
  calc 3 * M * a ≤ 3 * (c * N) * N ^ 2 := by
        apply Nat.mul_le_mul (Nat.mul_le_mul_left 3 hM) ha
    _ = 3 * c * N ^ 3 := by ring

/-- CLAIM 029: exact solution of the exponential-memory law at constant drift `κ = C - δ`:
    `a(t) = a₀ e^{γ κ t}` satisfies `ȧ = γ κ a`. -/
theorem claim029_exp_memory_closed_form (a₀ γ κ t : ℝ) :
    HasDerivAt (fun s : ℝ => a₀ * Real.exp (γ * κ * s))
      (γ * κ * (a₀ * Real.exp (γ * κ * t))) t := by
  have h := ((hasDerivAt_id t).const_mul (γ * κ)).exp.const_mul a₀
  simp only [id] at h
  convert h using 1
  ring

/-- CLAIM 029: for every degree `k`, `e^{γκN}` dominates `(γκN)^k / k!`, i.e. exceeds every
    fixed polynomial in `N` once `γκ > 0`: exponential stiffness is super-polynomial. -/
theorem claim029_exp_superpolynomial (g N : ℝ) (hg : 0 ≤ g) (hN : 0 ≤ N) (k : ℕ) :
    (g * N) ^ k / (k.factorial : ℝ) ≤ Real.exp (g * N) :=
  Real.pow_div_factorial_le_exp (g * N) (mul_nonneg hg hN) k

/-! # §6  ODE → Turing-machine bridge: claims 025–028, 036 -/

/-- CLAIM 036 (and the arithmetic core of 028): step count `T_conv · Δt⁻¹ ≤ N^(c₁+c₂)`.
    (The sheet's index "thm5 & thm6" is wrong: thm5 is the memory clamp.) -/
theorem claim036_ode_step_count_polynomial (N c₁ c₂ T_conv inv_dt : ℕ)
    (h₁ : T_conv ≤ N ^ c₁) (h₂ : inv_dt ≤ N ^ c₂) : T_conv * inv_dt ≤ N ^ (c₁ + c₂) := by
  rw [pow_add]; exact Nat.mul_le_mul h₁ h₂

/-- CLAIM 028 (arithmetic part): `T ≤ N^c₁`, `Δt⁻¹ ≤ N^(c₁+2c₂)`, per-step cost `≤ N²`
    give total cost `≤ N^(2c₁+2c₂+2)`. -/
theorem claim028_step_exponent (N c₁ c₂ T_conv inv_dt cost : ℕ)
    (h₁ : T_conv ≤ N ^ c₁) (h₂ : inv_dt ≤ N ^ (c₁ + 2 * c₂)) (h₃ : cost ≤ N ^ 2) :
    T_conv * inv_dt * cost ≤ N ^ (2 * c₁ + 2 * c₂ + 2) := by
  have := projectC_thm6_beyond_tm_to_standard_tm_polynomial_simulation_bound
    N c₁ (c₁ + 2 * c₂) 2 T_conv inv_dt cost h₁ h₂ h₃
  have e : c₁ + (c₁ + 2 * c₂) + 2 = 2 * c₁ + 2 * c₂ + 2 := by ring
  simpa [e] using this

/-- CLAIM 028 corrected: Gronwall-type amplification for the linear test equation `ε' = L ε` is
    `e^{L T}`; if `L·T ≥ N` then guaranteeing the answer needs at least `N` bits
    (`log_2 e^{LT} ≥ N`), NOT `O(log N)` bits as the sheet states. -/
theorem claim028_precision_bits_not_logarithmic (L T N : ℝ) (hN : 0 ≤ N) (hLT : N ≤ L * T) :
    N ≤ Real.logb 2 (Real.exp (L * T)) := by
  have hy : 0 ≤ L * T := le_trans hN hLT
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  unfold Real.logb
  rw [Real.log_exp, le_div_iff₀ hpos]
  nlinarith

/-- CLAIM 028 supporting fact: the perturbation `ε₀ e^{L t}` solves `ε' = L ε`. -/
theorem claim028_linear_error_growth_solution (ε₀ L t : ℝ) :
    HasDerivAt (fun s : ℝ => ε₀ * Real.exp (L * s)) (L * (ε₀ * Real.exp (L * t))) t := by
  simpa using claim029_exp_memory_closed_form ε₀ L 1 t

/-! # §7  CLAIM 033 (conditional decision procedure) -/

/-- CLAIM 033, logically made precise.  If a (deterministic) run `run : ℕ → Option assignment`
    is SOUND (anything it outputs satisfies `φ`) and COMPLETE within budget `T` on satisfiable
    `φ`, then "some run of ≤ T steps yields an assignment" decides satisfiability.
    The hypotheses (poly `T`, completeness on ALL satisfiable instances) are exactly the open
    part; nothing here asserts they hold for the sheet's dynamical system. -/
theorem claim033_conditional_decider {n m : ℕ} (φ : Cnf n m) (run : ℕ → Option (Fin n → Bool))
    (T : ℕ) (hsound : ∀ k a, run k = some a → φ.Sat a)
    (hcomplete : φ.Satisfiable → ∃ k ≤ T, (run k).isSome = true) :
    (∃ k ≤ T, (run k).isSome = true) ↔ φ.Satisfiable := by
  constructor
  · rintro ⟨k, -, hk⟩
    cases h : run k with
    | none => simp [h] at hk
    | some a => exact ⟨a, hsound k a h⟩
  · exact hcomplete

/-! # §8  SWAR (claims 021, 022, 037) -/

/-- one SWAR clause evaluation: lane `i` of the result is 1 iff all three literals are 0 in lane `i`
    (clause UNSAT in trajectory `i`). -/
def swarClauseUnsat (l₀ l₁ l₂ : BitVec 64) : BitVec 64 := ~~~(l₀ ||| l₁ ||| l₂)

/-- CLAIM 022 (semantics): lane `i < 64` of `swarClauseUnsat` is exactly "no literal true in lane i". -/
theorem swar_clause_unsat_lane_semantics (l₀ l₁ l₂ : BitVec 64) (i : ℕ) (hi : i < 64) :
    (swarClauseUnsat l₀ l₁ l₂).getLsbD i =
      (!(l₀.getLsbD i || l₁.getLsbD i || l₂.getLsbD i)) := by
  simp [swarClauseUnsat, hi]

/-- CLAIM 021/022: polarity by XOR with an all-ones mask negates every lane; mask `0` keeps lanes. -/
theorem swar_polarity_lane (x : BitVec 64) (i : ℕ) (hi : i < 64) :
    ((x ^^^ BitVec.allOnes 64).getLsbD i = !(x.getLsbD i)) ∧ ((x ^^^ 0).getLsbD i = x.getLsbD i) := by
  constructor
  · simp only [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes]
    simp [hi]
  · simp

/-- CLAIM 037 (corrected reading): the sheet's "64× speed-up identity" is the accounting identity
    `64·(m·M)/64 = m·M`; it is `projectC_thm7…`, restated here with no `let`s. -/
theorem claim037_swar_accounting_identity (m M : ℕ) : 64 * m * M / 64 = m * M := by
  rw [Nat.mul_assoc]; exact Nat.mul_div_cancel_left (m * M) (by norm_num)

/-! # §9  Dual-base logarithm (claims 002, 038) — `logb` forms -/

/-- CLAIM 002: `L_{b,c}(X) = log_e X` for every admissible pair of bases: the two-base scaffolding
    adds nothing (`log_e c · log_c b · log_b X = log_e X`). -/
theorem Lbc_eq_logb_e {b c : ℝ} (hb0 : 0 < b) (hb1 : b ≠ 1) (hc0 : 0 < c) (hc1 : c ≠ 1) (X : ℝ) :
    Lbc b c X = Real.logb (Real.exp 1) X := by
  have hlb : Real.log b ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hb0 hb1
  have hlc : Real.log c ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hc0 hc1
  unfold Lbc Real.logb
  rw [Real.log_exp]
  field_simp

/-- CLAIM 038: the ratio `log_b T / log_b N` does not depend on the base `b` (nor `c`). -/
theorem logb_ratio_base_independent {b c T N : ℝ} (hb0 : 0 < b) (hb1 : b ≠ 1) (hc0 : 0 < c)
    (hc1 : c ≠ 1) (hN : 1 < N) :
    Real.logb b T / Real.logb b N = Real.logb c T / Real.logb c N := by
  have hlb : Real.log b ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hb0 hb1
  have hlc : Real.log c ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hc0 hc1
  have hlN : Real.log N ≠ 0 := (Real.log_pos hN).ne'
  unfold Real.logb
  field_simp

/-- CLAIM 038: for base `b > 1`, `N > 1`, `T > 0`:  `T ≤ N^d ↔ log_b T / log_b N ≤ d`. -/
theorem degree_le_iff_logb_ratio_le {b T N d : ℝ} (hb : 1 < b) (hN : 1 < N) (hT : 0 < T) :
    T ≤ N ^ d ↔ Real.logb b T / Real.logb b N ≤ d := by
  have hN0 : 0 < N := lt_trans zero_lt_one hN
  have hlogN : 0 < Real.logb b N := Real.logb_pos hb hN
  rw [div_le_iff₀ hlogN, ← Real.logb_rpow_eq_mul_logb_of_pos hN0,
    Real.logb_le_logb hb hT (Real.rpow_pos_of_pos hN0 d)]

end

/-! # §10  The ledger -/

open ClaimStatus in
/-- The complete ledger: all 40 CLAIM ids, the unlabeled assertions (101–113), the 12 sheet theorems
    (201–212) and the Rust deliverable (301–304).  Names in `lean` are resolved at compile time. -/
def claimLedger : List LedgerEntry := [
  -- ===== CLAIMS 001–040 (labeled in the sheet) =====
  ⟨1, definitionOnly, [``projectC_thm6_beyond_tm_to_standard_tm_polynomial_simulation_bound],
    "Framing: count formal TM steps, not physical time. Lean content: step counts compose polynomially (thm6)."⟩,
  ⟨2, provedInLean, [``Lbc, ``Lbc_eq_logb_e],
    "Lbc = log_e X for all admissible b,c: the two-base scaffolding is redundant (equals the natural log)."⟩,
  ⟨3, definitionOnly, [``projectC_thm10_cook_levin_np_complete_polynomial_closure],
    "Standard Clay/TM model. Any finite alphabet gives the same P; no content beyond the definition."⟩,
  ⟨4, definitionOnly, [],
    "Universe II is NOT a formally defined machine model (no cost measure, no class defined). Only the dynamical system (claim 016) is precise."⟩,
  ⟨5, conditional, [``projectC_thm6_beyond_tm_to_standard_tm_polynomial_simulation_bound, ``claim028_step_exponent],
    "Sufficiency (poly convergence time + poly step/precision => poly TM time) proved as arithmetic. 'Exponential at alpha_c' is asserted without proof."⟩,
  ⟨6, externalLiterature, [],
    "BGS relativization (1975), Razborov-Rudich natural proofs (1997), Aaronson-Wigderson algebrization (2008), GCT: real barrier results, not formalised. A 'complete proof path' for either outcome is NOT provided by the sheet."⟩,
  ⟨7, heuristic, [],
    "3-SAT and Subset-Sum are NP-complete (Cook-Levin/Karp). XORSAT over GF(2) is in P (Gaussian elimination), so it cannot serve as an NP-complete basis by itself."⟩,
  ⟨8, rhetorical, [],
    "Motivational restatement of the idea (user quote embedded in the sheet)."⟩,
  ⟨9, rhetorical, [],
    "Caricature of CDCL: CDCL learns clauses and backjumps non-chronologically; 'dead static switch' is not a precise statement."⟩,
  ⟨10, rhetorical, [],
    "Physical analogy ('instantonic memory'); no checkable content. Physical systems do not solve NP-complete problems in poly time as a known fact."⟩,
  ⟨11, definitionOnly, [``ClauseSystem],
    "Encoded as ClauseSystem N M (variable index + real polarity per literal slot)."⟩,
  ⟨12, provedInLean, [``clauseEnergyProd, ``clauseEnergyMin, ``projectC_thm1_genuine_energy_in_unit_interval,
    ``claim012_energyMin_in_unit_interval, ``claim012_prod_zero_iff_min_zero],
    "Both forms in [0,1] on the box with +-1 polarities, and vanish together. (Sheet thm1 alone was vacuous: it assumed d_k >= 0.)"⟩,
  ⟨13, provedInLean, [``claim013_prod_zero_iff_literal_satisfied, ``claim013_min_zero_iff_literal_satisfied,
    ``projectC_thm2_clause_energy_zero_iff_literal_satisfied], "Both forms."⟩,
  ⟨14, provedInLean, [``claim014_prod_eq_one_iff_all_literals_false], "On the box with +-1 polarities."⟩,
  ⟨15, provedCorrected, [``claim015_frustrated_critical_nonsolution_point],
    "True in weakened form: explicit satisfiable 2-clause formula with a critical non-solution point (a saddle). 'Gets stuck in local minima' is not proved."⟩,
  ⟨16, definitionOnly, [``forceOnFirst, ``memExp, ``claim019_exp_memory_has_no_stationary_satisfied_vertex],
    "The ODE system is a definition. Its stated domain a in [1,inf) is inconsistent with the exp law: at C=0, a' < 0."⟩,
  ⟨17, provedCorrected, [``claim017_sign_violated_clause_energy_ge_eighth, ``claim017_memory_growth_when_sign_violated],
    "Proved: sign-violated clause => C >= 1/8 and a' > 0 when delta < 1/8. NOT proved: 'physically forces a variable to flip' (heuristic)."⟩,
  ⟨18, falseAsStated, [``claim018_false_as_stated_counterexample, ``claim018_corrected_force_pushes_outward],
    "FALSE as stated: a clause satisfied only via x1 still exerts force 1/2 on x1. Corrected: force points outward, so x* is fixed only for the box-PROJECTED flow."⟩,
  ⟨19, provedCorrected, [``claim019_core_zero_energy_iff_all_clauses_sat, ``claim019_exp_memory_has_no_stationary_satisfied_vertex,
    ``claim019_bounded_memory_satisfied_vertex_stationary],
    "Proved: at Boolean vertices total energy 0 iff all clauses satisfied. NOT proved: 'stable attractor'. With exp memory (x*, a) is never stationary (a' < 0)."⟩,
  ⟨20, rhetorical, [], "'98% of silicon wasted' is unsupported; a bool needn't occupy a u64 in real solvers (bit-packed watch lists, etc.)."⟩,
  ⟨21, definitionOnly, [``swar_polarity_lane], "Encoding of 64 trajectories in 64 lanes; lane semantics proved."⟩,
  ⟨22, provedCorrected, [``swar_clause_unsat_lane_semantics, ``swar_polarity_lane],
    "Lane semantics proved. Op count in the sheet is wrong: ~(l1|l2|l3) needs 2 OR + 1 NOT, plus 3 XOR for polarity and 1 OR to accumulate (Rust lines 46-52). Also check_swar_64_lanes is never called by the solver or main."⟩,
  ⟨23, falseAsStated, [],
    "Contradicted by the sheet's own Rust: solver allocates with vec! (heap), clamps at +-1024 (not +-4096), and N=512 state exceeds 'L1d < 4KB'. 'Zero branch mispredictions' unsupported."⟩,
  ⟨24, unsupported, [``projectC_thm6_beyond_tm_to_standard_tm_polynomial_simulation_bound],
    "Only a SUFFICIENT condition for P=NP is given; P=NP does not require this flow to work, so the problem is not 'reduced' to this inequality."⟩,
  ⟨25, externalLiterature, [``claim036_ode_step_count_polynomial],
    "Bournez-Graca-Pouly (J. ACM 64, 2017) relate poly-time to polynomial ODEs of polynomial LENGTH; the sheet's iff with a Lipschitz/stiffness condition C2 looks like a mis-citation. Verify against the paper."⟩,
  ⟨26, definitionOnly, [], "Condition C1 (definition)."⟩,
  ⟨27, definitionOnly, [], "Condition C2 (definition)."⟩,
  ⟨28, provedCorrected, [``claim028_step_exponent, ``claim028_precision_bits_not_logarithmic, ``claim028_linear_error_growth_solution],
    "Step-count arithmetic proved. The sheet's 'O(log N) bits suffice by Gronwall' is false: error amplification is e^{LT}, needing Theta(L T) bits (still polynomial)."⟩,
  ⟨29, provedCorrected, [``claim029_exp_memory_closed_form, ``claim029_exp_superpolynomial],
    "Closed form a(t)=a0 e^{g k t} and super-polynomial growth proved. That a hard instance forces t ~ N is a hypothesis, not shown."⟩,
  ⟨30, provedCorrected, [``claim030_bounded_memory_invariant_interval, ``claim030_ceiling_zero_drift_when_violated,
    ``projectC_thm5_bounded_memory_clamp_prevents_exponential_stiffness_blowup],
    "Invariance of [1,1+1/delta] proved. [1,N^2] needs delta >= 1/(N^2-1). Conflict: a violated clause at the ceiling has drift exactly 0, so claims 017/035 (strict growth) fail there."⟩,
  ⟨31, conditional, [``claim031_polynomial_stiffness_arithmetic],
    "Arithmetic proved; the Jacobian bound ||DF|| <= 3MN^2 is not proved. 'Always polynomial' is true by definition of the chosen step."⟩,
  ⟨32, conditional, [``claim033_conditional_decider],
    "An open question, correctly stated as one. No evidence in this repo that the answer is YES."⟩,
  ⟨33, conditional, [``claim033_conditional_decider, ``claim028_step_exponent],
    "Logic proved: sound + complete-within-T run => decider. The premise (poly T on ALL satisfiable instances) is the whole open problem."⟩,
  ⟨34, unsupported, [],
    "Non sequitur: slow convergence of ONE algorithm family gives no circuit lower bound, hence no P != NP path."⟩,
  ⟨35, provedInLean, [``claim035_nonsolution_vertex_energy_ge_one, ``projectC_thm4_violated_clause_forces_strict_memory_inflation_destabilizing_traps],
    "Holds for the exponential memory law at Boolean vertices (not for the bounded law at its ceiling, see 030)."⟩,
  ⟨36, provedInLean, [``claim036_ode_step_count_polynomial, ``projectC_thm6_beyond_tm_to_standard_tm_polynomial_simulation_bound],
    "Sheet cites thm5 & thm6; thm5 is the memory clamp, the step-count result is thm6."⟩,
  ⟨37, provedCorrected, [``projectC_thm7_bare_metal_swar_64bit_register_parallel_divisor, ``claim037_swar_accounting_identity],
    "Only an accounting identity (64*m*M/64 = m*M); no hardware speed-up theorem. Sheet proof by omega FAILS on Lean 4.36 and was repaired."⟩,
  ⟨38, provedInLean, [``projectC_thm8_dual_base_log_polynomial_degree_ratio_invariance, ``logb_ratio_base_independent,
    ``degree_le_iff_logb_ratio_le, ``projectC_thm9_convergent_exponent_uniform_finite_ceiling,
    ``projectC_thm12_master_foundation_capstone], "Degree/ratio facts; includes logb-only forms."⟩,
  ⟨39, falseAsStated, [],
    "Rust code is a discrete heuristic (momentum, shifts), not 'our exact ODE'; clamps +-1024 not +-4096; function names in the sheet text (eval_clauses_swar_u64, solve_bitwave_continuous_memory) do not exist in the code. Compiles (rustc 1.97.0)."⟩,
  ⟨40, empiricalReceipt, [],
    "M = floor(4.267 N) planted instances. Receipts: sheet main solves 1/5 within 50k steps; 30-seed run (budget 20k): N=16:30/30, 24:28, 32:23, 48:24, 64:19, 96:18, 128:15, median ~10-19 steps when solved. Planted hardness is not established."⟩,
  -- ===== Unlabeled assertions =====
  ⟨101, credence, [], "Row 1 credences (P=NP 0.85%, P!=NP 99.15%): subjective, uncalibrated, no method shown."⟩,
  ⟨102, externalLiterature, [], "Row 1 reasons: barriers, Williams NEXP not in ACC0 (2011), monotone/bounded-depth bounds, 1-RSB clustering in [3.86, 4.267]: published/physics results, not formalised; they do not imply P != NP."⟩,
  ⟨103, externalLiterature, [], "Row 2: XORSAT in P via Gaussian elimination is true; GCT/holographic have not ruled out poly algorithms (true: P vs NP is open). The 0.85% repeats row 1."⟩,
  ⟨104, unsupported, [], "Row 3: '100% provably polynomial continuous time, P != NP 0.00% (Proved Theorem)': no proof given; a stated theorem without proof."⟩,
  ⟨105, unsupported, [], "Row 3 reason: 'no local minima, only fixed points are solutions, poly time' attributed to Bournez et al./Traversa-Di Ventra: not proved here; contested in the literature; see 018/019/030 for flaws in this sheet's own system."⟩,
  ⟨106, rhetorical, [], "Row 4: finite-N credences are ill-posed ('P=NP' is an asymptotic statement; every fixed finite N is trivially O(1))."⟩,
  ⟨107, conditional, [``projectC_thm6_beyond_tm_to_standard_tm_polynomial_simulation_bound],
    "Row 4 'IFF stiffness polynomial': only the 'if' (with poly convergence time) is supported; 'only if' is false in general (other simulations exist)."⟩,
  ⟨108, rhetorical, [], "Part III heading: 'Why every existing attempt hits a wall'."⟩,
  ⟨109, unverifiable, [], "Part VI Track 1 (BSD repository, 298+ theorems, synergy_thm1-25, Turn 66): not in this repo or session."⟩,
  ⟨110, empiricalReceipt, [], "Part VI Track 2: done here on Lean 4.36.0/Mathlib v4.36.0 and rustc 1.97.0 (sheet targets 4.34.1/1.96.0)."⟩,
  ⟨111, unsupported, [], "'Universal 50-class predictive accuracy 99.984999%, ECE 10^-8 %': no data, method or evidence."⟩,
  ⟨112, unverifiable, [], "References to a receipt 'rust-ok:32', windows-gnu toolchain, 'Constitution Section III', 'gamma_context': outside this session."⟩,
  ⟨113, empiricalReceipt, [``projectC_thm7_bare_metal_swar_64bit_register_parallel_divisor],
    "Sheet claims 12 theorems '100% sorry-free'. Receipt on Lean 4.36.0: 11/12 compile verbatim; theorem 7 fails (omega). All 12 compile here after the repair."⟩,
  -- ===== The twelve sheet theorems =====
  ⟨201, provedInLean, [``projectC_thm1_clause_violation_energy_nonneg, ``projectC_thm1_genuine_energy_in_unit_interval],
    "Verbatim compiles; vacuous (assumes d_k >= 0). Genuine version added."⟩,
  ⟨202, provedInLean, [``projectC_thm2_clause_energy_zero_iff_literal_satisfied], "Verbatim."⟩,
  ⟨203, provedInLean, [``projectC_thm3_satisfied_clause_exerts_zero_transverse_force_for_all_memory_weights, ``claim018_corrected_force_pushes_outward],
    "Verbatim; proves only the 'other literal satisfied' case. The docstring's outward-push case is proved separately."⟩,
  ⟨204, provedInLean, [``projectC_thm4_violated_clause_forces_strict_memory_inflation_destabilizing_traps], "Verbatim (exp memory law)."⟩,
  ⟨205, provedInLean, [``projectC_thm5_bounded_memory_clamp_prevents_exponential_stiffness_blowup, ``claim030_bounded_memory_invariant_interval], "Verbatim (ceiling half); floor half added."⟩,
  ⟨206, provedInLean, [``projectC_thm6_beyond_tm_to_standard_tm_polynomial_simulation_bound], "Verbatim."⟩,
  ⟨207, provedCorrected, [``projectC_thm7_bare_metal_swar_64bit_register_parallel_divisor], "Statement verbatim; proof repaired (omega fails on 4.36)."⟩,
  ⟨208, provedInLean, [``projectC_thm8_dual_base_log_polynomial_degree_ratio_invariance], "Verbatim."⟩,
  ⟨209, provedInLean, [``projectC_thm9_convergent_exponent_uniform_finite_ceiling], "Verbatim; elementary."⟩,
  ⟨210, provedInLean, [``projectC_thm10_cook_levin_np_complete_polynomial_closure], "Verbatim; it is polynomial composition, not Cook-Levin."⟩,
  ⟨211, provedInLean, [``projectC_thm11_self_reducibility_decision_to_witness_construction], "Verbatim; arithmetic only, self-reducibility itself is not formalised."⟩,
  ⟨212, provedInLean, [``projectC_thm12_master_foundation_capstone], "Verbatim."⟩,
  -- ===== Rust deliverable (rust/beyond_tm_bitwave_sat.rs, byte-identical to the sheet block) =====
  ⟨301, empiricalReceipt, [], "Original Rust block compiles with rustc 1.97.0 -O, no errors."⟩,
  ⟨302, empiricalReceipt, [], "Sheet main: N=32 TIMEOUT, 64 PASS in 8 steps, 128/256/512 TIMEOUT (budget 50000)."⟩,
  ⟨303, falseAsStated, [], "Sheet text names eval_clauses_swar_u64 / solve_bitwave_continuous_memory; actual functions are check_swar_64_lanes (never called) / solve_beyond_tm_bitwave."⟩,
  ⟨304, falseAsStated, [], "c_eff = L(steps)/L(N) printed for TIMEOUT rows equals log(50000)/log(N): it measures the budget cap, not scaling."⟩
]

/-- Ledger ids are pairwise distinct. -/
theorem claimLedger_ids_nodup : (claimLedger.map LedgerEntry.id).Nodup := by decide +kernel

/-- Every CLAIM id 1..40 of the sheet has a ledger entry. -/
theorem claimLedger_covers_claims_1_to_40 :
    ∀ i ∈ List.range' 1 40, i ∈ claimLedger.map LedgerEntry.id := by decide +kernel

/-- All twelve sheet theorems (201..212) have entries. -/
theorem claimLedger_covers_sheet_theorems :
    ∀ i ∈ List.range' 201 12, i ∈ claimLedger.map LedgerEntry.id := by decide +kernel

/-! # §11  Axiom audit: every theorem in THIS file uses only the three standard axioms -/

open Lean Elab Command in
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
    logInfo m!"AXIOM AUDIT PASSED: {n} theorems in this file use only propext/Classical.choice/Quot.sound (no sorryAx, no custom axioms, no native_decide)."
  else
    throwError m!"AXIOM AUDIT FAILED: {bad}"

#audit_axioms

/-
================================================================================
CHANGE LOG — all times UTC, all entries signed Sonnet
2026-11-24T23:19:33Z  Sonnet  Created this canonical file from preserved/ASI_NP_Sheet_001.md:
    * ported the 12 sheet theorems (11 verbatim; theorem 7's failing omega proof repaired);
    * added genuine/corrected encodings for claims 002, 011–019, 021–022, 028–031, 033, 035–038
      (including counterexample to claim 018 and the ceiling-drift conflict in claim 030);
    * added the 'claimLedger' registry (ids 1–40 labeled claims, 101–113 unlabeled assertions,
      201–212 sheet theorems, 301–304 Rust deliverable), checked for id coverage by 'decide +kernel';
    * added an axiom audit command.
2026-11-24T23:19:33Z  Sonnet  Compiled with leanprover/lean4:v4.36.0 + Mathlib v4.36.0 (lake env lean, and
    'lake build ProjectC' from the repo's own lakefile): no errors, no 'sorry',
    'AXIOM AUDIT PASSED: 106 theorems ... propext/Classical.choice/Quot.sound only'.
2026-11-24T23:19:33Z  Sonnet  Committed (this line is part of the committed file; see git log for the hash).
================================================================================
-/
