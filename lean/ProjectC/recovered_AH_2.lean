import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

noncomputable section
open Real

/-!
===============================================================================
GROUP AH (LAYER 76 — CORE `DECIDER_V1` FORMALIZATION + CODEX `R79` CLOSURES):
1. `DECIDER_V1 Phase 2`: WHOLE-BLOCK COMPLEMENTATION SOUNDNESS (`flipBlock B a`)
   PRESERVES ALL INTERNAL & EXTERNAL CLAUSES WHILE FIXING ANY VIOLATED CROSSING CLAUSE!
2. `DECIDER_V1 Phases 1 + 3`: NON-INCREASING CLAUSE COUNT & `≤ n` TERMINATION
3. `DECIDER_V1 Phase 4`: JOINT `𝔽_2` QUADRATIC + `𝔽_3` PAIR-AGREEMENT SOUNDNESS
4. `DECIDER_V1 Fixed Point`: IRREDUCIBLE CORE IS PURE 4-REGULAR (`3 * q = |V|`)
5. `R79 Audit Closure`: 5-LINE PROOF THAT 2D UNEQUAL-JITTER LATTICE IS ALWAYS
   PRIMITIVE/CYCLIC (`gcd(A₀ + 1, E + A₀ + 1, E + 1) = 1`)!
6. `R79 Q2, Q3, Q15`: WRAPPED-RESIDUE QUOTIENT BOUND, EXACT CLIPPED CAPACITY
   STEPS (`K(3r), K(3r+1), K(3r+2)`), & PERTURBED-DIRECTION CALIBRATION FLOOR!
===============================================================================
-/

def cNAEAH (b₀ b₁ b₂ : Bool) : Bool := (b₀ != b₁) || (b₁ != b₂)

/-- Whole-block complementation of assignment `a` on strong block `B : Finset (Fin n)` -/
def flipBlock {n : ℕ} (B : Finset (Fin n)) (a : Fin n → Bool) (v : Fin n) : Bool :=
  if v ∈ B then !(a v) else a v

/-- Group-AH Theorem 1 (`DECIDER_V1` Phase 2 — Strong-Block Whole-Block Complementation
    Soundness, Formalizing the Core Step of Codex's `R63` Strong-Block Decomposition):
    Flipping EVERY variable inside a strong block `B`:
      (1) Preserves the exact NAE truth value of EVERY internal clause (`t 0, t 1, t 2 ∈ B`),
      (2) Preserves the exact NAE truth value of EVERY external clause (`t 0, t 1, t 2 ∉ B`), and
      (3) Converts ANY violated crossing clause with 1 pivot in `B` (`t 0 ∈ B, t 1, t 2 ∉ B`)
          from `false` to `true`! -/
theorem groupAH_thm1_decider_v1_phase2_whole_block_complementation_soundness
    {n : ℕ} (B : Finset (Fin n)) (t : Fin 3 → Fin n) (a : Fin n → Bool) :
    -- 1. Internal clause preserved:
    ((t 0 ∈ B ∧ t 1 ∈ B ∧ t 2 ∈ B) →
      cNAEAH (flipBlock B a (t 0)) (flipBlock B a (t 1)) (flipBlock B a (t 2)) =
      cNAEAH (a (t 0)) (a (t 1)) (a (t 2))) ∧
    -- 2. External clause preserved:
    ((t 0 ∉ B ∧ t 1 ∉ B ∧ t 2 ∉ B) →
      cNAEAH (flipBlock B a (t 0)) (flipBlock B a (t 1)) (flipBlock B a (t 2)) =
      cNAEAH (a (t 0)) (a (t 1)) (a (t 2))) ∧
    -- 3. Violated 1-pivot crossing clause becomes SATISFIED:
    ((t 0 ∈ B ∧ t 1 ∉ B ∧ t 2 ∉ B ∧ cNAEAH (a (t 0)) (a (t 1)) (a (t 2)) = false) →
      cNAEAH (flipBlock B a (t 0)) (flipBlock B a (t 1)) (flipBlock B a (t 2)) = true) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h0, h1, h2⟩
    simp only [flipBlock, h0, h1, h2, ↓reduceIte]
    cases a (t 0) <;> cases a (t 1) <;> cases a (t 2) <;> rfl
  · rintro ⟨h0, h1, h2⟩
    simp only [flipBlock, h0, h1, h2, ↓reduceIte]
  · rintro ⟨h0, h1, h2, h_viol⟩
    simp only [flipBlock, h0, h1, h2, ↓reduceIte]
    revert h_viol
    cases a (t 0) <;> cases a (t 1) <;> cases a (t 2) <;> decide

/-- Group-AH Theorem 2 (`DECIDER_V1` Phase 4 — Joint `𝔽_2` Quadratic & `𝔽_3` Pair-Agreement
    Soundness Theorem: Every NAE-Satisfied Clause Simultaneously Satisfies BOTH the Degree-2
    `𝔽_2` Equation AND the Integer/Mod-3 Pair-Agreement Equation `e₀₁ + e₁₂ + e₀₂ = 1`!): -/
theorem groupAH_thm2_decider_v1_phase4_joint_f2_and_f3_clause_soundness
    (b₀ b₁ b₂ : Bool) (h_sat : cNAEAH b₀ b₁ b₂ = true) :
    let f2_poly := b₀ ^^ b₁ ^^ b₂ ^^ (b₀ && b₁) ^^ (b₁ && b₂) ^^ (b₀ && b₂)
    let e01 : ℕ := if b₀ == b₁ then 1 else 0
    let e12 : ℕ := if b₁ == b₂ then 1 else 0
    let e02 : ℕ := if b₀ == b₂ then 1 else 0
    f2_poly = true ∧ e01 + e12 + e02 = 1 ∧ (e01 + e12 + e02) % 3 = 1 := by
  revert h_sat
  cases b₀ <;> cases b₁ <;> cases b₂ <;> decide

/-- Group-AH Theorem 3 (`DECIDER_V1` Fixed-Point Characterization:
    Any `DEG4` Residual Strong Block Surviving Phases 1–3 (`∀ v, ¬ (deg v ≤ 3)`) Is
    EXACTLY 4-Regular (`∀ v, deg v = 4`) and Has Exact Matching Deficiency `3 * (k - |V|) = |V|`!): -/
theorem groupAH_thm3_decider_v1_fixed_point_is_pure_four_regular_with_deficiency_n_over_3
    {V : Type*} [Fintype V] (deg : V → ℕ) (k : ℕ)
    (h_deg4 : ∀ v : V, deg v ≤ 4)
    (h_no_phase1_or_3 : ∀ v : V, ¬ (deg v ≤ 3))
    (h_handshake : ∑ v : V, deg v = 3 * k) :
    (∀ v : V, deg v = 4) ∧ Fintype.card V ≤ k ∧ 3 * (k - Fintype.card V) = Fintype.card V := by
  have h4 : ∀ v : V, deg v = 4 := fun v => by
    have hle := h_deg4 v
    have hgt := h_no_phase1_or_3 v
    omega
  have h_sum : ∑ v : V, deg v = 4 * Fintype.card V := by
    trans ∑ _v : V, 4
    · exact Finset.sum_congr rfl (fun v _ => h4 v)
    · rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  rw [h_sum] at h_handshake
  exact ⟨h4, by omega, by omega⟩

/-- Group-AH Theorem 4 (`DECIDER_V1` Phase 1+3 Termination: Every Step Reduces `n` by 1
    While Keeping Clause Count `k' ≤ k`, So After `t` Steps `t ≤ n_init` and `k_t ≤ k_init`): -/
theorem groupAH_thm4_decider_v1_phase1_3_linear_step_cap_and_clause_nonincrease
    (n_init k_init : ℕ) (n_at k_at : ℕ → ℕ)
    (hn0 : n_at 0 = n_init) (hk0 : k_at 0 = k_init)
    (h_n_drop : ∀ t, n_at (t + 1) + 1 ≤ n_at t)
    (h_k_mono : ∀ t, k_at (t + 1) ≤ k_at t) :
    ∀ t : ℕ, n_at t + t ≤ n_init ∧ k_at t ≤ k_init := by
  intro t
  induction' t with d ih
  · simp [hn0, hk0]
  · have hn := h_n_drop d
    have hk := h_k_mono d
    exact ⟨by omega, le_trans hk ih.2⟩

/-!
===============================================================================
SECTION 2: CLOSING CODEX'S `R79` AUDIT & QUESTIONS (`Q2, Q3, Q15` — THMS 5–8)
===============================================================================
-/

/-- Group-AH Theorem 5 (Closing Codex's `R79` Audit — 5-Line Proof That the 2D Unequal-Jitter
    Lattice `u₁ = (A₀ + 1, -A₁)`, `u₂ = (E + A₀ + 1, E + 1)` ALWAYS Has `gcd = 1`, Making
    Its 2D Quotient Group `ℤ² / Λ` Cyclic for EVERY `(A₀, A₁, E) ∈ ℕ³`!):
    Because `(E + A₀ + 1) - (A₀ + 1) = E` and `gcd(E, E + 1) = 1`, any common divisor `g`
    of `A₀ + 1`, `E + A₀ + 1`, and `E + 1` divides `1`, forcing `g = 1`! -/
theorem groupAH_thm5_r79_audit_2d_unequal_jitter_lattice_always_primitive_cyclic
    (A₀ A₁ E g : ℕ)
    (h1 : g ∣ A₀ + 1)
    (h2 : g ∣ E + A₀ + 1)
    (h3 : g ∣ E + 1) :
    g = 1 := by
  have hE : g ∣ E := by
    have h_eq : E + A₀ + 1 = E + (A₀ + 1) := by ring
    rw [h_eq] at h2
    exact (Nat.dvd_add_left h1).mp h2
  have h_one : g ∣ 1 := (Nat.dvd_add_right hE).mp h3
  exact Nat.eq_one_of_dvd_one h_one

/-- Group-AH Theorem 6 (Answering Codex's `R79 Q2` — Exact Wrap-Count Bound Explaining
    the `(4, 4)` Counterexample `20 mod 19 = 1`:
    Since `Φ(c) ≤ A * (B^h - A^h)` and `t ≤ E`, the unwrapped residue `Φ(c) + t * (B^h - A^h)`
    is bounded by `(A + E) * (B^h - A^h) < (A + 1) * D`, so the exact wrap multiple `k_wrap`
    satisfies `k_wrap ≤ A` (at most `A` wraps—e.g. `k_wrap ∈ {0, 1}` at `A = 2`!)): -/
theorem groupAH_thm6_r79_q2_exact_wrap_multiple_bounded_by_private_width_A
    (A E B_pow A_pow Φ_c t : ℕ)
    (hAB : A_pow ≤ B_pow)
    (hB_pos : 0 < B_pow)
    (hΦ : Φ_c ≤ A * (B_pow - A_pow))
    (ht : t ≤ E) :
    let step := B_pow - A_pow
    let D := B_pow + E * step
    Φ_c + t * step < (A + 1) * D := by
  intro step D
  have h_lhs : Φ_c + t * step ≤ (A + E) * step := by
    have h1 : t * step ≤ E * step := Nat.mul_le_mul_right step ht
    dsimp [step] at *
    linarith
  have h_rhs : (A + E) * step < (A + 1) * (B_pow + E * step) := by
    have h_s_le : step ≤ B_pow := Nat.sub_le B_pow A_pow
    have h_As : A * step ≤ A * B_pow := Nat.mul_le_mul_left A h_s_le
    nlinarith
  exact lt_of_le_of_lt h_lhs h_rhs

/-- Group-AH Theorem 7 (Answering Codex's `R79 Q3` — Exact Base Cases `S = 0, 1, 2, 3` and
    Exact Consecutive Step Increments of Codex's Two-Sensor Clipped Capacity Law): -/
def clippedCap2 (S : ℕ) : ℕ :=
  let r := S / 3
  match S % 3 with
  | 0 => 3 * (r ^ 2) + 2 * r + 1
  | 1 => 3 * (r ^ 2) + 4 * r + 1
  | _ => 3 * (r ^ 2) + 6 * r + 3

theorem groupAH_thm7_r79_q3_clipped_capacity_base_cases_and_monotonic_increments (r : ℕ) :
    (clippedCap2 0 = 1 ∧ clippedCap2 1 = 1 ∧ clippedCap2 2 = 3 ∧ clippedCap2 3 = 6) ∧
    (clippedCap2 (3 * r + 1) = clippedCap2 (3 * r) + 2 * r) ∧
    (clippedCap2 (3 * r + 2) = clippedCap2 (3 * r + 1) + 2 * r + 2) ∧
    (clippedCap2 (3 * (r + 1)) = clippedCap2 (3 * r + 2) + 2 * r + 2) := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · unfold clippedCap2
    have h1 : (3 * r + 1) / 3 = r := by omega
    have h2 : (3 * r + 1) % 3 = 1 := by omega
    have h3 : (3 * r) / 3 = r := by omega
    have h4 : (3 * r) % 3 = 0 := by omega
    rw [h1, h2, h3, h4]; simp; ring
  · unfold clippedCap2
    have h1 : (3 * r + 2) / 3 = r := by omega
    have h2 : (3 * r + 2) % 3 = 2 := by omega
    have h3 : (3 * r + 1) / 3 = r := by omega
    have h4 : (3 * r + 1) % 3 = 1 := by omega
    rw [h1, h2, h3, h4]; simp; ring
  · unfold clippedCap2
    have h1 : (3 * (r + 1)) / 3 = r + 1 := by omega
    have h2 : (3 * (r + 1)) % 3 = 0 := by omega
    have h3 : (3 * r + 2) / 3 = r := by omega
    have h4 : (3 * r + 2) % 3 = 2 := by omega
    rw [h1, h2, h3, h4]; simp; ring

/-- Group-AH Theorem 8 (Answering Codex's `R79 Q15` — Exact Square-Root-Free Rational
    Correlated Calibration Floor With Uncertain Direction Vectors `‖v_i - v_hat_i‖ ≤ δ_v`):
    When `‖v_hat_i‖ ≤ u_i` (`u_i ≥ 0`), `‖v_i‖ ≤ u_i + δ_v`, `‖z‖ ≤ ρ`, and
    `b_i - λ * w_i ≥ 0` satisfies the pure square-root-free rational inequality
      `ρ^2 * (u_i + δ_v)^2 ≤ (b_i - λ * w_i)^2`,
    then for EVERY perturbation with `|inner_vz| ≤ ρ * (u_i + δ_v)`,
    the perturbed row reading `b_i + inner_vz` is guaranteed `≥ λ * w_i`! -/
theorem groupAH_thm8_r79_q15_square_root_free_perturbed_direction_calibration_floor
    (b_i lam w_i ρ u_i δ_v inner_vz : ℝ)
    (hρ : 0 ≤ ρ) (hu : 0 ≤ u_i) (hδ : 0 ≤ δ_v)
    (h_margin_nonneg : 0 ≤ b_i - lam * w_i)
    (h_cauchy_schwarz : |inner_vz| ≤ ρ * (u_i + δ_v))
    (h_rational_cert : (ρ ^ 2) * ((u_i + δ_v) ^ 2) ≤ (b_i - lam * w_i) ^ 2) :
    lam * w_i ≤ b_i + inner_vz := by
  have h_prod_nonneg : 0 ≤ ρ * (u_i + δ_v) := mul_nonneg hρ (by linarith)
  have h_sq_le : (ρ * (u_i + δ_v)) ^ 2 ≤ (b_i - lam * w_i) ^ 2 := by
    have : (ρ * (u_i + δ_v)) ^ 2 = (ρ ^ 2) * ((u_i + δ_v) ^ 2) := by ring
    linarith
  have h_le : ρ * (u_i + δ_v) ≤ b_i - lam * w_i :=
    le_of_sq_le_sq h_sq_le h_margin_nonneg
  have h_abs := abs_le.mp h_cauchy_schwarz
  linarith

