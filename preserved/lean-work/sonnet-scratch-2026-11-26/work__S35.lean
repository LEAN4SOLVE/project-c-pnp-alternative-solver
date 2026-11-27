import Mathenv.PC
open Real
noncomputable section

/-! # §35  [Sonnet] CLAIMS 028 / 039 — fixed-point rounding is a per-step perturbation: error bound and the number of bits

A machine that rounds every step to a grid of mesh `u = 2^(-B)` is the exact Euler orbit plus a perturbation of size at
most `u` per step.  The discrete Gronwall lemma of §15 therefore gives the error of the integer scheme against the exact
flow, and the number of fractional bits needed is `⌈log_2 (n / ε)⌉`, i.e. `O(log_2 N)` when the step count `n` and the
inverse accuracy `1/ε` are polynomial in `N`.  Logs: `Real.logb 2` = the constant base `c = 2`; `Lbc b c` expresses it in
any variable base `b` with the scaling `L_{b,c}(x) / L_{b,c}(2)`. -/

section FixedPointBits

/-- [Sonnet] CLAIM 039: the integer (fixed-point) orbit differs from the exact orbit by at most
    `e^{L n h} (e₀ + n h τ + n u)` after `n` steps (`τ` = local discretisation error, `u` = rounding per step). -/
theorem claim039_fixed_point_error_bound {L h τ u : ℝ} (hL : 0 ≤ L) (hh : 0 < h) (hτ : 0 ≤ τ) (hu : 0 ≤ u)
    (e : ℕ → ℝ) (he0 : 0 ≤ e 0) (hstep : ∀ k, e (k + 1) ≤ (1 + h * L) * e k + h * τ + u) (n : ℕ) :
    e n ≤ Real.exp (L * (n * h)) * (e 0 + n * h * τ + n * u) := by
  have hτ' : 0 ≤ τ + u / h := by positivity
  have hs : ∀ k, e (k + 1) ≤ (1 + h * L) * e k + h * (τ + u / h) := fun k => by
    have : h * (τ + u / h) = h * τ + u := by field_simp
    rw [this]; linarith [hstep k]
  have := claim028_euler_global_error_bound hL hh.le hτ' e he0 hs n
  have e2 : (n : ℝ) * h * (τ + u / h) = n * h * τ + n * u := by field_simp
  rw [e2] at this
  linarith [this]

/-- [Sonnet] CLAIM 028: with `B = ⌈log_2 (n/ε)⌉` fractional bits the accumulated rounding error `n·2^(-B)` is at most `ε`. -/
theorem claim028_bits_suffice (n ε : ℝ) (hn : 0 < n) (hε : 0 < ε) :
    n * ((2 : ℝ) ^ (⌈Real.logb 2 (n / ε)⌉₊))⁻¹ ≤ ε := by
  have hx : 0 < n / ε := div_pos hn hε
  have h1 : n / ε ≤ (2 : ℝ) ^ (⌈Real.logb 2 (n / ε)⌉₊) := by
    calc n / ε = (2 : ℝ) ^ (Real.logb 2 (n / ε)) := (Real.rpow_logb (by norm_num) (by norm_num) hx).symm
      _ ≤ (2 : ℝ) ^ ((⌈Real.logb 2 (n / ε)⌉₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = (2 : ℝ) ^ (⌈Real.logb 2 (n / ε)⌉₊) := Real.rpow_natCast _ _
  have hp : 0 < (2 : ℝ) ^ (⌈Real.logb 2 (n / ε)⌉₊) := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ hp]
  rw [div_le_iff₀ hε] at h1
  linarith

/-- [Sonnet] CLAIM 028 (dual-base form): the bit count is the dual-base quotient `L_{b,c}(n/ε) / L_{b,c}(2)`, for EVERY
    admissible variable base `b` and constant base `c`. -/
theorem claim028_bits_dual_base (b c x : ℝ) (hb : 0 < b) (hb1 : b ≠ 1) (hc : 0 < c) (hc1 : c ≠ 1) (_hx : 0 < x) :
    Real.logb 2 x = Lbc b c x / Lbc b c 2 := by
  rw [Lbc_eq_logb_e hb hb1 hc hc1 x, Lbc_eq_logb_e hb hb1 hc hc1 2]
  simp [Real.logb, Real.log_exp]

/-- [Sonnet] CLAIM 028 (`O(log_2 N)`): if the step count is at most `N^a` and `1/ε ≤ N^b` (`N ≥ 1`), the number of
    fractional bits needed is at most `⌈(a+b)·log_2 N⌉` — logarithmic in `N`, never exponential. -/
theorem claim028_bits_polylog (N a b : ℕ) (n ε : ℝ) (hN : 1 ≤ N) (hn : 0 < n) (hε : 0 < ε)
    (hna : n ≤ (N : ℝ) ^ a) (hεb : 1 / ε ≤ (N : ℝ) ^ b) :
    ⌈Real.logb 2 (n / ε)⌉₊ ≤ ⌈((a + b : ℕ) : ℝ) * Real.logb 2 N⌉₊ := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hx : 0 < n / ε := div_pos hn hε
  have hle : n / ε ≤ (N : ℝ) ^ (a + b) := by
    calc n / ε = n * (1 / ε) := by ring
      _ ≤ (N : ℝ) ^ a * (N : ℝ) ^ b := mul_le_mul hna hεb (by positivity) (by positivity)
      _ = (N : ℝ) ^ (a + b) := (pow_add _ _ _).symm
  apply Nat.ceil_mono
  calc Real.logb 2 (n / ε) ≤ Real.logb 2 ((N : ℝ) ^ (a + b)) :=
        Real.logb_le_logb_of_le (by norm_num) hx hle
    _ = ((a + b : ℕ) : ℝ) * Real.logb 2 N := by rw [Real.logb_pow]

end FixedPointBits
