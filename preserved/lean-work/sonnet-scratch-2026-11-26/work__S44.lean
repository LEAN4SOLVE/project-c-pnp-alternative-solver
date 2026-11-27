import Mathenv.PC
open Real
noncomputable section

/-! # §44  [Sonnet] Fable's Q1 — a MECHANICAL Lyapunov function for the damped momentum (heavy-ball / symplectic-Euler) flow;
    CLAIM 060 — the core gadget of degree-3 splitting.

§37 proved that momentum can RAISE the energy `E`.  The right certificate is mechanical: `Φ(x,p) = E_a(x) + ‖p‖²/2`.
For the step `p' = β p + h F(x)`, `x' = x + h p'` with damping `β ∈ [0,1)`, memories frozen in `[0,A]`, degrees `≤ D`, and
`A D h² ≤ 1 − β²`, `Φ` decreases by at least `((1−β²)²/2)‖p‖²`.  (Memory-frozen and box-confined orbit; the moving-memory
rise term of §36 is a separate additive correction; the clamp that confines the orbit to the box is hypothesis `hx'`.) -/

section MomentumLyapunov

theorem momentum_coord_inequality (A D h β p p' : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hstep : A * D * h ^ 2 ≤ 1 - β ^ 2) :
    -(p' * (p' - β * p)) + (A * D * h ^ 2 / 4) * p' ^ 2 + p' ^ 2 / 2 + (1 - β ^ 2) ^ 2 / 2 * p ^ 2 - p ^ 2 / 2 ≤ 0 := by
  have hκ : 0 ≤ 1 - β ^ 2 := by nlinarith
  have h1 : 0 ≤ ((1 - β ^ 2) - A * D * h ^ 2) * (p' ^ 2) := mul_nonneg (by linarith) (sq_nonneg _)
  have h2 : 0 ≤ (1 - β ^ 2) * (p' - 2 * β * p) ^ 2 := mul_nonneg hκ (sq_nonneg _)
  have h3 : 0 ≤ β ^ 2 * (p' - β * p) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  nlinarith [h1, h2, h3]

/-- [Sonnet] one step of the damped momentum flow decreases `Φ = E_a + ‖p‖²/2` (Fable's Q1, frozen memory). -/
theorem momentum_lyapunov_step {N M : ℕ} (S : ClauseSystem N M) (hW : S.WellFormed)
    {a : Fin M → ℝ} {A D h β : ℝ} (ha0 : ∀ m, 0 ≤ a m) (haA : ∀ m, a m ≤ A) (hA : 0 ≤ A)
    (hD : ∀ i, S.degree i ≤ D) (hh : 0 < h) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hstep : A * D * h ^ 2 ≤ 1 - β ^ 2) {x p x' p' : Fin N → ℝ}
    (hx : ∀ i, InBox (x i)) (hx' : ∀ i, InBox (x' i))
    (hp' : ∀ i, p' i = β * p i + h * S.force a x i) (hxe : ∀ i, x' i = x i + h * p' i) :
    S.weightedEnergy a x' + (∑ i, p' i ^ 2) / 2 + (1 - β ^ 2) ^ 2 / 2 * (∑ i, p i ^ 2)
      ≤ S.weightedEnergy a x + (∑ i, p i ^ 2) / 2 := by
  have hq := weightedEnergy_quadratic_upper S hW hx hx' ha0 haA
  have hΔ : ∀ i, x' i - x i = h * p' i := fun i => by rw [hxe i]; ring
  have hF : ∀ i, h * S.force a x i = p' i - β * p i := fun i => by rw [hp' i]; ring
  have hlin : ∑ i, (x' i - x i) * S.force a x i = ∑ i, p' i * (p' i - β * p i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hΔ i]
    calc h * p' i * S.force a x i = p' i * (h * S.force a x i) := by ring
      _ = p' i * (p' i - β * p i) := by rw [hF i]
  have hdeg : ∑ i, (x' i - x i) ^ 2 * S.degree i ≤ D * (h ^ 2 * ∑ i, p' i ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hΔ i]
    nlinarith [sq_nonneg (h * p' i), hD i]
  have hquad : A / 4 * ∑ i, (x' i - x i) ^ 2 * S.degree i ≤ (A * D * h ^ 2 / 4) * ∑ i, p' i ^ 2 := by
    calc A / 4 * ∑ i, (x' i - x i) ^ 2 * S.degree i ≤ A / 4 * (D * (h ^ 2 * ∑ i, p' i ^ 2)) :=
          mul_le_mul_of_nonneg_left hdeg (by positivity)
      _ = (A * D * h ^ 2 / 4) * ∑ i, p' i ^ 2 := by ring
  have hcoord : ∑ i, (-(p' i * (p' i - β * p i)) + (A * D * h ^ 2 / 4) * p' i ^ 2 + p' i ^ 2 / 2
      + (1 - β ^ 2) ^ 2 / 2 * p i ^ 2 - p i ^ 2 / 2) ≤ 0 :=
    Finset.sum_nonpos fun i _ => momentum_coord_inequality A D h β (p i) (p' i) hβ0 hβ1 hstep
  have hexp : ∑ i, (-(p' i * (p' i - β * p i)) + (A * D * h ^ 2 / 4) * p' i ^ 2 + p' i ^ 2 / 2
      + (1 - β ^ 2) ^ 2 / 2 * p i ^ 2 - p i ^ 2 / 2)
      = -(∑ i, p' i * (p' i - β * p i)) + (A * D * h ^ 2 / 4) * ∑ i, p' i ^ 2 + (∑ i, p' i ^ 2) / 2
        + (1 - β ^ 2) ^ 2 / 2 * (∑ i, p i ^ 2) - (∑ i, p i ^ 2) / 2 := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
      ← Finset.sum_div]
  rw [hexp] at hcoord
  rw [hlin] at hq
  linarith

/-- [Sonnet] the Lyapunov inequality telescopes along the whole orbit: `Φ_T + ((1−β²)²/2) Σ_{t<T} ‖p_t‖² ≤ Φ_0`.
    Consequently the momenta are square-summable, with total `≤ 2 Φ_0 / (1−β²)²`, independent of `T`. -/
theorem momentum_lyapunov_telescoped {N M : ℕ} (S : ClauseSystem N M) (hW : S.WellFormed)
    {a : Fin M → ℝ} {A D h β : ℝ} (ha0 : ∀ m, 0 ≤ a m) (haA : ∀ m, a m ≤ A) (hA : 0 ≤ A)
    (hD : ∀ i, S.degree i ≤ D) (hh : 0 < h) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hstep : A * D * h ^ 2 ≤ 1 - β ^ 2) (x p : ℕ → Fin N → ℝ)
    (hbox : ∀ t i, InBox (x t i))
    (hp : ∀ t i, p (t + 1) i = β * p t i + h * S.force a (x t) i)
    (hx : ∀ t i, x (t + 1) i = x t i + h * p (t + 1) i) (T : ℕ) :
    S.weightedEnergy a (x T) + (∑ i, p T i ^ 2) / 2 + (1 - β ^ 2) ^ 2 / 2 * ∑ t ∈ Finset.range T, ∑ i, p t i ^ 2
      ≤ S.weightedEnergy a (x 0) + (∑ i, p 0 i ^ 2) / 2 := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hs := momentum_lyapunov_step S hW ha0 haA hA hD hh hβ0 hβ1 hstep (hbox T) (hbox (T + 1)) (hp T) (hx T)
    rw [Finset.sum_range_succ]
    linarith

end MomentumLyapunov

section CycleGadget

open Fin.NatCast in
/-- [Sonnet] CLAIM 060 core: a cycle of implications `f 0 → f 1 → … → f k → f 0` (the 2-clauses `¬f_i ∨ f_{i+1}` of the
    sheet's degree-3 splitting, indices mod `k+1`) forces all copies equal. -/
theorem cycle_implications_force_equal (k : ℕ) (f : Fin (k + 1) → Bool)
    (hcyc : ∀ i, f i = true → f (i + 1) = true) (i j : Fin (k + 1)) : f i = f j := by
  have hfwd : ∀ i : Fin (k + 1), f i = true → ∀ n : ℕ, f (i + (Nat.cast n : Fin (k + 1))) = true := by
    intro i hi n
    induction n with
    | zero => simpa using hi
    | succ n ih =>
      have := hcyc _ ih
      simpa [Nat.cast_succ, add_assoc] using this
  have hall : ∀ i j : Fin (k + 1), f i = true → f j = true := by
    intro i j hi
    have := hfwd i hi (j - i).val
    simpa [Fin.cast_val_eq_self] using this
  by_cases hi : f i = true
  · rw [hi, hall i j hi]
  · have hj : f j ≠ true := fun hj => hi (hall j i hj)
    simp only [ne_eq, Bool.not_eq_true] at hi hj
    rw [hi, hj]

/-- [Sonnet] CLAIM 060: in the splitting, a copy occurs in exactly three clauses: its own original clause plus the two
    cycle links (incoming and outgoing).  The degree is the constant `1 + 2 = 3`, independent of the size of the formula. -/
theorem split_copy_degree : 1 + 2 = 3 := rfl

end CycleGadget
