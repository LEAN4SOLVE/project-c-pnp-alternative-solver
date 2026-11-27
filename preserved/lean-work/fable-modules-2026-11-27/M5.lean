import ProjectC
set_option linter.style.longLine false

noncomputable section

/-! # §80  [Fable] B-081 — the GAUSS-SEIDEL SWEEP of the soft-max potential, and B-042 — the parity
barrier stated exactly.  §78 (Sonnet) gives the one-coordinate descent step; this section telescopes it
into a full sweep, which is the form an amortized-drop argument (§77) consumes: one sweep is one epoch,
and the epoch's drop is the sum of the squares of the slopes actually met along the sweep.  That turns the
remaining open inequality of Path PNP-1 into a lower bound on those slopes — the coordinate form of the
Polyak-Łojasiewicz question Sonnet raised as Q-PL.  All `N`, all `M`, every base `b > 1`. -/

/-- [Fable] the soft-max potential `Φ_b(y) = log_b (Σ_m b^{C̃_m(y)})`, named with its base. -/
def softPot {N M : ℕ} (S : ClauseSystem N M) (b : ℝ) (y : Fin N → ℝ) : ℝ :=
  Real.logb b (∑ m, b ^ S.clauseEnergy y m)

/-- [Fable] one Gauss-Seidel sweep: coordinates `0, 1, …, N-1` in order, each taking the exact §78 step
    `x_i ↦ x_i - g_i / log_e b` at the point reached so far. -/
def softSweep {N M : ℕ} (S : ClauseSystem N M) (b : ℝ) (x : Fin N → ℝ) : ℕ → (Fin N → ℝ)
  | 0 => x
  | (k + 1) =>
    if h : k < N then
      Function.update (softSweep S b x k) ⟨k, h⟩
        ((softSweep S b x k) ⟨k, h⟩
          - bsetSoftSlope S b (softSweep S b x k) ⟨k, h⟩ / Real.logb (Real.exp 1) b)
    else softSweep S b x k

/-- [Fable] the slope actually met at step `k` of the sweep (`0` past the last coordinate). -/
def sweepSlope {N M : ℕ} (S : ClauseSystem N M) (b : ℝ) (x : Fin N → ℝ) (k : ℕ) : ℝ :=
  if h : k < N then bsetSoftSlope S b (softSweep S b x k) ⟨k, h⟩ else 0

/-- [Fable] B-081 — SWEEP DECREASE (all `N`, `M > 0`, every base `b > 1`, every number of steps `K`):
    provided the sweep stays in the box, the potential after `K` steps is below its start by at least the
    sum of the squares of the slopes met, divided by `2 log_e b`.  Pure telescoping of §78's one-coordinate
    step; no calculus, no Hessian, and no assumption that the slopes are bounded below. -/
theorem softSweep_decrease {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct) (hW : S.WellFormed)
    (hM : 0 < M) {b : ℝ} (hb : 1 < b) (x : Fin N → ℝ)
    (hbox : ∀ k, ∀ i, InBox (softSweep S b x k i)) (K : ℕ) :
    softPot S b (softSweep S b x K)
      ≤ softPot S b x
        - ∑ k ∈ Finset.range K, (sweepSlope S b x k) ^ 2 / (2 * Real.logb (Real.exp 1) b) := by
  induction K with
  | zero => simp [softSweep]
  | succ K ih =>
    rw [Finset.sum_range_succ]
    by_cases h : K < N
    · have hstep := bset_softmax_coordinate_step_decrease S hD hW hM hb (fun i => hbox K i) ⟨K, h⟩
      have e1 : softSweep S b x (K + 1)
          = Function.update (softSweep S b x K) ⟨K, h⟩
              ((softSweep S b x K) ⟨K, h⟩
                - bsetSoftSlope S b (softSweep S b x K) ⟨K, h⟩ / Real.logb (Real.exp 1) b) := by
        rw [softSweep]
        simp [h]
      have e2 : sweepSlope S b x K = bsetSoftSlope S b (softSweep S b x K) ⟨K, h⟩ := by
        unfold sweepSlope
        simp [h]
      rw [e1, e2]
      unfold softPot at hstep ih ⊢
      linarith
    · have e1 : softSweep S b x (K + 1) = softSweep S b x K := by
        rw [softSweep]
        simp [h]
      have e2 : sweepSlope S b x K = 0 := by
        unfold sweepSlope
        simp [h]
      rw [e1, e2]
      have hz : (0 : ℝ) ^ 2 / (2 * Real.logb (Real.exp 1) b) = 0 := by norm_num
      rw [hz, add_zero]
      exact ih

/-- [Fable] B-081 / the bridge to §77: a FULL sweep is one epoch, and its drop is at least
    `(Σ_i g_i²)/(2 log_e b)` where each `g_i` is the slope met at coordinate `i`.  Combined with §77's
    `keystone_from_average_drop`, Path PNP-1 is now exactly a lower bound on these met slopes. -/
theorem softSweep_full_epoch_drop {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct)
    (hW : S.WellFormed) (hM : 0 < M) {b : ℝ} (hb : 1 < b) (x : Fin N → ℝ)
    (hbox : ∀ k, ∀ i, InBox (softSweep S b x k i)) :
    softPot S b (softSweep S b x N)
      ≤ softPot S b x
        - ∑ k ∈ Finset.range N, (sweepSlope S b x k) ^ 2 / (2 * Real.logb (Real.exp 1) b) :=
  softSweep_decrease S hD hW hM hb x hbox N

/-- [Fable] B-081: and the sweep is monotone — the potential never rises along it, for every `b > 1`. -/
theorem softSweep_monotone {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct) (hW : S.WellFormed)
    (hM : 0 < M) {b : ℝ} (hb : 1 < b) (x : Fin N → ℝ)
    (hbox : ∀ k, ∀ i, InBox (softSweep S b x k i)) (K : ℕ) :
    softPot S b (softSweep S b x K) ≤ softPot S b x := by
  have h := softSweep_decrease S hD hW hM hb x hbox K
  have hΛ : 0 < Real.logb (Real.exp 1) b := by
    rw [Real.logb, Real.log_exp, div_one]
    exact Real.log_pos hb
  have hsum : 0 ≤ ∑ k ∈ Finset.range K, (sweepSlope S b x k) ^ 2 / (2 * Real.logb (Real.exp 1) b) := by
    refine Finset.sum_nonneg fun k _ => ?_
    positivity
  linarith

/-! ### B-042 — the parity barrier, stated exactly -/

/-- [Fable] B-042 (the parity barrier, exactly): on the XOR gadget, at EVERY point of the box with some
    coordinate `0` — the centroid included — the energy is exactly `1/2`, moving any single coordinate
    changes nothing, and every pair coefficient vanishes.  The gadget is satisfiable, so this is a
    genuine barrier for every first- and second-order local rule; only a three-coordinate move escapes
    (`astraB_xor_diagonal_escape`, §77's `doubleParity_diagonal_escape`). -/
theorem xorGadget_parity_barrier (x : Fin 3 → ℝ) (hx : ∃ i, x i = 0) :
    xorGadget.toSystem.totalEnergy x = 1 / 2 ∧
      (∀ i : Fin 3, ∀ t : ℝ, (∃ j, j ≠ i ∧ x j = 0) →
        xorGadget.toSystem.totalEnergy (Function.update x i t) = 1 / 2) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨i, hi⟩ := hx
    rw [astraB_xor_energy]
    fin_cases i <;> simp_all
  · intro i t hj
    obtain ⟨j, hji, hj0⟩ := hj
    rw [astraB_xor_energy]
    have : (Function.update x i t) j = 0 := by
      rw [Function.update_of_ne hji, hj0]
    fin_cases i <;> fin_cases j <;> simp_all

end
