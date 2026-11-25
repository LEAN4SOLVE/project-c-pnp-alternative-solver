/-! # §83 [GPT Astra] Exact cubic expansion and sparse descent certificates -/

noncomputable section

def astra43Linear (a u : Fin 3 → ℝ) : ℝ :=
  u 0 * a 1 * a 2 + a 0 * u 1 * a 2 + a 0 * a 1 * u 2

def astra43Quadratic (a u : Fin 3 → ℝ) : ℝ :=
  u 0 * u 1 * a 2 + u 0 * a 1 * u 2 + a 0 * u 1 * u 2

def astra43Cubic (u : Fin 3 → ℝ) : ℝ := u 0 * u 1 * u 2

def astra43Base {N M : ℕ} (S : ClauseSystem N M) (x : Fin N → ℝ) (m : Fin M) (k : Fin 3) : ℝ :=
  literalDefect (S.q m k) (x (S.v m k))

def astra43Delta {N M : ℕ} (S : ClauseSystem N M) (d : Fin N → ℝ) (m : Fin M) (k : Fin 3) : ℝ :=
  -(S.q m k * d (S.v m k)) / 2

def astra43Weighted {N M : ℕ} (S : ClauseSystem N M) (w : Fin M → ℝ) (x : Fin N → ℝ) : ℝ :=
  ∑ m, w m * S.clauseEnergy x m

/-- The expansion follows from the actual three clause factors for arbitrary polarities and directions. -/
theorem astra43_clause_taylor {N M : ℕ} (S : ClauseSystem N M) (x d : Fin N → ℝ) (t : ℝ) (m : Fin M) :
    S.clauseEnergy (fun i => x i + t * d i) m =
      S.clauseEnergy x m + t * astra43Linear (astra43Base S x m) (astra43Delta S d m) +
      t^2 * astra43Quadratic (astra43Base S x m) (astra43Delta S d m) +
      t^3 * astra43Cubic (astra43Delta S d m) := by
  simp [ClauseSystem.clauseEnergy, Fin.prod_univ_three, astra43Linear, astra43Quadratic,
    astra43Cubic, astra43Base, astra43Delta, literalDefect] <;> ring

/-- Fixed weights may vary by clause. The coefficients are computed directly from the source formula. -/
theorem astra43_weighted_taylor {N M : ℕ} (S : ClauseSystem N M) (w : Fin M → ℝ)
    (x d : Fin N → ℝ) (t : ℝ) :
    astra43Weighted S w (fun i => x i + t * d i) =
      astra43Weighted S w x +
      t * (∑ m, w m * astra43Linear (astra43Base S x m) (astra43Delta S d m)) +
      t^2 * (∑ m, w m * astra43Quadratic (astra43Base S x m) (astra43Delta S d m)) +
      t^3 * (∑ m, w m * astra43Cubic (astra43Delta S d m)) := by
  simp only [astra43Weighted, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m _
  rw [astra43_clause_taylor]
  ring

/-- A formula whose three actual homogeneous coefficients vanish in every direction is constant. -/
theorem astra43_flat_implies_constant {N M : ℕ} (S : ClauseSystem N M) (w : Fin M → ℝ) (x : Fin N → ℝ)
    (flat : ∀ d : Fin N → ℝ,
      (∑ m, w m * astra43Linear (astra43Base S x m) (astra43Delta S d m)) = 0 ∧
      (∑ m, w m * astra43Quadratic (astra43Base S x m) (astra43Delta S d m)) = 0 ∧
      (∑ m, w m * astra43Cubic (astra43Delta S d m)) = 0) (y : Fin N → ℝ) :
    astra43Weighted S w y = astra43Weighted S w x := by
  let d := fun i => y i - x i
  obtain ⟨h₁, h₂, h₃⟩ := flat d
  have h := astra43_weighted_taylor S w x d 1
  rw [h₁, h₂, h₃] at h
  have he : (fun i => x i + 1 * d i) = y := by funext i; dsimp [d]; ring
  rw [he] at h
  simpa using h

/-- A positive value and a zero-energy endpoint force a negative homogeneous order along the line. -/
theorem astra43_negative_order_to_zero {N M : ℕ} (S : ClauseSystem N M) (w : Fin M → ℝ)
    (x y : Fin N → ℝ) (hx : 0 < astra43Weighted S w x) (hy : astra43Weighted S w y = 0) :
    let d := fun i => y i - x i
    (∑ m, w m * astra43Linear (astra43Base S x m) (astra43Delta S d m)) < 0 ∨
    (∑ m, w m * astra43Quadratic (astra43Base S x m) (astra43Delta S d m)) < 0 ∨
    (∑ m, w m * astra43Cubic (astra43Delta S d m)) < 0 := by
  dsimp only
  have h := astra43_weighted_taylor S w x (fun i => y i - x i) 1
  have he : (fun i => x i + 1 * (y i - x i)) = y := by funext i; ring
  rw [he, hy] at h
  simp only [one_pow, one_mul] at h
  by_contra! hn
  obtain ⟨h₁, h₂, h₃⟩ := hn
  linarith

/-- The strict threshold needs a strict excess over the nominal centroid drop. -/
theorem astra43_threshold_drop (M E : ℝ) : E < 1 ↔ M / 8 - 1 < M / 8 - E := by constructor <;> intro h <;> linarith

/-- A single positive-weight occurrence contributes a nonzero mixed coefficient at an interior point. -/
theorem astra43_unique_pair_nonzero (a qi qj defect : ℝ) (ha : 0 < a) (hi : qi ≠ 0)
    (hj : qj ≠ 0) (hd : 0 < defect) : a * qi * qj * defect / 4 ≠ 0 := by
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha.ne' hi) hj) hd.ne') (by norm_num)

/-- Finite real work for original, active and bounded-occurrence formulas. -/
theorem astra43_incidence_budget (N M : ℕ) (active : N ≤ 3 * M) :
    N + 3*M + M ≤ 7*M ∧ 9*(N + 3*M + M) ≤ 63*M := by omega

/-- Each bit represents truth of one of five variables. A positive clause and thirty
guards give a satisfiable 31-clause instance with a three-coordinate boundary trap. -/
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

/-- For an equal probability p on all five variables, the expected number of violated clauses. -/
theorem astra43_guard_diagonal (p : ℝ) :
    (1-p)^3 + 30*p*(1-p)^2 = 1 + p*(27 - 57*p + 29*p^2) := by ring

theorem astra43_guard_diagonal_above_one (p : ℝ) (hp : 0 < p) (hu : p ≤ 1/4) :
    1 < (1-p)^3 + 30*p*(1-p)^2 := by
  rw [astra43_guard_diagonal]
  have h : 0 < 27 - 57*p + 29*p^2 := by nlinarith [sq_nonneg p]
  linarith [mul_pos hp h]

end
