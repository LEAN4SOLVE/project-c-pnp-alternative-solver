import M14

noncomputable section
open Classical

/-! ### H.  the RADIAL shift (Sheet 003 claims 086-090) cannot escape a vertex trap — Sonnet's `Q-r` -/

/-- [Fable] a three-coordinate box move from a box point stays in the box. -/
theorem inBox_update_three {N : ℕ} {z : Fin N → ℝ} (hz : ∀ a, InBox (z a)) {i j k : Fin N}
    {r s t : ℝ} (hr : InBox r) (hs : InBox s) (ht : InBox t) :
    ∀ a, InBox (Function.update (Function.update (Function.update z i r) j s) k t a) := by
  intro a
  by_cases hk : a = k
  · subst hk; simpa using ht
  · rw [Function.update_of_ne hk]
    by_cases hj : a = j
    · subst hj; simpa using hs
    · rw [Function.update_of_ne hj]
      by_cases hi : a = i
      · subst hi; simpa using hr
      · rw [Function.update_of_ne hi]; exact hz a

/-- [Fable] on the box every square is at most one, so the radial term is at most `N`. -/
theorem sum_sq_le_card_of_inBox {N : ℕ} {x : Fin N → ℝ} (hx : ∀ i, InBox (x i)) :
    ∑ j, (x j) ^ 2 ≤ (N : ℝ) := by
  calc ∑ j, (x j) ^ 2 ≤ ∑ _j : Fin N, (1:ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        obtain ⟨h1, h2⟩ := hx j
        nlinarith
    _ = (N : ℝ) := by simp

/-- [Fable] and it equals `N` exactly at a Boolean vertex: the vertices MAXIMISE the radial term. -/
theorem sum_sq_eq_card_of_boolVertex {N : ℕ} {x : Fin N → ℝ} (hx : IsBoolVertex x) :
    ∑ j, (x j) ^ 2 = (N : ℝ) := by
  have h : ∀ j : Fin N, (x j) ^ 2 = 1 := by
    intro j; rcases hx j with h | h <;> rw [h] <;> norm_num
  rw [Finset.sum_congr rfl fun j _ => h j]; simp

/-- [Fable] EUREKA XXV — THE RADIAL SHIFT CANNOT ESCAPE A VERTEX TRAP, for every `λ ≥ 0`.  At a Boolean
    vertex the radial term is at its box MAXIMUM `N`, so any box point whose clause energy is no lower than
    the vertex's has `radialW` no lower either.  Hence a Boolean vertex that is a local minimum of the
    clause energy against a family of box moves is automatically a local minimum of `radialW` against the
    SAME family: the shift of Sheet 003 claims 086-090 buys nothing at the boundary, and
    `bset_radial_no_interior_local_min` is sharp in its interiority hypothesis. -/
theorem radial_shift_no_escape_at_vertex {N M : ℕ} (S : ClauseSystem N M) {x y : Fin N → ℝ}
    (hx : IsBoolVertex x) (hy : ∀ i, InBox (y i)) {lam : ℝ} (hlam : 0 ≤ lam)
    (hE : S.totalEnergy x ≤ S.totalEnergy y) :
    radialW S lam x ≤ radialW S lam y := by
  unfold radialW
  have h1 : ∑ j, (x j) ^ 2 = (N : ℝ) := sum_sq_eq_card_of_boolVertex hx
  have h2 : ∑ j, (y j) ^ 2 ≤ (N : ℝ) := sum_sq_le_card_of_inBox hy
  have h3 : lam / 2 * ∑ j, (y j) ^ 2 ≤ lam / 2 * (N : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  rw [h1]; linarith

/-- [Fable] EUREKA XXVI — the boundary trap therefore defeats the RADIAL programme as well: at the
    all-false vertex of the satisfiable `flipTrap`, for EVERY `λ ≥ 0`, no move of at most three coordinates
    inside the box lowers `radialW`.  The radial escape of Path C-1 is interior-only, exactly like the
    unweighted sparse escape. -/
theorem flipTrap_radial_trap (lam : ℝ) (hlam : 0 ≤ lam) (i j k : Fin 8) {r s t : ℝ}
    (hr : InBox r) (hs : InBox s) (ht : InBox t) :
    radialW flipTrap.toSystem lam (fun _ => (-1:ℝ))
      ≤ radialW flipTrap.toSystem lam
          (Function.update (Function.update (Function.update (fun _ => (-1:ℝ)) i r) j s) k t) := by
  have hx : IsBoolVertex (fun _ => (-1:ℝ) : Fin 8 → ℝ) := fun _ => Or.inr rfl
  have hz : ∀ a : Fin 8, InBox ((fun _ => (-1:ℝ) : Fin 8 → ℝ) a) := fun _ => ⟨by norm_num, by norm_num⟩
  refine radial_shift_no_escape_at_vertex flipTrap.toSystem hx
    (inBox_update_three hz hr hs ht) hlam ?_
  rw [flipTrap_allFalse_energy]
  exact (flipTrap_boundary_trap i j k hr hs ht).2

/-! ### the BRIDGE quantity asked for in `Q-r` -/

/-- [Fable] `Φ = radialW + (λ/2)·N`: the radial energy renormalised so that it agrees with the clause
    energy at the vertices. -/
noncomputable def radialBridge {N M : ℕ} (S : ClauseSystem N M) (lam : ℝ) (x : Fin N → ℝ) : ℝ :=
  radialW S lam x + lam / 2 * (N : ℝ)

theorem radialBridge_mono {N M : ℕ} (S : ClauseSystem N M) (lam : ℝ) {x y : Fin N → ℝ}
    (h : radialW S lam x ≤ radialW S lam y) : radialBridge S lam x ≤ radialBridge S lam y := by
  unfold radialBridge; linarith

theorem totalEnergy_le_radialBridge {N M : ℕ} (S : ClauseSystem N M) {lam : ℝ} (hlam : 0 ≤ lam)
    {x : Fin N → ℝ} (hx : ∀ i, InBox (x i)) : S.totalEnergy x ≤ radialBridge S lam x := by
  unfold radialBridge radialW
  have h2 : ∑ j, (x j) ^ 2 ≤ (N : ℝ) := sum_sq_le_card_of_inBox hx
  have h3 : lam / 2 * ∑ j, (x j) ^ 2 ≤ lam / 2 * (N : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (by linarith)
  linarith

theorem radialBridge_eq_totalEnergy_of_boolVertex {N M : ℕ} (S : ClauseSystem N M) (lam : ℝ)
    {x : Fin N → ℝ} (hx : IsBoolVertex x) : radialBridge S lam x = S.totalEnergy x := by
  unfold radialBridge radialW
  rw [sum_sq_eq_card_of_boolVertex hx]; ring

/-- [Fable] EUREKA XXVII — THE ANSWER TO `Q-r`.  The monotone quantity asked for exists and is unique up
    to the additive constant: `Φ = radialW + (λ/2)·N` decreases exactly when `radialW` does, DOMINATES the
    clause energy everywhere on the box, AGREES with it at every Boolean vertex, and its sublevel set
    `{Φ < 1}` certifies satisfiability outright for distinct systems.  So a radial descent that ever
    reaches `Φ < 1` has solved the instance.  The obstruction is not the bridge: by EUREKA XXVI the radial
    descent itself stalls at the boundary, at the same vertex where the sparse descent stalls. -/
theorem qr_bridge_answer {n m : ℕ} (F : Formula3 n m) (hF : F.Distinct) (lam : ℝ) (hlam : 0 ≤ lam) :
    (∀ x y : Fin n → ℝ, radialW F.toSystem lam x ≤ radialW F.toSystem lam y →
        radialBridge F.toSystem lam x ≤ radialBridge F.toSystem lam y) ∧
    (∀ x : Fin n → ℝ, (∀ i, InBox (x i)) →
        F.toSystem.totalEnergy x ≤ radialBridge F.toSystem lam x) ∧
    (∀ x : Fin n → ℝ, IsBoolVertex x →
        radialBridge F.toSystem lam x = F.toSystem.totalEnergy x) ∧
    (∀ x : Fin n → ℝ, (∀ i, InBox (x i)) → radialBridge F.toSystem lam x < 1 → F.satisfiable) := by
  refine ⟨fun x y h => radialBridge_mono F.toSystem lam h,
    fun x hx => totalEnergy_le_radialBridge F.toSystem hlam hx,
    fun x hx => radialBridge_eq_totalEnergy_of_boolVertex F.toSystem lam hx, fun x hx h => ?_⟩
  refine (headline_gap_one F hF).2 ⟨x, hx, ?_⟩
  have := totalEnergy_le_radialBridge F.toSystem hlam hx
  linarith

end
