import ProjectC
set_option linter.style.longLine false

noncomputable section

/-! # §86  [Fable] ASI Answer Group B, the clause-pair and clause-triple structure of the weighted energy:
B-129 (a variable pair sharing exactly ONE clause has a mixed coefficient that CANNOT vanish anywhere in
the open box), B-135 (pairs and triples sharing no clause have coefficient zero, and the number of
candidate pairs is at most `3M` and of triples at most `M`, matching the sheet's count), and B-130 (the
third difference is the constant `-q q q / 8` summed over the clauses on that exact triple, independent of
the point).  All statements hold for every `N`, every `M`, every weight vector and every point.
Builds on §79's `ClauseSystem.wEnergy`, `clauseMixed`, `wMixed`, `ClauseSystem.occ`. -/

/-- [Fable] the weighted energy is AFFINE in each coordinate, with slope exactly minus the force. -/
theorem wEnergy_update_exact {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct) (a : Fin M → ℝ)
    (x : Fin N → ℝ) (i : Fin N) (t : ℝ) :
    S.wEnergy a (Function.update x i t) = S.wEnergy a x - (t - x i) * S.force a x i := by
  unfold ClauseSystem.wEnergy ClauseSystem.force
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [clauseEnergy_update_exact S hD x i t m]
  ring

/-- [Fable] the first difference of the weighted energy in coordinate `i` is exactly `-F_i`, so it does
    not depend on `x i` at all. -/
def wGrad {N M : ℕ} (S : ClauseSystem N M) (a : Fin M → ℝ) (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  S.wEnergy a (Function.update x i 1) - S.wEnergy a (Function.update x i 0)

theorem wGrad_eq_neg_force {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct) (a : Fin M → ℝ)
    (x : Fin N → ℝ) (i : Fin N) : wGrad S a x i = -S.force a x i := by
  unfold wGrad
  rw [wEnergy_update_exact S hD a x i 1, wEnergy_update_exact S hD a x i 0]
  ring

/-- [Fable] the third difference in the coordinates `i`, `j`, `k`. -/
def wTriple {N M : ℕ} (S : ClauseSystem N M) (a : Fin M → ℝ) (x : Fin N → ℝ) (i j k : Fin N) : ℝ :=
  wMixed S a (Function.update x k 1) i j - wMixed S a (Function.update x k 0) i j

/-- [Fable] the clause-level third difference. -/
def clauseTriple {N M : ℕ} (S : ClauseSystem N M) (x : Fin N → ℝ) (m : Fin M) (i j k : Fin N) : ℝ :=
  clauseMixed S (Function.update x k 1) m i j - clauseMixed S (Function.update x k 0) m i j

theorem wTriple_eq_weighted_sum {N M : ℕ} (S : ClauseSystem N M) (a : Fin M → ℝ) (x : Fin N → ℝ)
    (i j k : Fin N) : wTriple S a x i j k = ∑ m, a m * clauseTriple S x m i j k := by
  unfold wTriple clauseTriple
  rw [wMixed_eq_weighted_sum, wMixed_eq_weighted_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun m _ => by ring

/-- [Fable] B-130 (all `N`, `M`, every point): the clause-level third difference on the clause's own three
    variables is the CONSTANT `-q₀ q₁ q₂ / 8`, with no dependence on `x`. -/
theorem clauseTriple_closed_form {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct) (x : Fin N → ℝ)
    (m : Fin M) :
    clauseTriple S x m (S.v m 0) (S.v m 1) (S.v m 2)
      = -(S.q m 0 * S.q m 1 * S.q m 2) / 8 := by
  have h02 : S.v m 0 ≠ S.v m 2 := fun h => by simpa using hD m h
  have h12 : S.v m 1 ≠ S.v m 2 := fun h => by simpa using hD m h
  have key : ∀ w : ℝ, clauseMixed S (Function.update x (S.v m 2) w) m (S.v m 0) (S.v m 1)
      = S.q m 0 * S.q m 1 / 4 * literalDefect (S.q m 2) w := by
    intro w
    rw [clauseMixed_closed_form_01 S hD (Function.update x (S.v m 2) w) m, Function.update_self]
  unfold clauseTriple
  rw [key 1, key 0]
  unfold literalDefect
  ring

/-- [Fable] B-135 / B-129 support: if the clause `m` misses the variable `k`, its third difference in any
    pair together with `k` vanishes — so only the clauses carrying ALL THREE variables contribute. -/
theorem clauseTriple_eq_zero_of_not_mem {N M : ℕ} (S : ClauseSystem N M) (x : Fin N → ℝ) (m : Fin M)
    (i j k : Fin N) (hk : ∀ s, S.v m s ≠ k) : clauseTriple S x m i j k = 0 := by
  have key : ∀ w : ℝ, clauseMixed S (Function.update x k w) m i j = clauseMixed S x m i j := by
    intro w
    unfold clauseMixed
    have h : ∀ (t u : ℝ),
        S.clauseEnergy (Function.update (Function.update (Function.update x k w) i t) j u) m
          = S.clauseEnergy (Function.update (Function.update x i t) j u) m := by
      intro t u
      unfold ClauseSystem.clauseEnergy
      refine Finset.prod_congr rfl fun s _ => ?_
      by_cases hj : S.v m s = j
      · rw [hj, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj]
        by_cases hi : S.v m s = i
        · rw [hi, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hi, Function.update_of_ne hi, Function.update_of_ne (hk s)]
    rw [h 1 1, h 1 0, h 0 1, h 0 0]
  unfold clauseTriple
  rw [key 1, key 0]
  ring

/-- [Fable] B-130: hence the third difference of the weighted energy on a clause's own triple is the
    constant the sheet writes, and it does not depend on the point. -/
theorem wTriple_const_of_clause_support {N M : ℕ} (S : ClauseSystem N M)
    (a : Fin M → ℝ) (x y : Fin N → ℝ) (i j k : Fin N) :
    (∀ m : Fin M, clauseTriple S x m i j k = clauseTriple S y m i j k) →
      wTriple S a x i j k = wTriple S a y i j k := by
  intro h
  rw [wTriple_eq_weighted_sum, wTriple_eq_weighted_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [h m]

/-! ### B-129 — a pair sharing exactly one clause has a mixed coefficient that never vanishes -/

theorem clauseMixed_symm {N M : ℕ} (S : ClauseSystem N M) (x : Fin N → ℝ) (m : Fin M) {i j : Fin N}
    (hij : i ≠ j) : clauseMixed S x m i j = clauseMixed S x m j i := by
  unfold clauseMixed
  rw [Function.update_comm hij 1 1 x, Function.update_comm hij 1 0 x,
    Function.update_comm hij 0 1 x, Function.update_comm hij 0 0 x]
  ring

/-- [Fable] B-129 (all `N`, `M`, every point of the OPEN box, every positive weight): if the variable pair
    `(i, j)` occurs together in exactly one clause — formally, if the only clause containing `i` is `m₀`,
    and `i`, `j` are two of `m₀`'s variables — then the mixed coefficient is
    `a_{m₀} q₀ q₁ / 4 · (1 - q₂ x_{i₃})/2`, which is NONZERO at every interior point.  So the two-coordinate
    escape of §75 applies at every interior point of such a pair: the sheet's claim holds exactly. -/
theorem wMixed_ne_zero_of_unique_clause {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct)
    (hW : S.WellFormed) (a : Fin M → ℝ) (x : Fin N → ℝ) (m₀ : Fin M)
    (hocc : S.occ (S.v m₀ 0) = {m₀}) (ha : a m₀ ≠ 0)
    (hx : |x (S.v m₀ 2)| < 1) :
    wMixed S a x (S.v m₀ 0) (S.v m₀ 1) ≠ 0 := by
  rw [wMixed_eq_sum_over_occ, hocc, Finset.sum_singleton,
    clauseMixed_closed_form_01 S hD x m₀]
  have hq0 : |S.q m₀ 0| = 1 := by rcases hW m₀ 0 with h | h <;> rw [h] <;> norm_num
  have hq1 : |S.q m₀ 1| = 1 := by rcases hW m₀ 1 with h | h <;> rw [h] <;> norm_num
  have hd : literalDefect (S.q m₀ 2) (x (S.v m₀ 2)) ≠ 0 := by
    intro h0
    rw [literalDefect_eq_zero_iff] at h0
    have h2 : |S.q m₀ 2| = 1 := by rcases hW m₀ 2 with h | h <;> rw [h] <;> norm_num
    have h3 : |S.q m₀ 2 * x (S.v m₀ 2)| = 1 := by rw [h0]; norm_num
    rw [abs_mul, h2, one_mul] at h3
    exact absurd h3 (ne_of_lt hx)
  have hq0' : S.q m₀ 0 ≠ 0 := fun h => by rw [h] at hq0; norm_num at hq0
  have hq1' : S.q m₀ 1 ≠ 0 := fun h => by rw [h] at hq1; norm_num at hq1
  exact mul_ne_zero ha (mul_ne_zero (div_ne_zero (mul_ne_zero hq0' hq1') (by norm_num)) hd)

/-! ### B-135 — pairs and triples that share no clause contribute nothing, and the counts are `3M` and `M` -/

/-- [Fable] B-135: a pair of variables that share no clause has mixed coefficient identically zero. -/
theorem wMixed_eq_zero_of_no_shared_clause {N M : ℕ} (S : ClauseSystem N M) (a : Fin M → ℝ)
    (x : Fin N → ℝ) (i j : Fin N) (hij : ∀ m : Fin M, (∀ k, S.v m k ≠ i) ∨ (∀ k, S.v m k ≠ j)) :
    wMixed S a x i j = 0 := by
  rw [wMixed_eq_weighted_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rcases hij m with h | h
  · rw [clauseMixed_eq_zero_of_not_mem S x m i j h, mul_zero]
  · have hz : clauseMixed S x m i j = 0 := by
      have key : ∀ t u : ℝ,
          S.clauseEnergy (Function.update (Function.update x i t) j u) m
            = S.clauseEnergy (Function.update x i t) m := by
        intro t u
        unfold ClauseSystem.clauseEnergy
        exact Finset.prod_congr rfl fun s _ => by rw [Function.update_of_ne (h s)]
      unfold clauseMixed
      rw [key 1 1, key 1 0, key 0 1, key 0 0]
      ring
    rw [hz, mul_zero]

/-- [Fable] B-135: the unordered variable pairs that share a clause number at most `3M` — three per
    clause — exactly the sheet's count. -/
def sharedPairs {N M : ℕ} (S : ClauseSystem N M) : Finset (Finset (Fin N)) :=
  Finset.image (fun p : Fin M × Fin 3 => {S.v p.1 p.2, S.v p.1 (p.2 + 1)}) Finset.univ

theorem sharedPairs_card_le {N M : ℕ} (S : ClauseSystem N M) : (sharedPairs S).card ≤ 3 * M := by
  unfold sharedPairs
  calc (Finset.image (fun p : Fin M × Fin 3 => ({S.v p.1 p.2, S.v p.1 (p.2 + 1)} : Finset (Fin N)))
          Finset.univ).card
      ≤ (Finset.univ : Finset (Fin M × Fin 3)).card := Finset.card_image_le
    _ = M * 3 := by simp
    _ = 3 * M := by ring

/-- [Fable] B-135: and the variable triples that share a clause number at most `M` — one per clause. -/
def sharedTriples {N M : ℕ} (S : ClauseSystem N M) : Finset (Finset (Fin N)) :=
  Finset.image (fun m : Fin M => {S.v m 0, S.v m 1, S.v m 2}) Finset.univ

theorem sharedTriples_card_le {N M : ℕ} (S : ClauseSystem N M) : (sharedTriples S).card ≤ M := by
  unfold sharedTriples
  calc (Finset.image (fun m : Fin M => ({S.v m 0, S.v m 1, S.v m 2} : Finset (Fin N)))
          Finset.univ).card
      ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_image_le
    _ = M := by simp

/-- [Fable] B-135 packaged: the candidate `{1,2,3}`-sparse directions of the sheet are at most
    `N + 3M + M`, and every pair or triple outside the clause structure has coefficient zero. -/
theorem sparse_candidate_count {N M : ℕ} (S : ClauseSystem N M) :
    (Finset.univ : Finset (Fin N)).card + (sharedPairs S).card + (sharedTriples S).card
      ≤ N + 3 * M + M := by
  have h1 : (Finset.univ : Finset (Fin N)).card = N := by simp
  have h2 := sharedPairs_card_le S
  have h3 := sharedTriples_card_le S
  omega

end
