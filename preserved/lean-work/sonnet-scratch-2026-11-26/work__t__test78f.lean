import PCBase
open Real

/-- [Sonnet] pin coordinate `i` to the endpoint of no larger energy (the single conditional-expectation step). -/
noncomputable def bsetPin {N M : ℕ} (S : ClauseSystem N M) (x : Fin N → ℝ) (i : Fin N) : Fin N → ℝ :=
  Function.update x i
    (if S.totalEnergy (Function.update x i 1) ≤ S.totalEnergy (Function.update x i (-1)) then 1 else -1)

/-- [Sonnet] the explicit decoder: pin every coordinate in turn (the method of conditional expectations). -/
noncomputable def bsetDecode {N M : ℕ} (S : ClauseSystem N M) (x : Fin N → ℝ) : Fin N → ℝ :=
  (List.finRange N).foldl (bsetPin S) x

/-- [Sonnet] B-013/B-016 (one pinning step, all `N`, `M`; distinct variables, `x` in the box): the pinned point is in
    the box, its pinned coordinate is `±1`, every other coordinate is unchanged, and the energy does not increase. -/
theorem bset_pin_step {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct) {x : Fin N → ℝ}
    (hx : ∀ j, InBox (x j)) (i : Fin N) :
    (∀ j, InBox (bsetPin S x i j)) ∧ (bsetPin S x i i = 1 ∨ bsetPin S x i i = -1) ∧
    (∀ j, j ≠ i → bsetPin S x i j = x j) ∧ S.totalEnergy (bsetPin S x i) ≤ S.totalEnergy x := by
  have hc := bset_pin_convex_combination S hD x i
  obtain ⟨h1, h2⟩ := hx i
  have hp : 0 ≤ (1 + x i) / 2 := by linarith
  have hq : 0 ≤ (1 - x i) / 2 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    unfold bsetPin
    by_cases hj : j = i
    · subst hj; rw [Function.update_self]; split_ifs <;> constructor <;> norm_num
    · rw [Function.update_of_ne hj]; exact hx j
  · unfold bsetPin; rw [Function.update_self]; split_ifs <;> simp
  · intro j hj; unfold bsetPin; rw [Function.update_of_ne hj]
  · unfold bsetPin
    split_ifs with h
    · nlinarith [mul_nonneg hq (sub_nonneg.2 h)]
    · push_neg at h
      nlinarith [mul_nonneg hp (sub_nonneg.2 h.le)]

/-- [Sonnet] the decoder over any duplicate-free list of coordinates. -/
theorem bset_decode_list {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct) :
    ∀ (l : List (Fin N)), l.Nodup → ∀ x : Fin N → ℝ, (∀ j, InBox (x j)) →
      (∀ j, InBox (l.foldl (bsetPin S) x j)) ∧ S.totalEnergy (l.foldl (bsetPin S) x) ≤ S.totalEnergy x ∧
      (∀ j ∈ l, l.foldl (bsetPin S) x j = 1 ∨ l.foldl (bsetPin S) x j = -1) ∧
      (∀ j, j ∉ l → l.foldl (bsetPin S) x j = x j) := by
  intro l
  induction l with
  | nil => intro _ x hx; exact ⟨hx, le_refl _, fun j hj => absurd hj (by simp), fun j _ => rfl⟩
  | cons a l ih =>
    intro hnd x hx
    rw [List.nodup_cons] at hnd
    obtain ⟨ha, hl⟩ := hnd
    obtain ⟨b1, b2, b3, b4⟩ := bset_pin_step S hD hx a
    obtain ⟨c1, c2, c3, c4⟩ := ih hl (bsetPin S x a) b1
    simp only [List.foldl_cons]
    refine ⟨c1, c2.trans b4, ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.1 hj with rfl | hj'
      · rw [c4 j ha]; exact b2
      · exact c3 j hj'
    · intro j hj
      have hja : j ≠ a := fun e => hj (e ▸ List.mem_cons_self)
      have hjl : j ∉ l := fun e => hj (List.mem_cons_of_mem _ e)
      rw [c4 j hjl, b3 j hja]

/-- [Sonnet] B-013/B-016/B-017/B-018/B-031 — THE DECODER IS CORRECT (all `N`, `M`; distinct variables, polarities `±1`):
    from ANY box point of energy `< 1`, the explicit method of conditional expectations `bsetDecode` returns a Boolean
    vertex satisfying EVERY clause. -/
theorem bset_decode_correct {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct) (hW : S.WellFormed)
    {x : Fin N → ℝ} (hx : ∀ j, InBox (x j)) (hE : S.totalEnergy x < 1) :
    IsBoolVertex (bsetDecode S x) ∧ S.totalEnergy (bsetDecode S x) ≤ S.totalEnergy x ∧
      ∀ m, S.ClauseSat (bsetDecode S x) m := by
  classical
  obtain ⟨c1, c2, c3, -⟩ := bset_decode_list S hD (List.finRange N) (List.nodup_finRange N) x hx
  have hy : IsBoolVertex (bsetDecode S x) := fun j => c3 j (List.mem_finRange j)
  have hcount := claim035_vertex_energy_counts_violated_clauses S hW hy
  have hlt : ((Finset.univ.filter fun m => ¬ S.ClauseSat (bsetDecode S x) m).card : ℝ) < 1 := by
    rw [← hcount]; exact lt_of_le_of_lt c2 hE
  have h0 : (Finset.univ.filter fun m => ¬ S.ClauseSat (bsetDecode S x) m).card = 0 := by
    have : (Finset.univ.filter fun m => ¬ S.ClauseSat (bsetDecode S x) m).card < 1 := by exact_mod_cast hlt
    omega
  refine ⟨hy, c2, fun m => ?_⟩
  by_contra hm
  have : m ∈ Finset.univ.filter fun m => ¬ S.ClauseSat (bsetDecode S x) m := by simp [hm]
  exact absurd (Finset.card_eq_zero.1 h0 ▸ this) (by simp)

/-- [Sonnet] Q-h (answer): PLAIN SIGN ROUNDING IS NOT A DECODER at the energy-`< 1` threshold.  One clause on three
    distinct variables, `x = (−1/2, −1/2, −1/2)` has energy `27/64 < 1`, but rounding each coordinate by its sign gives a
    vertex that violates the clause.  (The conditional-expectation decoder `bsetDecode` is the correct one.) -/
theorem bset_sign_rounding_fails :
    ∃ (S : ClauseSystem 3 1) (x : Fin 3 → ℝ), S.Distinct ∧ S.WellFormed ∧ (∀ i, InBox (x i)) ∧
      S.totalEnergy x < 1 ∧ ¬ S.ClauseSat (fun i => if 0 ≤ x i then 1 else -1) 0 := by
  refine ⟨⟨fun _ k => k, fun _ _ => 1⟩, fun _ => -1 / 2, ?_, ?_, ?_, ?_, ?_⟩
  · intro m a b h; exact h
  · intro m k; left; rfl
  · intro i; constructor <;> norm_num
  · unfold ClauseSystem.totalEnergy ClauseSystem.clauseEnergy
    simp only [Finset.univ_unique, Finset.sum_singleton, Fin.prod_univ_three, literalDefect]
    norm_num
  · unfold ClauseSystem.ClauseSat
    rintro ⟨k, hk⟩
    simp at hk
    norm_num at hk
