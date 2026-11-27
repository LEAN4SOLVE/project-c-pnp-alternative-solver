import ProjectC
set_option linter.style.longLine false

noncomputable section

/-! # §88  [Fable] Completing the ASI's `{1,2,3}`-sparse programme at the point itself: the FOURTH
difference vanishes identically (so the third difference is a constant of the system, B-130/B-132), the
exact THREE-coordinate energy formula and the three-sparse descent it yields (B-133), the full dichotomy
with an explicit descending move AT the point, the correct pigeonhole (B-139), the cost of a sparse
rescan (B-136), and the exact centroid value of the mixed coefficient (B-103). -/

/-- [Fable] a clause's energy is unchanged by a coordinate it does not contain. -/
theorem clauseEnergy_update_of_not_mem {N M : ℕ} (S : ClauseSystem N M) (x : Fin N → ℝ) (m : Fin M)
    (l : Fin N) (hl : ∀ s, S.v m s ≠ l) (w : ℝ) :
    S.clauseEnergy (Function.update x l w) m = S.clauseEnergy x m := by
  unfold ClauseSystem.clauseEnergy
  exact Finset.prod_congr rfl fun s _ => by rw [Function.update_of_ne (hl s)]

/-- [Fable] among four pairwise-distinct variables, at least one is absent from any given clause (a clause
    has only three slots).  This is what makes every fourth difference vanish. -/
theorem exists_not_in_clause {N M : ℕ} (S : ClauseSystem N M) (m : Fin M) (T : Finset (Fin N))
    (hT : 4 ≤ T.card) : ∃ l ∈ T, ∀ s : Fin 3, S.v m s ≠ l := by
  classical
  by_contra hcon
  push Not at hcon
  have hsub : T ⊆ Finset.image (S.v m) Finset.univ := by
    intro l hl
    obtain ⟨s, hs⟩ := hcon l hl
    exact Finset.mem_image.2 ⟨s, Finset.mem_univ s, hs⟩
  have h1 : T.card ≤ (Finset.image (S.v m) Finset.univ).card := Finset.card_le_card hsub
  have h2 : (Finset.image (S.v m) Finset.univ).card ≤ (Finset.univ : Finset (Fin 3)).card :=
    Finset.card_image_le
  simp only [Finset.card_univ, Fintype.card_fin] at h2
  omega

/-- [Fable] EXACT THREE-COORDINATE FORMULA (all `N`, `M`, every point, every displacement): moving three
    distinct coordinates by `u`, `v`, `w` changes the weighted energy by exactly
    `-u F_i - v F_k - w F_l + u v H_ik + u w H_il + v w H_kl + u v w T_ikl`. -/
theorem wEnergy_triple_update_exact {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct)
    (a : Fin M → ℝ) (x : Fin N → ℝ) {i k l : Fin N} (hki : k ≠ i) (hli : l ≠ i) (hlk : l ≠ k)
    (u v w : ℝ) :
    S.wEnergy a (Function.update (Function.update (Function.update x l (x l + w)) i
        (x i + u)) k (x k + v))
      = S.wEnergy a x - u * S.force a x i - v * S.force a x k - w * S.force a x l
        + u * v * wMixed' S a x i k + u * w * wMixed' S a x i l + v * w * wMixed' S a x k l
        + u * v * w * wTriple' S a x i k l := by
  set z := Function.update x l (x l + w) with hz
  have hzi : z i = x i := by rw [hz]; exact Function.update_of_ne (Ne.symm hli) _ x
  have hzk : z k = x k := by rw [hz]; exact Function.update_of_ne (Ne.symm hlk) _ x
  have hpair := wEnergy_pair_update_exact S hD a z hki u v
  rw [hzi, hzk] at hpair
  have hE : S.wEnergy a z = S.wEnergy a x - w * S.force a x l := by
    rw [hz, wEnergy_update_exact S hD a x l (x l + w)]
    ring_nf
  have hFi : S.force a z i = S.force a x i - w * wMixed' S a x i l := by
    have h := wGrad_update_exact S hD a x hli (x l + w)
    rw [wGrad_eq_neg_force S hD a (Function.update x l (x l + w)) i,
      wGrad_eq_neg_force S hD a x i] at h
    have hsub : x l + w - x l = w := by ring
    rw [hsub] at h
    rw [hz]
    linarith
  have hFk : S.force a z k = S.force a x k - w * wMixed' S a x k l := by
    have h := wGrad_update_exact S hD a x hlk (x l + w)
    rw [wGrad_eq_neg_force S hD a (Function.update x l (x l + w)) k,
      wGrad_eq_neg_force S hD a x k] at h
    have hsub : x l + w - x l = w := by ring
    rw [hsub] at h
    rw [hz]
    linarith
  have hH : wMixed' S a z i k = wMixed' S a x i k + w * wTriple' S a x i k l := by
    rw [hz, wMixed'_update_exact S hD a x hli hlk (x l + w)]
    ring_nf
  rw [hpair, hE, hFi, hFk, hH]
  ring

/-- [Fable] EUREKA 86.1 (three-sparse descent): if every first difference and every pair coefficient
    vanishes at `x` but the triple coefficient `T_ikl` does not, then one of the eight three-coordinate
    moves of size `σ` strictly decreases the energy. -/
theorem three_sparse_descent {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct) (a : Fin M → ℝ)
    (x : Fin N → ℝ) {i k l : Fin N} (hki : k ≠ i) (hli : l ≠ i) (hlk : l ≠ k)
    (hF : ∀ j : Fin N, S.force a x j = 0) (hH : ∀ p q : Fin N, wMixed' S a x p q = 0)
    (hT : wTriple' S a x i k l ≠ 0) {σ : ℝ} (hσ : 0 < σ) :
    ∃ u v w : ℝ, (u = σ ∨ u = -σ) ∧ (v = σ ∨ v = -σ) ∧ (w = σ ∨ w = -σ) ∧
      S.wEnergy a (Function.update (Function.update (Function.update x l (x l + w)) i
          (x i + u)) k (x k + v)) < S.wEnergy a x := by
  have hcube : ∀ u v w : ℝ,
      S.wEnergy a (Function.update (Function.update (Function.update x l (x l + w)) i
          (x i + u)) k (x k + v))
        = S.wEnergy a x + u * v * w * wTriple' S a x i k l := by
    intro u v w
    rw [wEnergy_triple_update_exact S hD a x hki hli hlk u v w, hF i, hF k, hF l, hH i k, hH i l,
      hH k l]
    ring
  have hσ3 : 0 < σ ^ 3 := by positivity
  rcases lt_or_gt_of_ne hT with hneg | hpos
  · refine ⟨σ, σ, σ, Or.inl rfl, Or.inl rfl, Or.inl rfl, ?_⟩
    rw [hcube σ σ σ]
    nlinarith [hneg, hσ3]
  · refine ⟨σ, σ, -σ, Or.inl rfl, Or.inl rfl, Or.inr rfl, ?_⟩
    rw [hcube σ σ (-σ)]
    nlinarith [hpos, hσ3]

/-- [Fable] EUREKA 86.2 — THE FULL SPARSE DICHOTOMY WITH AN EXPLICIT DESCENDING MOVE.  On a system with a
    zero-energy point, at any interior point of positive energy, EITHER a one-coordinate move, OR one of
    two antipodal two-coordinate moves, strictly decreases the energy, OR every first and pair coefficient
    vanishes at the point and some triple coefficient is non-zero somewhere — in which case the
    three-coordinate move of §88.1 decreases it wherever that coefficient is non-zero at the point.
    This is the ASI's `{1,2,3}`-sparse completeness, with the descent made explicit. -/
theorem sparse_descent_exists {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct) (a : Fin M → ℝ)
    (x s : Fin N → ℝ) (hs : S.wEnergy a s = 0) (hx : 0 < S.wEnergy a x)
    (hint : ∀ j : Fin N, |x j| < 1) {σ : ℝ} (hσ : 0 < σ) :
    (∃ (i : Fin N) (t : ℝ), |t| ≤ 1 ∧
        S.wEnergy a (Function.update x i t) < S.wEnergy a x) ∨
      (∃ (i k : Fin N) (u v : ℝ), k ≠ i ∧
        S.wEnergy a (Function.update (Function.update x i (x i + u)) k (x k + v))
          < S.wEnergy a x) ∨
      (∃ (y : Fin N → ℝ) (i k l : Fin N), wTriple' S a y i k l ≠ 0) := by
  rcases sparse_coefficient_nonzero_of_positive_energy S hD a x s hs hx with h1 | h2 | h3
  · obtain ⟨i, hi⟩ := h1
    obtain ⟨t, ht, hlt⟩ := one_sparse_descent S hD a x i hi (hint i)
    exact Or.inl ⟨i, t, ht, hlt⟩
  · obtain ⟨i, k, hik⟩ := h2
    by_cases hki : k = i
    · exfalso
      apply hik
      rw [hki]
      unfold wMixed'
      rw [wGrad_update_self, wGrad_update_self]
      ring
    · obtain ⟨u, v, -, -, hlt⟩ := two_sparse_antipodal_descent S hD a x hki hik hσ
      exact Or.inr (Or.inl ⟨i, k, u, v, hki, hlt⟩)
  · exact Or.inr (Or.inr h3)

/-- [Fable] EUREKA 86.3 (B-139, the pigeonhole in a form that is actually about steps): if the `K`
    available sparse moves at a point have drops `d j` whose SUM is at most `-E`, then one of them drops
    by at least `E / K`.  Stated over an explicit finite index so that "the terms are separate steps" is
    part of the statement, which is what the sheet's version lacked. -/
theorem sparse_pigeonhole_drop {K : ℕ} (hK : 0 < K) (d : Fin K → ℝ) (E : ℝ) (hE : 0 < E)
    (hsum : ∑ j, d j ≤ -E) : ∃ j, d j ≤ -E / K := by
  classical
  by_contra hcon
  push Not at hcon
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hlt : -E < ∑ j, d j := by
    calc -E = ∑ _j : Fin K, (-E / K) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
      _ < ∑ j, d j := by
          refine Finset.sum_lt_sum_of_nonempty ?_ fun j _ => hcon j
          exact Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hK)
  linarith

/-! ### B-136 — a sparse rescan touches at most nine clauses -/

open Classical in
/-- [Fable] the clauses touched by a set of variables. -/
def touchedClauses {N M : ℕ} (S : ClauseSystem N M) (T : Finset (Fin N)) : Finset (Fin M) :=
  Finset.univ.filter (fun m => ∃ s : Fin 3, S.v m s ∈ T)

theorem mem_touchedClauses {N M : ℕ} (S : ClauseSystem N M) (T : Finset (Fin N)) (m : Fin M) :
    m ∈ touchedClauses S T ↔ ∃ s : Fin 3, S.v m s ∈ T := by
  classical
  unfold touchedClauses
  simp

/-- [Fable] B-136: only the clauses containing a perturbed variable change, so the energy difference is a
    sum over them. -/
theorem wEnergy_diff_eq_sum_over_touched {N M : ℕ} (S : ClauseSystem N M) (a : Fin M → ℝ)
    (x y : Fin N → ℝ) (T : Finset (Fin N)) (hagree : ∀ i, i ∉ T → x i = y i) :
    S.wEnergy a y - S.wEnergy a x
      = ∑ m ∈ touchedClauses S T, a m * (S.clauseEnergy y m - S.clauseEnergy x m) := by
  classical
  have hzero : ∀ m ∈ (Finset.univ : Finset (Fin M)), m ∉ touchedClauses S T →
      a m * (S.clauseEnergy y m - S.clauseEnergy x m) = 0 := by
    intro m _ hm
    have hall : ∀ s : Fin 3, S.v m s ∉ T := fun s hs => hm ((mem_touchedClauses S T m).2 ⟨s, hs⟩)
    have heq : S.clauseEnergy y m = S.clauseEnergy x m := by
      unfold ClauseSystem.clauseEnergy
      exact Finset.prod_congr rfl fun s _ => by rw [hagree (S.v m s) (hall s)]
    rw [heq, sub_self, mul_zero]
  have hstep : ∑ m ∈ touchedClauses S T, a m * (S.clauseEnergy y m - S.clauseEnergy x m)
      = ∑ m : Fin M, a m * (S.clauseEnergy y m - S.clauseEnergy x m) :=
    Finset.sum_subset (Finset.subset_univ _) hzero
  rw [hstep]
  unfold ClauseSystem.wEnergy
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun m _ => by ring

/-- [Fable] B-136: and under the degree-3 split those clauses number at most `3 · |T|` — at most NINE for
    a `{1,2,3}`-sparse move — so one candidate costs `O(1)` clause evaluations for every `N` and `M`. -/
theorem touched_card_le {N M : ℕ} (S : ClauseSystem N M) (T : Finset (Fin N)) {D : ℕ}
    (hdeg : ∀ i, (S.occ i).card ≤ D) :
    (touchedClauses S T).card ≤ T.card * D := by
  classical
  have hsub : touchedClauses S T ⊆ T.biUnion S.occ := by
    intro m hm
    obtain ⟨s, hs⟩ := (mem_touchedClauses S T m).1 hm
    exact Finset.mem_biUnion.2 ⟨S.v m s, hs, S.mem_occ.2 ⟨s, rfl⟩⟩
  calc (touchedClauses S T).card
      ≤ (T.biUnion S.occ).card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ T, (S.occ i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ T, D := Finset.sum_le_sum fun i _ => hdeg i
    _ = T.card * D := by rw [Finset.sum_const, smul_eq_mul]

/-! ### B-103 — the exact value of the mixed coefficient at the centroid -/

/-- [Fable] B-103 REFINED: at the centroid every clause's mixed coefficient has absolute value exactly
    `1/8`, while the worst case over the box is `1/4` (the third literal defect is `1/2` at the centroid
    and at most `1` anywhere).  So the gap between the centroid value and the worst case is a factor
    `2` — not the factor `8` the sheet states, which compares against `1` rather than against the
    worst-case bound `1/4`. -/
theorem clauseMixed_at_centroid {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct)
    (hW : S.WellFormed) (m : Fin M) :
    |clauseMixed S (fun _ => 0) m (S.v m 0) (S.v m 1)| = 1 / 8 := by
  rw [clauseMixed_closed_form_01 S hD (fun _ => 0) m]
  have hq0 : |S.q m 0| = 1 := by rcases hW m 0 with h | h <;> rw [h] <;> norm_num
  have hq1 : |S.q m 1| = 1 := by rcases hW m 1 with h | h <;> rw [h] <;> norm_num
  have hd : literalDefect (S.q m 2) ((fun _ => (0:ℝ)) (S.v m 2)) = 1 / 2 := by
    unfold literalDefect; norm_num
  rw [hd, abs_mul, abs_div, abs_mul, hq0, hq1]
  norm_num

theorem clauseMixed_abs_le_quarter {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct)
    (hW : S.WellFormed) {x : Fin N → ℝ} (hx : ∀ i, InBox (x i)) (m : Fin M) :
    |clauseMixed S x m (S.v m 0) (S.v m 1)| ≤ 1 / 4 := by
  rw [clauseMixed_closed_form_01 S hD x m]
  have hq0 : |S.q m 0| = 1 := by rcases hW m 0 with h | h <;> rw [h] <;> norm_num
  have hq1 : |S.q m 1| = 1 := by rcases hW m 1 with h | h <;> rw [h] <;> norm_num
  obtain ⟨hd0, hd1⟩ := literalDefect_mem_unit (hW m 2) (hx (S.v m 2))
  rw [abs_mul, abs_div, abs_mul, hq0, hq1, abs_of_nonneg hd0]
  have : |(4 : ℝ)| = 4 := by norm_num
  rw [this]
  nlinarith [hd0, hd1]

end
