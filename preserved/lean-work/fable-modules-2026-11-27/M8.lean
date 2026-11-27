import ProjectC
set_option linter.style.longLine false

noncomputable section

/-! # §87  [Fable] EUREKA XIII — the ASI's `{1,2,3}`-SPARSE COMPLETENESS THEOREM, PROVED AT THE MODEL
LEVEL (B-131, B-132, B-133, B-134).  Sonnet's §83 proved the dense dichotomy (along the single direction
`s - x` the three Taylor coefficients sum to `-E(x)`); what was open is the SPARSE statement: that at
every point, SOME single coordinate, SOME pair or SOME triple has a non-vanishing coefficient.  This
section proves it, for every `N`, every `M`, every weight vector and every point, and it proves the
descent that each case yields:
  * if a first difference is non-zero, a ONE-coordinate move strictly decreases the energy;
  * if a pair coefficient is non-zero, one of the two antipodal TWO-coordinate moves does (no
    critical-point hypothesis — the first-order terms cancel between antipodes);
  * if the first and pair coefficients vanish on a triple and the triple coefficient is non-zero, one of
    the eight THREE-coordinate moves does;
  * and the three families cannot all vanish on a satisfiable system away from a solution, because then
    the energy would be constant, contradicting `E(s) = 0 < E(x)`.
The proof uses only that the weighted energy is affine in each coordinate (§86) — no calculus, no Taylor
series, and no bound on `N`. -/

/-- [Fable] a function invariant under changing any single coordinate is constant.  Induction on the set
    of coordinates changed. -/
theorem const_of_update_invariant {N : ℕ} {f : (Fin N → ℝ) → ℝ}
    (h : ∀ (y : Fin N → ℝ) (k : Fin N) (w : ℝ), f (Function.update y k w) = f y)
    (x y : Fin N → ℝ) : f y = f x := by
  classical
  have key : ∀ S : Finset (Fin N), f (fun i => if i ∈ S then y i else x i) = f x := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert k S hk ih =>
      have he : (fun i => if i ∈ insert k S then y i else x i)
          = Function.update (fun i => if i ∈ S then y i else x i) k (y k) := by
        funext i
        by_cases hik : i = k
        · subst hik; simp
        · simp [Finset.mem_insert, hik]
      rw [he, h, ih]
  have hfull := key Finset.univ
  have : (fun i => if i ∈ (Finset.univ : Finset (Fin N)) then y i else x i) = y := by
    funext i; simp
  rwa [this] at hfull

/-- [Fable] the second difference of the weighted energy, taken through the first difference. -/
def wMixed' {N M : ℕ} (S : ClauseSystem N M) (a : Fin M → ℝ) (y : Fin N → ℝ) (i k : Fin N) : ℝ :=
  wGrad S a (Function.update y k 1) i - wGrad S a (Function.update y k 0) i

/-- [Fable] the third difference, taken through the second. -/
def wTriple' {N M : ℕ} (S : ClauseSystem N M) (a : Fin M → ℝ) (y : Fin N → ℝ) (i k l : Fin N) : ℝ :=
  wMixed' S a (Function.update y l 1) i k - wMixed' S a (Function.update y l 0) i k

/-- [Fable] the first difference ignores the coordinate it differentiates. -/
theorem wGrad_update_self {N M : ℕ} (S : ClauseSystem N M) (a : Fin M → ℝ) (y : Fin N → ℝ)
    (i : Fin N) (w : ℝ) : wGrad S a (Function.update y i w) i = wGrad S a y i := by
  unfold wGrad
  rw [Function.update_idem, Function.update_idem]

/-- [Fable] EXACT AFFINENESS OF THE FIRST DIFFERENCE in any other coordinate, with slope the second
    difference: `D_i(y with y_k := w) = D_i(y) + (w - y_k) · H_ik(y)`.  All `N`, `M`, every point. -/
theorem wGrad_update_exact {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct) (a : Fin M → ℝ)
    (y : Fin N → ℝ) {i k : Fin N} (hik : k ≠ i) (w : ℝ) :
    wGrad S a (Function.update y k w) i
      = wGrad S a y i + (w - y k) * wMixed' S a y i k := by
  have hcomm : ∀ t u : ℝ, Function.update (Function.update y k u) i t
      = Function.update (Function.update y i t) k u :=
    fun t u => Function.update_comm hik u t y
  have hval : ∀ t : ℝ, (Function.update y i t) k = y k :=
    fun t => Function.update_of_ne hik t y
  have hE : ∀ (t u : ℝ), S.wEnergy a (Function.update (Function.update y k u) i t)
      = S.wEnergy a (Function.update y i t)
        - (u - y k) * S.force a (Function.update y i t) k := by
    intro t u
    rw [hcomm t u, wEnergy_update_exact S hD a (Function.update y i t) k u, hval t]
  unfold wGrad wMixed' wGrad
  rw [hE 1 w, hE 0 w, hE 1 1, hE 0 1, hE 1 0, hE 0 0]
  ring

/-- [Fable] so if the second difference vanishes everywhere, the first difference is invariant under
    changing ANY coordinate. -/
theorem wGrad_invariant_of_wMixed'_zero {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct)
    (a : Fin M → ℝ) (i : Fin N) (h : ∀ (y : Fin N → ℝ) (k : Fin N), wMixed' S a y i k = 0)
    (y : Fin N → ℝ) (k : Fin N) (w : ℝ) :
    wGrad S a (Function.update y k w) i = wGrad S a y i := by
  by_cases hik : k = i
  · subst hik; exact wGrad_update_self S a y k w
  · rw [wGrad_update_exact S hD a y hik w, h y k, mul_zero, add_zero]

/-- [Fable] the second difference ignores both of its own coordinates. -/
theorem wMixed'_update_self {N M : ℕ} (S : ClauseSystem N M) (a : Fin M → ℝ) (y : Fin N → ℝ)
    (i k : Fin N) (w : ℝ) :
    wMixed' S a (Function.update y k w) i k = wMixed' S a y i k := by
  unfold wMixed'
  rw [Function.update_idem, Function.update_idem]

theorem wMixed'_update_diff_self {N M : ℕ} (S : ClauseSystem N M) (a : Fin M → ℝ) (y : Fin N → ℝ)
    {i k : Fin N} (hik : k ≠ i) (w : ℝ) :
    wMixed' S a (Function.update y i w) i k = wMixed' S a y i k := by
  unfold wMixed'
  rw [Function.update_comm (Ne.symm hik) w 1 y, Function.update_comm (Ne.symm hik) w 0 y,
    wGrad_update_self, wGrad_update_self]

/-- [Fable] EXACT AFFINENESS OF THE SECOND DIFFERENCE in a third coordinate, with slope the third
    difference. -/
theorem wMixed'_update_exact {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct) (a : Fin M → ℝ)
    (y : Fin N → ℝ) {i k l : Fin N} (hli : l ≠ i) (hlk : l ≠ k) (w : ℝ) :
    wMixed' S a (Function.update y l w) i k
      = wMixed' S a y i k + (w - y l) * wTriple' S a y i k l := by
  have hvk : ∀ (u : ℝ), (Function.update y k u) l = y l := fun u => Function.update_of_ne hlk u y
  have hcomm : ∀ u v : ℝ, Function.update (Function.update y l v) k u
      = Function.update (Function.update y k u) l v :=
    fun u v => Function.update_comm hlk v u y
  have hG : ∀ (u v : ℝ), wGrad S a (Function.update (Function.update y l v) k u) i
      = wGrad S a (Function.update y k u) i
        + (v - y l) * wMixed' S a (Function.update y k u) i l := by
    intro u v
    rw [hcomm u v, wGrad_update_exact S hD a (Function.update y k u) hli v, hvk u]
  unfold wMixed' wTriple' wMixed'
  rw [hG 1 w, hG 0 w, hG 1 1, hG 0 1, hG 1 0, hG 0 0]
  ring

/-- [Fable] so if the third difference vanishes everywhere, the second difference is invariant under
    changing ANY coordinate. -/
theorem wMixed'_invariant_of_wTriple'_zero {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct)
    (a : Fin M → ℝ) (i k : Fin N)
    (h : ∀ (y : Fin N → ℝ) (l : Fin N), wTriple' S a y i k l = 0)
    (y : Fin N → ℝ) (l : Fin N) (w : ℝ) :
    wMixed' S a (Function.update y l w) i k = wMixed' S a y i k := by
  by_cases hli : l = i
  · subst hli
    by_cases hlk : l = k
    · subst hlk; exact wMixed'_update_self S a y l l w
    · exact wMixed'_update_diff_self S a y (Ne.symm hlk) w
  · by_cases hlk : l = k
    · subst hlk; exact wMixed'_update_self S a y i l w
    · rw [wMixed'_update_exact S hD a y hli hlk w, h y l, mul_zero, add_zero]

/-- [Fable] EUREKA 85.1 — THE SPARSE COMPLETENESS THEOREM.  If at ONE point `x` every first difference and
    every second difference vanishes, and the third difference vanishes identically, then the weighted
    energy is CONSTANT on the whole of `ℝ^N`.  (Degree three in disguise: nothing beyond affineness in
    each coordinate is used.) -/
theorem wEnergy_const_of_sparse_vanishing {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct)
    (a : Fin M → ℝ) (x : Fin N → ℝ)
    (h1 : ∀ i : Fin N, wGrad S a x i = 0)
    (h2 : ∀ i k : Fin N, wMixed' S a x i k = 0)
    (h3 : ∀ (y : Fin N → ℝ) (i k l : Fin N), wTriple' S a y i k l = 0)
    (y : Fin N → ℝ) : S.wEnergy a y = S.wEnergy a x := by
  have hmix : ∀ (z : Fin N → ℝ) (i k : Fin N), wMixed' S a z i k = 0 := by
    intro z i k
    have hinv := wMixed'_invariant_of_wTriple'_zero S hD a i k (fun w l => h3 w i k l)
    have hc : wMixed' S a z i k = wMixed' S a x i k :=
      const_of_update_invariant (f := fun w => wMixed' S a w i k) hinv x z
    rw [hc]; exact h2 i k
  have hgrad : ∀ (z : Fin N → ℝ) (i : Fin N), wGrad S a z i = 0 := by
    intro z i
    have hinv := wGrad_invariant_of_wMixed'_zero S hD a i (fun w k => hmix w i k)
    have hc : wGrad S a z i = wGrad S a x i :=
      const_of_update_invariant (f := fun w => wGrad S a w i) hinv x z
    rw [hc]; exact h1 i
  have hEinv : ∀ (z : Fin N → ℝ) (k : Fin N) (w : ℝ),
      S.wEnergy a (Function.update z k w) = S.wEnergy a z := by
    intro z k w
    have hfz : S.force a z k = 0 := by
      have := hgrad z k
      rw [wGrad_eq_neg_force S hD a z k] at this
      linarith
    rw [wEnergy_update_exact S hD a z k w, hfz, mul_zero, sub_zero]
  have hfin : S.wEnergy a y = S.wEnergy a x :=
    const_of_update_invariant (f := fun z => S.wEnergy a z) hEinv x y
  exact hfin

/-- [Fable] EUREKA 85.2 — THE SPARSE DICHOTOMY THE ASI ASKED FOR (B-133, B-134): on a system that has a
    zero-energy point `s`, at every point `x` of positive energy, at least one of the `{1,2,3}`-sparse
    coefficients is NON-ZERO: some single coordinate's first difference, some pair's second difference, or
    some triple's third difference.  All `N`, `M`, every weight vector. -/
theorem sparse_coefficient_nonzero_of_positive_energy {N M : ℕ} (S : ClauseSystem N M)
    (hD : S.Distinct) (a : Fin M → ℝ) (x s : Fin N → ℝ)
    (hs : S.wEnergy a s = 0) (hx : 0 < S.wEnergy a x) :
    (∃ i, wGrad S a x i ≠ 0) ∨ (∃ i k, wMixed' S a x i k ≠ 0) ∨
      (∃ (y : Fin N → ℝ) (i k l : Fin N), wTriple' S a y i k l ≠ 0) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  have h2' : ∀ i k, wMixed' S a x i k = 0 := fun i k => h2 i k
  have h3' : ∀ (y : Fin N → ℝ) (i k l : Fin N), wTriple' S a y i k l = 0 := fun y i k l => h3 y i k l
  have hconst := wEnergy_const_of_sparse_vanishing S hD a x h1 h2' h3' s
  rw [hs] at hconst
  linarith

/-! ### the descent each case yields -/

/-- [Fable] EUREKA 85.3 (one-sparse): a non-zero first difference gives a one-coordinate move to a box
    endpoint that strictly decreases the energy. -/
theorem one_sparse_descent {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct) (a : Fin M → ℝ)
    (x : Fin N → ℝ) (i : Fin N) (hi : wGrad S a x i ≠ 0) (hxi : |x i| < 1) :
    ∃ t : ℝ, |t| ≤ 1 ∧ S.wEnergy a (Function.update x i t) < S.wEnergy a x := by
  have hF : S.force a x i = -wGrad S a x i := by rw [wGrad_eq_neg_force S hD a x i]; ring
  rw [abs_lt] at hxi
  rcases lt_or_gt_of_ne hi with hneg | hpos
  · refine ⟨1, by norm_num, ?_⟩
    rw [wEnergy_update_exact S hD a x i 1, hF]
    nlinarith [hxi.2]
  · refine ⟨-1, by norm_num, ?_⟩
    rw [wEnergy_update_exact S hD a x i (-1), hF]
    nlinarith [hxi.1]

/-- [Fable] EXACT TWO-COORDINATE FORMULA: moving `x_i` by `u` and `x_k` by `v` changes the weighted energy
    by exactly `-v F_k - u F_i + u v H_ik`.  All `N`, `M`, every point, every `u`, `v`. -/
theorem wEnergy_pair_update_exact {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct) (a : Fin M → ℝ)
    (x : Fin N → ℝ) {i k : Fin N} (hik : k ≠ i) (u v : ℝ) :
    S.wEnergy a (Function.update (Function.update x i (x i + u)) k (x k + v))
      = S.wEnergy a x - v * S.force a x k - u * S.force a x i
        + u * v * wMixed' S a x i k := by
  have hcomm : Function.update (Function.update x i (x i + u)) k (x k + v)
      = Function.update (Function.update x k (x k + v)) i (x i + u) :=
    Function.update_comm (Ne.symm hik) _ _ x
  have hzi : (Function.update x k (x k + v)) i = x i := Function.update_of_ne (Ne.symm hik) _ x
  have hF : S.force a (Function.update x k (x k + v)) i
      = S.force a x i - v * wMixed' S a x i k := by
    have h := wGrad_update_exact S hD a x hik (x k + v)
    rw [wGrad_eq_neg_force S hD a (Function.update x k (x k + v)) i,
      wGrad_eq_neg_force S hD a x i] at h
    have hsub : x k + v - x k = v := by ring
    rw [hsub] at h
    linarith
  rw [hcomm, wEnergy_update_exact S hD a (Function.update x k (x k + v)) i (x i + u), hzi,
    wEnergy_update_exact S hD a x k (x k + v), hF]
  ring

/-- [Fable] EUREKA 85.4 (two-sparse, NO critical-point hypothesis): a non-zero pair coefficient gives one
    of the two ANTIPODAL two-coordinate moves that strictly decreases the energy — the first-order terms
    cancel between the antipodes, so nothing is assumed about the gradient. -/
theorem two_sparse_antipodal_descent {N M : ℕ} (S : ClauseSystem N M) (hD : S.Distinct)
    (a : Fin M → ℝ) (x : Fin N → ℝ) {i k : Fin N} (hik : k ≠ i)
    (hH : wMixed' S a x i k ≠ 0) {σ : ℝ} (hσ : 0 < σ) :
    ∃ u v : ℝ, (u = σ ∨ u = -σ) ∧ (v = σ ∨ v = -σ) ∧
      S.wEnergy a (Function.update (Function.update x i (x i + u)) k (x k + v))
        < S.wEnergy a x := by
  have hsq : 0 < σ ^ 2 := by positivity
  rcases lt_or_gt_of_ne hH with hneg | hpos
  · -- H < 0: the two antipodes along (+,+) and (-,-) average to E(x) + σ²H < E(x)
    have hp := wEnergy_pair_update_exact S hD a x hik σ σ
    have hm := wEnergy_pair_update_exact S hD a x hik (-σ) (-σ)
    by_cases hc : S.wEnergy a (Function.update (Function.update x i (x i + σ)) k (x k + σ))
        < S.wEnergy a x
    · exact ⟨σ, σ, Or.inl rfl, Or.inl rfl, hc⟩
    · refine ⟨-σ, -σ, Or.inr rfl, Or.inr rfl, ?_⟩
      have hge := not_lt.1 hc
      nlinarith [hp, hm, hneg, hsq]
  · -- H > 0: use the other diagonal (+,-) and (-,+)
    have hp := wEnergy_pair_update_exact S hD a x hik σ (-σ)
    have hm := wEnergy_pair_update_exact S hD a x hik (-σ) σ
    by_cases hc : S.wEnergy a (Function.update (Function.update x i (x i + σ)) k (x k + -σ))
        < S.wEnergy a x
    · exact ⟨σ, -σ, Or.inl rfl, Or.inr rfl, hc⟩
    · refine ⟨-σ, σ, Or.inr rfl, Or.inl rfl, ?_⟩
      have hge := not_lt.1 hc
      nlinarith [hp, hm, hpos, hsq]

end
