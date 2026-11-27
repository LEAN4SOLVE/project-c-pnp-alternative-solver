import PCBase
noncomputable section
open Real

/-! # §92  [Sonnet] ASI Sheet 003 — the model-level claims (073–101).
Nothing here is the ASI's text.  Each theorem is stated about the real objects `ClauseSystem`, `totalEnergy`, `InBox`,
`Matrix`, `Nat.clog`.  Claims 084/087/088/090 (radial Laplacian, no local minimum, axis descent), 094 (Levin schedule, with the
literal displayed equality refuted by a concrete instance and the corrected bound proved), 095 (Hessian zero at an XOR block's
centre while the energy is positive), 097/099 (2-sparse pair negative curvature of a zero-diagonal symmetric matrix),
100 (free-face harmonicity), 101 (two-clause XOR), 074/078 (hardware simulation, both the `S*D` and `S^2*D` forms). -/

/-- [Sonnet] Sheet 003 claims 084/087: the radially shifted energy `W = E - (lam/2) * sum x_j^2`. -/
noncomputable def radialW {N M : ℕ} (S : ClauseSystem N M) (lam : ℝ) (x : Fin N → ℝ) : ℝ :=
  S.totalEnergy x - lam / 2 * ∑ j, (x j) ^ 2

theorem bset_sum_sq_update {N : ℕ} (x : Fin N → ℝ) (i : Fin N) (v : ℝ) :
    ∑ j, (Function.update x i v j) ^ 2 = ∑ j, (x j) ^ 2 + (v ^ 2 - (x i) ^ 2) := by
  have h : ∀ j, (Function.update x i v j) ^ 2 = (x j) ^ 2 + (if j = i then v ^ 2 - (x i) ^ 2 else 0) := by
    intro j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj, hj]
  rw [Finset.sum_congr rfl (fun j _ => h j), Finset.sum_add_distrib]
  simp

/-- [Sonnet] Sheet 003 claims 084/087 (all `N`, `M`, distinct): in EVERY coordinate the second difference of `W` is
exactly `-lam t^2`; the energy contributes nothing (it is multilinear). -/
theorem bset_radial_axis_second_difference {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct) (lam : ℝ)
    (x : Fin N → ℝ) (i : Fin N) (t : ℝ) :
    radialW S lam (Function.update x i (x i + t)) + radialW S lam (Function.update x i (x i - t))
      - 2 * radialW S lam x = -(lam * t ^ 2) := by
  unfold radialW
  rw [bset_sum_sq_update, bset_sum_sq_update]
  have := astra_energy_harmonic_coord S hS x i t
  nlinarith [this]

/-- [Sonnet] Sheet 003 claim 084 (trace of the radially shifted Hessian, as the sum of axis second differences): `-N lam t^2`. -/
theorem bset_radial_laplacian {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct) (lam : ℝ)
    (x : Fin N → ℝ) (t : ℝ) :
    ∑ i : Fin N, (radialW S lam (Function.update x i (x i + t)) + radialW S lam (Function.update x i (x i - t))
      - 2 * radialW S lam x) = -((N : ℝ) * lam * t ^ 2) := by
  rw [Finset.sum_congr rfl (fun i _ => bset_radial_axis_second_difference S hS lam x i t)]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- [Sonnet] Sheet 003 claim 090 (exact, not Taylor): along any axis, one of the two signs lowers `W` by at least
`(lam/2) η²`, whatever the gradient. -/
theorem bset_radial_axis_descent {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct) (lam : ℝ)
    (x : Fin N → ℝ) (i : Fin N) (η : ℝ) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      radialW S lam (Function.update x i (x i + s * η)) ≤ radialW S lam x - lam / 2 * η ^ 2 := by
  have h := bset_radial_axis_second_difference S hS lam x i η
  by_cases hc : radialW S lam (Function.update x i (x i + η)) ≤ radialW S lam (Function.update x i (x i - η))
  · exact ⟨1, Or.inl rfl, by simp only [one_mul]; linarith⟩
  · refine ⟨-1, Or.inr rfl, ?_⟩
    have : x i + -1 * η = x i - η := by ring
    rw [this]; linarith

/-- [Sonnet] Sheet 003 claims 087/088/089 (interior, `lam > 0`): at EVERY point of the open box there is a coordinate move,
as short as one likes, staying in the closed box, that strictly lowers `W`.  So `W` has no local minimum in the box interior. -/
theorem bset_radial_no_interior_local_min {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct) {lam : ℝ}
    (hlam : 0 < lam) (hN : 0 < N) (x : Fin N → ℝ) (hint : ∀ j, |x j| < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (i : Fin N) (s : ℝ), s ≠ 0 ∧ |s| ≤ ε ∧ |x i + s| ≤ 1 ∧
      radialW S lam (Function.update x i (x i + s)) < radialW S lam x := by
  let i : Fin N := ⟨0, hN⟩
  have hxi := hint i
  set η : ℝ := min ε (1 - |x i|) with hη
  have hηpos : 0 < η := lt_min hε (by linarith)
  obtain ⟨s, hs, hle⟩ := bset_radial_axis_descent S hS lam x i η
  have hηε : η ≤ ε := min_le_left _ _
  have hη1 : η ≤ 1 - |x i| := min_le_right _ _
  refine ⟨i, s * η, ?_, ?_, ?_, ?_⟩
  · rcases hs with rfl | rfl <;> simp [hηpos.ne']
  · rcases hs with rfl | rfl <;> simp [abs_of_pos hηpos] <;> linarith
  · rcases hs with rfl | rfl
    · rw [abs_le]; constructor <;> cases abs_cases (x i) <;> linarith
    · rw [abs_le]; constructor <;> cases abs_cases (x i) <;> linarith
  · have : 0 < lam / 2 * η ^ 2 := by positivity
    linarith

/-- [Sonnet] Sheet 003 claim 086 for the bare energy (`lam = 0`): the energy has no STRICT local minimum anywhere:
in every coordinate one of the two symmetric moves does not raise it. -/
theorem bset_energy_no_strict_local_min {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct) (hN : 0 < N)
    (x : Fin N → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (i : Fin N) (s : ℝ), s ≠ 0 ∧ |s| ≤ ε ∧
      S.totalEnergy (Function.update x i (x i + s)) ≤ S.totalEnergy x := by
  let i : Fin N := ⟨0, hN⟩
  have h := astra_energy_harmonic_coord S hS x i ε
  by_cases hc : S.totalEnergy (Function.update x i (x i + ε)) ≤ S.totalEnergy x
  · exact ⟨i, ε, hε.ne', by rw [abs_of_pos hε], hc⟩
  · refine ⟨i, -ε, by simpa using hε.ne', by rw [abs_neg, abs_of_pos hε], ?_⟩
    have : x i + -ε = x i - ε := by ring
    rw [this]; linarith

/-- [Sonnet] Sheet 003 claims 097/099 (any size): a real matrix with zero diagonal entries `i`, `j` and a non-zero symmetric
entry `H i j` has negative curvature along the 2-sparse vector `e_i - sign(H i j) e_j`: the quadratic form is `-2 |H i j|`. -/
theorem bset_pair_negative_curvature {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) (hij : i ≠ j)
    (hsym : H j i = H i j) (hii : H i i = 0) (hjj : H j j = 0) :
    let s : ℝ := if 0 < H i j then 1 else -1
    let v : Fin N → ℝ := Pi.single i 1 - s • Pi.single j 1
    v ⬝ᵥ H.mulVec v = -(2 * |H i j|) := by
  intro s v
  have hs : s * H i j = |H i j| := by
    simp only [s]
    split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · rw [neg_one_mul, abs_of_nonpos (not_lt.mp h)]
  have key : v ⬝ᵥ H.mulVec v = H i i - s * H i j - s * H j i + s * s * H j j := by
    simp only [v, dotProduct, Matrix.mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    simp [Finset.sum_sub_distrib, mul_sub, sub_mul]
    ring
  rw [key, hii, hjj, hsym]
  nlinarith [hs]

/-- [Sonnet] Sheet 003 claims 097/099: hence such a matrix is not positive semidefinite (as a quadratic form). -/
theorem bset_pair_not_psd {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) (hij : i ≠ j)
    (hsym : H j i = H i j) (hii : H i i = 0) (hjj : H j j = 0) (hne : H i j ≠ 0) :
    ¬ (∀ v : Fin N → ℝ, 0 ≤ v ⬝ᵥ H.mulVec v) := by
  intro h
  have := bset_pair_negative_curvature H i j hij hsym hii hjj
  have h0 := h (Pi.single i 1 - (if 0 < H i j then (1:ℝ) else -1) • Pi.single j 1)
  simp only at this
  rw [this] at h0
  have : 0 < |H i j| := abs_pos.mpr hne
  linarith

/-! ### Sheet 003 claim 094: the Levin schedule. -/

/-- [Sonnet] stage `k` of the dovetailing: program `p ≤ k` runs `2^(k-p)` steps (the ASI's displayed inner sum). -/
def levinStage (k : ℕ) : ℕ := ∑ p ∈ Finset.Icc 1 k, 2 ^ (k - p)

/-- [Sonnet] total work up to stage `K`. -/
def levinTotal (K : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 K, levinStage k

theorem levinStage_add_one (k : ℕ) : levinStage k + 1 = 2 ^ k := by
  induction k with
  | zero => simp [levinStage]
  | succ k ih =>
    unfold levinStage at *
    rw [Finset.sum_Icc_succ_top (by omega)]
    have : ∑ p ∈ Finset.Icc 1 k, 2 ^ (k + 1 - p) = 2 * ∑ p ∈ Finset.Icc 1 k, 2 ^ (k - p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      have : p ≤ k := (Finset.mem_Icc.mp hp).2
      rw [show k + 1 - p = (k - p) + 1 by omega, pow_succ]; ring
    rw [this]; simp; rw [pow_succ]; omega

theorem levinTotal_closed_form (K : ℕ) : levinTotal K + K + 2 = 2 ^ (K + 1) := by
  induction K with
  | zero => simp [levinTotal]
  | succ K ih =>
    unfold levinTotal at *
    rw [Finset.sum_Icc_succ_top (by omega)]
    have := levinStage_add_one (K + 1)
    rw [pow_succ] at *
    omega

/-- [Sonnet] Sheet 003 claim 094, the part that is TRUE: the total work up to stage `K` is at most `2^(K+1)`. -/
theorem bset_levin_total_le (K : ℕ) : levinTotal K ≤ 2 ^ (K + 1) := by
  have := levinTotal_closed_form K; omega

theorem bset_pow_clog_le (T : ℕ) (hT : 1 ≤ T) : 2 ^ (Nat.clog 2 T) ≤ 2 * T := by
  rcases Nat.lt_or_ge T 2 with h | h
  · have : T = 1 := by omega
    subst this; simp
  · have hp : 0 < Nat.clog 2 T := Nat.clog_pos (by norm_num) h
    have h1 : 2 ^ (Nat.clog 2 T).pred < T := Nat.pow_pred_clog_lt_self 2 (by omega)
    rw [Nat.pred_eq_sub_one] at h1
    have : 2 ^ Nat.clog 2 T = 2 * 2 ^ (Nat.clog 2 T - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega

/-- [Sonnet] Sheet 003 claim 094, corrected: with `K = p* + clog_2 T` (the stage at which the unknown program has had
`T` steps) the total is at most `2^(p*+2) * T` — a constant (depending only on `p*`) times `T`. -/
theorem bset_levin_total_le_const_mul (pstar T : ℕ) (hT : 1 ≤ T) :
    levinTotal (pstar + Nat.clog 2 T) ≤ 2 ^ (pstar + 2) * T := by
  refine (bset_levin_total_le _).trans ?_
  have h := bset_pow_clog_le T hT
  calc 2 ^ (pstar + Nat.clog 2 T + 1) = 2 ^ (pstar + 1) * 2 ^ Nat.clog 2 T := by
        rw [← pow_add]; congr 1; omega
    _ ≤ 2 ^ (pstar + 1) * (2 * T) := Nat.mul_le_mul_left _ h
    _ = 2 ^ (pstar + 2) * T := by rw [pow_succ _ (pstar + 1)]; ring

/-- [Sonnet] Sheet 003 claim 094 AS DISPLAYED is false: for `p* = 1`, `T = 5` the program finishes at stage `4`
(`2^(4-1) = 8 ≥ 5 > 4 = 2^(3-1)`), the total is `26`, and `26 > 20 = 2^(p*+1) * T`. -/
theorem bset_levin_displayed_equality_refuted :
    levinTotal 4 = 26 ∧ 5 ≤ 2 ^ (4 - 1) ∧ 2 ^ (3 - 1) < 5 ∧ ¬ levinTotal 4 ≤ 2 ^ (1 + 1) * 5 := by
  refine ⟨by decide, by norm_num, by norm_num, by decide⟩

/-! ### Sheet 003 claims 074/078/079: hardware simulation. -/

/-- [Sonnet] Sheet 003 claim 078 as displayed (oblivious simulation): blueprint + `S^2 * D`, with `S ≤ N^a`, `D ≤ N^b`. -/
theorem bset_hardware_simulation_quadratic (N cg a b Tb S D : ℕ) (hN : 1 ≤ N)
    (hg : Tb ≤ N ^ cg) (hs : S ≤ N ^ a) (hd : D ≤ N ^ b) :
    Tb + S ^ 2 * D ≤ 2 * N ^ (max cg (2 * a + b)) := by
  have h1 : S ^ 2 * D ≤ N ^ (2 * a + b) := by
    calc S ^ 2 * D ≤ (N ^ a) ^ 2 * N ^ b :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hs 2) hd
      _ = N ^ (2 * a + b) := by rw [← pow_mul, ← pow_add]; ring_nf
  have h2 : N ^ cg ≤ N ^ (max cg (2 * a + b)) := Nat.pow_le_pow_right hN (le_max_left _ _)
  have h3 : N ^ (2 * a + b) ≤ N ^ (max cg (2 * a + b)) := Nat.pow_le_pow_right hN (le_max_right _ _)
  omega

/-- [Sonnet] claim 079: a simulation that touches `S` components per tick for `D ≥ 1` ticks costs at least `S`. -/
theorem bset_hardware_cost_ge_size (S D : ℕ) (hD : 1 ≤ D) : S ≤ S * D := Nat.le_mul_of_pos_right S hD

/-! ### Sheet 003 claims 100/101/083/095. -/

/-- [Sonnet] Sheet 003 claim 100: on ANY face (coordinates outside `I` pinned at arbitrary values, inside or on the walls)
the restricted energy is still harmonic: the Laplacian over the free coordinates `I` vanishes. -/
theorem bset_free_face_harmonic {N M : ℕ} (S : ClauseSystem N M) (hS : S.Distinct) (I : Finset (Fin N))
    (x : Fin N → ℝ) (s : ℝ) :
    ∑ i ∈ I, (S.totalEnergy (Function.update x i (x i + s)) + S.totalEnergy (Function.update x i (x i - s))
      - 2 * S.totalEnergy x) = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [astra_energy_harmonic_coord S hS x i s]; ring

/-- [Sonnet] Sheet 003 claim 101: two clauses `(l1 ∨ l2) ∧ (¬l1 ∨ ¬l2)` force `l1 ⊕ l2`. -/
theorem bset_two_clause_xor (l1 l2 : Bool) (h : ((l1 || l2) && (!l1 || !l2)) = true) : (xor l1 l2) = true := by
  cases l1 <;> cases l2 <;> simp_all

/-- [Sonnet] Sheet 003 claim 083: the lifted spin `(cos θ, sin θ)` is never the zero point. -/
theorem bset_circle_lift_nonzero (θ : ℝ) : (Real.cos θ, Real.sin θ) ≠ (0, 0) := by
  intro h
  have h1 : Real.cos θ = 0 := congrArg Prod.fst h
  have h2 : Real.sin θ = 0 := congrArg Prod.snd h
  have := Real.cos_sq_add_sin_sq θ
  rw [h1, h2] at this; norm_num at this

/-- [Sonnet] Sheet 003 claim 095, refuted as stated, at the real object: for the ASI's pure-polynomial form of an XOR block,
`f = (1 + ε x1 x2 x3)/2`, the value at the centre is `1/2 > 0` while EVERY pure and mixed second difference at the centre vanishes.
So "positive energy in the interior forces a non-zero Hessian" is false. -/
theorem bset_xor_block_hessian_zero_positive_energy (ε : ℝ) :
    let f : ℝ → ℝ → ℝ → ℝ := fun x1 x2 x3 => (1 + ε * x1 * x2 * x3) / 2
    f 0 0 0 = 1 / 2 ∧
    (∀ t, f t 0 0 + f (-t) 0 0 - 2 * f 0 0 0 = 0 ∧ f 0 t 0 + f 0 (-t) 0 - 2 * f 0 0 0 = 0 ∧
        f 0 0 t + f 0 0 (-t) - 2 * f 0 0 0 = 0) ∧
    (∀ t u, f t u 0 - f t 0 0 - f 0 u 0 + f 0 0 0 = 0 ∧ f t 0 u - f t 0 0 - f 0 0 u + f 0 0 0 = 0 ∧
        f 0 t u - f 0 t 0 - f 0 0 u + f 0 0 0 = 0) := by
  intro f
  refine ⟨by simp [f], fun t => ⟨?_, ?_, ?_⟩, fun t u => ⟨?_, ?_, ?_⟩⟩ <;> simp [f] <;> ring

/-- [Sonnet] Sheet 003 claim 097 item 2 (any size): the trace of `H Hᵀ` is the sum of the squares of the entries. -/
theorem bset_frobenius_trace {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) :
    (H * H.transpose).trace = ∑ i, ∑ j, (H i j) ^ 2 := by
  simp [Matrix.trace, Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- [Sonnet] Sheet 003 claim 097 item 3, in Mathlib's own predicate: such a matrix is not `PosSemidef`. -/
theorem bset_pair_not_posSemidef {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) (hij : i ≠ j)
    (hsym : H j i = H i j) (hii : H i i = 0) (hjj : H j j = 0) (hne : H i j ≠ 0) :
    ¬ H.PosSemidef := by
  intro hP
  exact bset_pair_not_psd H i j hij hsym hii hjj hne fun v => by
    simpa [star_trivial] using hP.dotProduct_mulVec_nonneg v

/-- [Sonnet] Sheet 003 claim 091 AS DISPLAYED: the quantifier shape `¬∀A c ∃Φ (slow)` says nothing about CORRECTNESS, so
it cannot yield a solver.  In an abstract model where every program halts at once and solves nothing, the hypothesis holds
and no correct polynomial program exists. -/
theorem bset_nonconstructive_needs_correctness :
    ∃ (Prog Inst : Type) (size : Inst → ℕ) (time : Prog → Inst → ℕ) (solves : Prog → Inst → Prop),
      ¬ (∀ (A : Prog) (c : ℕ), ∃ Φ : Inst, time A Φ > size Φ ^ c) ∧
      ¬ ∃ (A : Prog) (c : ℕ), ∀ Φ : Inst, solves A Φ ∧ time A Φ ≤ size Φ ^ c := by
  refine ⟨Unit, ℕ, id, fun _ _ => 0, fun _ _ => False, ?_, ?_⟩
  · intro h
    obtain ⟨Φ, hΦ⟩ := h () 0
    simp at hΦ
  · rintro ⟨A, c, h⟩
    exact (h 0).1
