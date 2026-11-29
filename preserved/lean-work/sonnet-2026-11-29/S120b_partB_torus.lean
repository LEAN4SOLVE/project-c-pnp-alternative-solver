/-! # §120 part B: the toroidal lift, for every width, every formula (claims 108-112, 102, 109) -/
section Torus
open Finset

/-- width-`K` product clause energy with polarities `q` on variables `w`. -/
def s120_E {N K : ℕ} (q : Fin K → ℝ) (w : Fin K → Fin N) (x : Fin N → ℝ) : ℝ :=
  ∏ k, (1 - q k * x (w k)) / 2

/-- the product over the other slots. -/
def s120_D {N K : ℕ} (q : Fin K → ℝ) (w : Fin K → Fin N) (x : Fin N → ℝ) (k : Fin K) : ℝ :=
  ∏ k' ∈ Finset.univ.erase k, (1 - q k' * x (w k')) / 2

theorem s120_E_update_slot {N K : ℕ} (q : Fin K → ℝ) (w : Fin K → Fin N) (hw : Function.Injective w)
    (x : Fin N → ℝ) (k : Fin K) (c : ℝ) :
    s120_E q w (Function.update x (w k) c) = (1 - q k * c) / 2 * s120_D q w x k := by
  unfold s120_E s120_D
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun k' hk' => ?_
    have : w k' ≠ w k := fun h => (Finset.ne_of_mem_erase hk') (hw h)
    simp [Function.update_of_ne this]

theorem s120_E_update_off {N K : ℕ} (q : Fin K → ℝ) (w : Fin K → Fin N) (x : Fin N → ℝ) (i : Fin N)
    (hi : ∀ k, w k ≠ i) (c : ℝ) : s120_E q w (Function.update x i c) = s120_E q w x := by
  unfold s120_E
  refine Finset.prod_congr rfl fun k _ => ?_
  simp [Function.update_of_ne (hi k)]

/-- Claims 109-110 for one clause slot, valid at EVERY angle (the clause is multilinear, so the
`sin² · ∂²C/∂x_i²` term vanishes): `d/dθ = (q sin θ / 2) D` and `d²/dθ² = (q cos θ / 2) D`. -/
theorem s120_theta_first (q D t : ℝ) :
    HasDerivAt (fun t => (1 - q * Real.cos t) / 2 * D) (q * Real.sin t / 2 * D) t := by
  have h := ((((hasDerivAt_const t (1:ℝ)).sub ((Real.hasDerivAt_cos t).const_mul q)).div_const 2).mul_const D)
  convert h using 1
  ring

theorem s120_theta_second (q D t : ℝ) :
    HasDerivAt (fun t => q * Real.sin t / 2 * D) (q * Real.cos t / 2 * D) t := by
  have h := ((((Real.hasDerivAt_sin t).const_mul q).div_const 2).mul_const D)
  convert h using 1

/-- Claim 109: every Boolean corner (`sin θ = 0`) is an exact critical point of the lifted clause. -/
theorem s120_corner_critical (q D t : ℝ) (ht : Real.sin t = 0) :
    q * Real.sin t / 2 * D = 0 := by rw [ht]; ring

/-- the angular curvature of slot `k` of a clause: `(1/2)(q x) ∏_{k'≠k} d_{k'}`. -/
def s120_curv {N K : ℕ} (q : Fin K → ℝ) (w : Fin K → Fin N) (x : Fin N → ℝ) (k : Fin K) : ℝ :=
  (q k * x (w k)) / 2 * s120_D q w x k

/-- the lifted clause along one angle: for an injective variable list, the energy along `θ_i`
is exactly `(1 - q cos t)/2 · D` for the slot carrying `i`, and constant otherwise. -/
theorem s120_clause_angle {N K : ℕ} (q : Fin K → ℝ) (w : Fin K → Fin N) (hw : Function.Injective w)
    (θ : Fin N → ℝ) (k : Fin K) (t : ℝ) :
    s120_E q w (fun j => Real.cos (Function.update θ (w k) t j))
      = (1 - q k * Real.cos t) / 2 * s120_D q w (fun j => Real.cos (θ j)) k := by
  have : (fun j => Real.cos (Function.update θ (w k) t j))
      = Function.update (fun j => Real.cos (θ j)) (w k) (Real.cos t) := by
    funext j
    by_cases h : j = w k
    · subst h; simp
    · simp [Function.update_of_ne h]
  rw [this, s120_E_update_slot q w hw]

/-- Claim 110, for every slot, every angle: second angular derivative `= (q cos θ_i / 2) D = curvature`. -/
theorem s120_claim110 {N K : ℕ} (q : Fin K → ℝ) (w : Fin K → Fin N) (hw : Function.Injective w)
    (θ : Fin N → ℝ) (k : Fin K) :
    (∀ t, HasDerivAt (fun t => s120_E q w (fun j => Real.cos (Function.update θ (w k) t j)))
        (q k * Real.sin t / 2 * s120_D q w (fun j => Real.cos (θ j)) k) t) ∧
    (∀ t, HasDerivAt (fun t => q k * Real.sin t / 2 * s120_D q w (fun j => Real.cos (θ j)) k)
        (q k * Real.cos t / 2 * s120_D q w (fun j => Real.cos (θ j)) k) t) ∧
    q k * Real.cos (θ (w k)) / 2 * s120_D q w (fun j => Real.cos (θ j)) k
      = s120_curv q w (fun j => Real.cos (θ j)) k := by
  refine ⟨fun t => ?_, fun t => s120_theta_second _ _ t, ?_⟩
  · have e : (fun t => s120_E q w (fun j => Real.cos (Function.update θ (w k) t j)))
        = fun t => (1 - q k * Real.cos t) / 2 * s120_D q w (fun j => Real.cos (θ j)) k := by
      funext t; exact s120_clause_angle q w hw θ k t
    rw [e]; exact s120_theta_first _ _ t
  · unfold s120_curv; ring

/-- the clause does not depend on `θ_i` at all when `i` is not one of its variables. -/
theorem s120_clause_angle_off {N K : ℕ} (q : Fin K → ℝ) (w : Fin K → Fin N) (θ : Fin N → ℝ)
    (i : Fin N) (hi : ∀ k, w k ≠ i) (t : ℝ) :
    s120_E q w (fun j => Real.cos (Function.update θ i t j)) = s120_E q w (fun j => Real.cos (θ j)) := by
  have : (fun j => Real.cos (Function.update θ i t j))
      = Function.update (fun j => Real.cos (θ j)) i (Real.cos t) := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [Function.update_of_ne h]
  rw [this, s120_E_update_off q w _ i hi]

/-! ### Boolean corners: the curvature table (claims 111, 112) -/

/-- at a spin point, a slot's curvature is `(q x)/2 · ∏_{others} (1 - q x)/2`. -/
theorem s120_curv_all_violated {N K : ℕ} (q : Fin K → ℝ) (w : Fin K → Fin N) (x : Fin N → ℝ)
    (hv : ∀ k, q k * x (w k) = -1) (k : Fin K) : s120_curv q w x k = -(1/2) := by
  unfold s120_curv s120_D
  have : ∀ k' ∈ Finset.univ.erase k, (1 - q k' * x (w k')) / 2 = 1 := by
    intro k' _; rw [hv k']; norm_num
  rw [Finset.prod_congr rfl this, hv k]; simp; norm_num

theorem s120_curv_unique {N K : ℕ} (q : Fin K → ℝ) (w : Fin K → Fin N) (x : Fin N → ℝ) (k : Fin K)
    (hk : q k * x (w k) = 1) (ho : ∀ k', k' ≠ k → q k' * x (w k') = -1) :
    s120_curv q w x k = 1 / 2 := by
  unfold s120_curv s120_D
  have : ∀ k' ∈ Finset.univ.erase k, (1 - q k' * x (w k')) / 2 = 1 := by
    intro k' hk'; rw [ho k' (Finset.ne_of_mem_erase hk')]; norm_num
  rw [Finset.prod_congr rfl this, hk]; simp

/-- another slot `k'` is satisfied (`q x = 1`), spin values: the factor `(1 - q x)/2` is 0, so the curvature of every other slot is `0`. -/
theorem s120_curv_zero_of_other_sat {N K : ℕ} (q : Fin K → ℝ) (w : Fin K → Fin N) (x : Fin N → ℝ)
    (k k' : Fin K) (hne : k' ≠ k) (hs : q k' * x (w k') = 1) : s120_curv q w x k = 0 := by
  unfold s120_curv s120_D
  have : ∏ j ∈ Finset.univ.erase k, (1 - q j * x (w j)) / 2 = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩) (by rw [hs]; norm_num)
  rw [this]; ring

/-- at a spin point every slot's curvature is `≤ 1/2`, and `≤ 0` unless that slot is the unique satisfied one. -/
theorem s120_curv_le {N K : ℕ} (q : Fin K → ℝ) (w : Fin K → Fin N) (x : Fin N → ℝ) (k : Fin K)
    (hspin : ∀ j, q j * x (w j) = 1 ∨ q j * x (w j) = -1) :
    s120_curv q w x k ≤ 1 / 2 ∧
    (¬ (q k * x (w k) = 1 ∧ ∀ k', k' ≠ k → q k' * x (w k') = -1) → s120_curv q w x k ≤ 0) := by
  by_cases huniq : q k * x (w k) = 1 ∧ ∀ k', k' ≠ k → q k' * x (w k') = -1
  · exact ⟨by rw [s120_curv_unique q w x k huniq.1 huniq.2], fun h => absurd huniq h⟩
  · have h0 : s120_curv q w x k ≤ 0 := by
      by_cases hother : ∃ k', k' ≠ k ∧ q k' * x (w k') = 1
      · obtain ⟨k', hne, hs⟩ := hother
        rw [s120_curv_zero_of_other_sat q w x k k' hne hs]
      · have hoth : ∀ k', k' ≠ k → q k' * x (w k') = -1 := fun k' hk' =>
          (hspin k').resolve_left (fun h => hother ⟨k', hk', h⟩)
        have hk : q k * x (w k) = -1 := (hspin k).resolve_left (fun h => huniq ⟨h, hoth⟩)
        have hall : ∀ j, q j * x (w j) = -1 := fun j => by
          by_cases hj : j = k
          · subst hj; exact hk
          · exact hoth j hj
        rw [s120_curv_all_violated q w x hall k]; norm_num
    exact ⟨by linarith, fun _ => h0⟩

/-! ### Whole formulas (every width `K`, every number of clauses and variables) -/
open Classical in
/-- the weighted angular curvature of `V = Σ_j wt_j E_j` in the coordinate `i`, at the point `x`. -/
def s120_Vcurv {N M K : ℕ} (wt : Fin M → ℝ) (q : Fin M → Fin K → ℝ) (w : Fin M → Fin K → Fin N)
    (x : Fin N → ℝ) (i : Fin N) : ℝ :=
  ∑ j, wt j * ∑ k, if w j k = i then s120_curv (q j) (w j) x k else 0

open Classical in
/-- slot `k` of clause `j` is the UNIQUE satisfied literal at `x`. -/
def s120_uniq {N M K : ℕ} (q : Fin M → Fin K → ℝ) (w : Fin M → Fin K → Fin N) (x : Fin N → ℝ)
    (j : Fin M) (k : Fin K) : Prop :=
  q j k * x (w j k) = 1 ∧ ∀ k', k' ≠ k → q j k' * x (w j k') = -1

open Classical in
/-- `A_nbr` of the sheet, counted per (violated-clause variable, neighbour slot): the total weight of the
other clauses, each time one of their uniquely satisfied slots sits on a variable of the violated clause `j₀`. -/
def s120_Anbr {N M K : ℕ} (wt : Fin M → ℝ) (q : Fin M → Fin K → ℝ) (w : Fin M → Fin K → Fin N)
    (x : Fin N → ℝ) (j₀ : Fin M) : ℝ :=
  ∑ j ∈ Finset.univ.erase j₀, wt j * ∑ k, ∑ k', if (w j k' = w j₀ k ∧ s120_uniq q w x j k') then (1:ℝ) else 0

open Classical in
/-- CLAIMS 111, 112, 102 for ANY formula (any `K`, `M`, `N`): at a Boolean corner, the sum over the `K`
variables of a violated clause `j₀` of the weighted angular curvature of `V` is at most
`-(K/2) a_{j₀} + (1/2) A_nbr`. -/
theorem s120_unpinning_trace {N M K : ℕ} (wt : Fin M → ℝ) (hwt : ∀ j, 0 ≤ wt j)
    (q : Fin M → Fin K → ℝ) (w : Fin M → Fin K → Fin N) (x : Fin N → ℝ)
    (hspin : ∀ j k, q j k * x (w j k) = 1 ∨ q j k * x (w j k) = -1)
    (j₀ : Fin M) (hviol : ∀ k, q j₀ k * x (w j₀ k) = -1) (hinj : Function.Injective (w j₀)) :
    ∑ k, s120_Vcurv wt q w x (w j₀ k) ≤ -((K : ℝ) / 2) * wt j₀ + (1 / 2) * s120_Anbr wt q w x j₀ := by
  unfold s120_Vcurv s120_Anbr
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsplit : ∀ f : Fin M → ℝ, ∑ j, f j = f j₀ + ∑ j ∈ Finset.univ.erase j₀, f j := fun f =>
    (Finset.add_sum_erase _ _ (Finset.mem_univ j₀)).symm
  rw [hsplit]
  have h0 : ∑ k, ∑ k', wt j₀ * (if w j₀ k' = w j₀ k then s120_curv (q j₀) (w j₀) x k' else 0)
      = -((K : ℝ) / 2) * wt j₀ := by
    have : ∀ k, ∑ k', wt j₀ * (if w j₀ k' = w j₀ k then s120_curv (q j₀) (w j₀) x k' else 0)
        = wt j₀ * (-(1/2)) := by
      intro k
      rw [Finset.sum_eq_single k]
      · simp [s120_curv_all_violated (q j₀) (w j₀) x hviol k]
      · intro k' _ hk'
        have : w j₀ k' ≠ w j₀ k := fun h => hk' (hinj h)
        simp [this]
      · simp
    simp_rw [this]
    simp
    ring
  rw [h0]
  have h1 : ∑ j ∈ Finset.univ.erase j₀, ∑ k, ∑ k',
        wt j * (if w j k' = w j₀ k then s120_curv (q j) (w j) x k' else 0)
      ≤ ∑ j ∈ Finset.univ.erase j₀, ∑ k, ∑ k',
        1 / 2 * (wt j * (if (w j k' = w j₀ k ∧ s120_uniq q w x j k') then (1:ℝ) else 0)) := by
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun k' _ => ?_
    by_cases hm : w j k' = w j₀ k
    · obtain ⟨hc1, hc2⟩ := s120_curv_le (q j) (w j) x k' (fun l => hspin j l)
      rw [if_pos hm]
      by_cases hu : s120_uniq q w x j k'
      · rw [if_pos ⟨hm, hu⟩]
        nlinarith [hwt j]
      · rw [if_neg (fun h => hu h.2)]
        have := hc2 hu
        nlinarith [hwt j]
    · rw [if_neg hm, if_neg (fun h => hm h.1)]; simp
  linarith

/-- the threshold of Claim 102 for any width: if the violated clause outweighs `A_nbr / K`, the sum of the
curvatures over its variables is strictly negative. -/
theorem s120_unpinning_threshold {N M K : ℕ} (hK : 0 < K) (wt : Fin M → ℝ) (hwt : ∀ j, 0 ≤ wt j)
    (q : Fin M → Fin K → ℝ) (w : Fin M → Fin K → Fin N) (x : Fin N → ℝ)
    (hspin : ∀ j k, q j k * x (w j k) = 1 ∨ q j k * x (w j k) = -1)
    (j₀ : Fin M) (hviol : ∀ k, q j₀ k * x (w j₀ k) = -1) (hinj : Function.Injective (w j₀))
    (h : (1 / (K:ℝ)) * s120_Anbr wt q w x j₀ < wt j₀) :
    ∑ k, s120_Vcurv wt q w x (w j₀ k) < 0 := by
  have h1 := s120_unpinning_trace wt hwt q w x hspin j₀ hviol hinj
  have hKpos : (0:ℝ) < K := by exact_mod_cast hK
  have h2 : s120_Anbr wt q w x j₀ < (K:ℝ) * wt j₀ := by
    have := mul_lt_mul_of_pos_left h hKpos
    rwa [← mul_assoc, mul_one_div_cancel hKpos.ne', one_mul] at this
  linarith

set_option maxHeartbeats 800000 in
open Classical in
/-- the true angular derivatives of the whole potential `V = Σ_j wt_j E_j(cos θ)` along `θ_i`, for formulas whose
clauses have distinct variables: first derivative `Σ wt (q sin/2) D`, second `Σ wt (q cos/2) D`; at a Boolean corner
the second is exactly `s120_Vcurv`. -/
theorem s120_V_angular {N M K : ℕ} (wt : Fin M → ℝ) (q : Fin M → Fin K → ℝ) (w : Fin M → Fin K → Fin N)
    (hw : ∀ j, Function.Injective (w j)) (θ : Fin N → ℝ) (i : Fin N) :
    (∀ t, HasDerivAt (fun t => ∑ j, wt j * s120_E (q j) (w j) (fun l => Real.cos (Function.update θ i t l)))
      (∑ j, wt j * ∑ k, if w j k = i then q j k * Real.sin t / 2 * s120_D (q j) (w j) (fun l => Real.cos (θ l)) k else 0) t) ∧
    (∀ t, HasDerivAt (fun t => ∑ j, wt j * ∑ k, if w j k = i then q j k * Real.sin t / 2 * s120_D (q j) (w j) (fun l => Real.cos (θ l)) k else 0)
      (∑ j, wt j * ∑ k, if w j k = i then q j k * Real.cos t / 2 * s120_D (q j) (w j) (fun l => Real.cos (θ l)) k else 0) t) ∧
    (∑ j, wt j * ∑ k, if w j k = i then q j k * Real.cos (θ i) / 2 * s120_D (q j) (w j) (fun l => Real.cos (θ l)) k else 0)
      = s120_Vcurv wt q w (fun l => Real.cos (θ l)) i := by
  have clause : ∀ j, (∀ t, HasDerivAt (fun t => s120_E (q j) (w j) (fun l => Real.cos (Function.update θ i t l)))
        (∑ k, if w j k = i then q j k * Real.sin t / 2 * s120_D (q j) (w j) (fun l => Real.cos (θ l)) k else 0) t) ∧
      (∀ t, HasDerivAt (fun t => ∑ k, if w j k = i then q j k * Real.sin t / 2 * s120_D (q j) (w j) (fun l => Real.cos (θ l)) k else 0)
        (∑ k, if w j k = i then q j k * Real.cos t / 2 * s120_D (q j) (w j) (fun l => Real.cos (θ l)) k else 0) t) := by
    intro j
    by_cases hex : ∃ k, w j k = i
    · obtain ⟨k0, hk0⟩ := hex
      have hsum : ∀ (f : Fin K → ℝ), (∑ k, if w j k = i then f k else 0) = f k0 := by
        intro f
        rw [Finset.sum_eq_single k0]
        · simp [hk0]
        · intro k _ hk
          have : w j k ≠ i := fun h => hk ((hw j) (h.trans hk0.symm))
          simp [this]
        · simp
      subst hk0
      obtain ⟨h1, h2, -⟩ := s120_claim110 (q j) (w j) (hw j) θ k0
      refine ⟨fun t => ?_, fun t => ?_⟩
      · simp_rw [hsum]; exact h1 t
      · simp_rw [hsum]; exact h2 t
    · push Not at hex
      refine ⟨fun t => ?_, fun t => ?_⟩
      · have e : (fun t => s120_E (q j) (w j) (fun l => Real.cos (Function.update θ i t l)))
            = fun _ => s120_E (q j) (w j) (fun l => Real.cos (θ l)) := by
          funext t; exact s120_clause_angle_off (q j) (w j) θ i hex t
        rw [e]
        have : (∑ k, if w j k = i then q j k * Real.sin t / 2 * s120_D (q j) (w j) (fun l => Real.cos (θ l)) k else 0) = 0 := by
          simp [hex]
        rw [this]; exact hasDerivAt_const _ _
      · simp [hex]; exact hasDerivAt_const _ _
  refine ⟨fun t => ?_, fun t => ?_, ?_⟩
  · exact HasDerivAt.fun_sum fun j _ => ((clause j).1 t).const_mul (wt j)
  · exact HasDerivAt.fun_sum fun j _ => ((clause j).2 t).const_mul (wt j)
  · unfold s120_Vcurv
    refine Finset.sum_congr rfl fun j _ => ?_
    refine congrArg (wt j * ·) ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : w j k = i
    · subst h; simp only [if_true]; unfold s120_curv; ring
    · simp [h]
end Torus
