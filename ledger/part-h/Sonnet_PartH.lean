import Mathlib.Tactic

/-!
# Sonnet Part H
H-1: PNP-9 read literally (degree-<=3 truncated absorption, decide SAT iff const term > 0) is wrong in BOTH directions.
     A 6-variable, 18-clause formula with exactly one solution has truncated constant term < 0 (kernel-checked).
H-2: PNP-7 Regime A (all residuals zero, y_ij = y_i y_j) is the scalar box: the clause-energy is affine in each
     coordinate, hence its minimum over the cube is attained at a vertex.
-/
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace SonnetPartH

/-! ## H-1 : exact integer model of the literal PNP-9 -/

abbrev Clause := (Nat × Int) × (Nat × Int) × (Nat × Int)

def pc (m : Nat) : Nat := (List.range 6).countP (fun i => m.testBit i)

def terms (c : Clause) : List (Nat × Int) :=
  let ((a, p), (b, q), (d, r)) := c
  [(0, 7), (2 ^ a, p), (2 ^ b, q), (2 ^ d, r),
   (2 ^ a ||| 2 ^ b, -(p * q)), (2 ^ a ||| 2 ^ d, -(p * r)), (2 ^ b ||| 2 ^ d, -(q * r)),
   (2 ^ a ||| 2 ^ b ||| 2 ^ d, p * q * r)]

/-- one absorption step: multiply by 8*S_c (mod x_i^2 = 1) and truncate to degree <= 3 -/
def step (c : Clause) (P : List Int) : List Int :=
  (List.range 64).map fun nm =>
    if pc nm > 3 then 0 else
    (terms c).foldl (fun acc t =>
      let m := nm ^^^ t.1
      acc + (P.getD m 0) * t.2) 0

def start : List Int := (List.range 64).map fun m => if m = 0 then 1 else 0

def constTrunc (cl : List Clause) : Int := ((cl.foldl (fun P c => step c P) start).getD 0 0)

def sat (cl : List Clause) (a : Nat) : Bool :=
  cl.all fun ((v1, q1), (v2, q2), (v3, q3)) =>
    (decide ((if a.testBit v1 then (1 : Int) else -1) * q1 = 1)) ||
    (decide ((if a.testBit v2 then (1 : Int) else -1) * q2 = 1)) ||
    (decide ((if a.testBit v3 then (1 : Int) else -1) * q3 = 1))

def countSol (cl : List Clause) : Nat := ((List.range 64).filter (sat cl)).length

/-- the 18-clause, 6-variable formula found by the independent Rust search (pnp9check) -/
def F18 : List Clause :=
  [((0,-1),(1,1),(5,1)), ((0,-1),(1,-1),(4,-1)), ((0,-1),(2,-1),(3,1)), ((1,1),(2,1),(3,-1)),
   ((0,1),(1,1),(5,1)), ((0,1),(3,1),(4,1)), ((0,1),(2,-1),(3,-1)), ((0,1),(1,1),(3,1)),
   ((0,-1),(1,-1),(4,1)), ((0,-1),(1,-1),(3,1)), ((0,1),(4,1),(5,1)), ((0,1),(1,-1),(4,-1)),
   ((0,-1),(2,1),(5,-1)), ((0,-1),(2,-1),(3,-1)), ((0,-1),(2,1),(3,1)), ((0,1),(3,1),(4,-1)),
   ((1,-1),(3,1),(4,1)), ((0,1),(3,1),(4,1))]

theorem F18_has_exactly_one_solution : countSol F18 = 1 := by decide +kernel

theorem F18_truncated_constant_negative : constTrunc F18 = -30326082394112 := by decide +kernel

/-- Consequently the literal PNP-9 decision rule (SAT iff constant term > 0) answers "unsatisfiable"
on a formula that has a solution. -/
theorem pnp9_literal_false_negative : countSol F18 = 1 ∧ constTrunc F18 < 0 := by
  refine ⟨F18_has_exactly_one_solution, ?_⟩
  rw [F18_truncated_constant_negative]; norm_num

/-! ## H-2 : multilinear functions on the cube are minimised at vertices -/

section Multilinear
variable {ι : Type*} [DecidableEq ι]

/-- If f is affine in each coordinate separately, then every point of the cube [-1,1]^ι is dominated by
a vertex: some x with all coordinates +-1 and f x <= f y. -/
theorem vertex_dominates (S : Finset ι) (f : (ι → ℝ) → ℝ)
    (haff : ∀ (y : ι → ℝ) (i : ι) (a b t : ℝ), 0 ≤ t → t ≤ 1 →
      f (Function.update y i ((1 - t) * a + t * b)) =
        (1 - t) * f (Function.update y i a) + t * f (Function.update y i b)) :
    ∀ (k : ℕ) (y : ι → ℝ), (∀ i, -1 ≤ y i ∧ y i ≤ 1) →
      (S.filter (fun i => y i ≠ 1 ∧ y i ≠ -1)).card ≤ k →
      ∃ x : ι → ℝ, (∀ i, i ∈ S → x i = 1 ∨ x i = -1) ∧ (∀ i, i ∉ S → x i = y i) ∧ f x ≤ f y := by
  intro k
  induction k with
  | zero =>
    intro y hy hk
    refine ⟨y, ?_, fun _ _ => rfl, le_refl _⟩
    intro i hi
    by_contra h
    push_neg at h
    have : i ∈ S.filter (fun i => y i ≠ 1 ∧ y i ≠ -1) := Finset.mem_filter.mpr ⟨hi, h⟩
    have := Finset.card_pos.mpr ⟨i, this⟩
    omega
  | succ k ih =>
    intro y hy hk
    by_cases hall : ∀ i ∈ S, y i = 1 ∨ y i = -1
    · exact ⟨y, hall, fun _ _ => rfl, le_refl _⟩
    · push_neg at hall
      obtain ⟨i, hiS, hi1, hi2⟩ := hall
      have hlo := (hy i).1
      have hhi := (hy i).2
      -- write y i = (1-t)*(-1) + t*1 with t = (y i + 1)/2
      set t : ℝ := (y i + 1) / 2 with ht
      have ht0 : 0 ≤ t := by rw [ht]; linarith
      have ht1 : t ≤ 1 := by rw [ht]; linarith
      have hyi : y i = (1 - t) * (-1) + t * 1 := by rw [ht]; ring
      have key := haff y i (-1) 1 t ht0 ht1
      rw [← hyi, Function.update_eq_self] at key
      -- f y is a convex combination of f(update y i (-1)) and f(update y i 1)
      have hmin : min (f (Function.update y i (-1))) (f (Function.update y i 1)) ≤ f y := by
        rw [key]
        have h1 : min (f (Function.update y i (-1))) (f (Function.update y i 1)) ≤ f (Function.update y i (-1)) := min_le_left _ _
        have h2 : min (f (Function.update y i (-1))) (f (Function.update y i 1)) ≤ f (Function.update y i 1) := min_le_right _ _
        nlinarith
      -- choose the better endpoint e and recurse
      have hcard : ∀ e : ℝ, (e = 1 ∨ e = -1) →
          (S.filter (fun j => Function.update y i e j ≠ 1 ∧ Function.update y i e j ≠ -1)).card ≤ k := by
        intro e he
        have hsub : S.filter (fun j => Function.update y i e j ≠ 1 ∧ Function.update y i e j ≠ -1) ⊆
            (S.filter (fun j => y j ≠ 1 ∧ y j ≠ -1)).erase i := by
          intro j hj
          rw [Finset.mem_filter] at hj
          rw [Finset.mem_erase, Finset.mem_filter]
          by_cases hji : j = i
          · exfalso
            rw [hji, Function.update_self] at hj
            rcases he with rfl | rfl
            · exact hj.2.1 rfl
            · exact hj.2.2 rfl
          · rw [Function.update_of_ne hji] at hj
            exact ⟨hji, hj.1, hj.2.1, hj.2.2⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hiS, hi1, hi2⟩)] at this
        omega
      have hcube : ∀ e : ℝ, (e = 1 ∨ e = -1) → ∀ j, -1 ≤ Function.update y i e j ∧ Function.update y i e j ≤ 1 := by
        intro e he j
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self]; rcases he with rfl | rfl <;> norm_num
        · simp [Function.update_of_ne hji]; exact hy j
      rcases le_total (f (Function.update y i (-1))) (f (Function.update y i 1)) with hle | hle
      · rw [min_eq_left hle] at hmin
        obtain ⟨x, hx1, hx2, hx3⟩ := ih (Function.update y i (-1)) (hcube (-1) (Or.inr rfl)) (hcard (-1) (Or.inr rfl))
        exact ⟨x, hx1, fun j hj => by rw [hx2 j hj]; exact Function.update_of_ne (fun h => hj (by rw [h]; exact hiS)) _ _, le_trans hx3 hmin⟩
      · rw [min_eq_right hle] at hmin
        obtain ⟨x, hx1, hx2, hx3⟩ := ih (Function.update y i 1) (hcube 1 (Or.inl rfl)) (hcard 1 (Or.inl rfl))
        exact ⟨x, hx1, fun j hj => by rw [hx2 j hj]; exact Function.update_of_ne (fun h => hj (by rw [h]; exact hiS)) _ _, le_trans hx3 hmin⟩

end Multilinear


/-! ## H-2b : clause energy of a strict 3-CNF is affine in each coordinate, hence Regime A = the box -/
section ClauseEnergy
variable {ι κ : Type*} [DecidableEq ι]

/-- violation probability of the clause `c` under the product measure with means `y`:
the clause is violated iff every literal is false; literal j (variable `v c j`, sign `q c j`) is false with
probability `(1 - q c j * y (v c j))/2`. -/
noncomputable def Eprod (C : Finset κ) (v : κ → Fin 3 → ι) (q : κ → Fin 3 → ℝ) (y : ι → ℝ) : ℝ :=
  ∑ c ∈ C, ∏ j : Fin 3, (1 - q c j * y (v c j)) / 2

theorem term_affine (v : Fin 3 → ι) (hinj : Function.Injective v) (q : Fin 3 → ℝ)
    (y : ι → ℝ) (i : ι) (a b t : ℝ) :
    ∏ j : Fin 3, (1 - q j * Function.update y i ((1 - t) * a + t * b) (v j)) / 2 =
      (1 - t) * ∏ j : Fin 3, (1 - q j * Function.update y i a (v j)) / 2 +
      t * ∏ j : Fin 3, (1 - q j * Function.update y i b (v j)) / 2 := by
  simp only [Fin.prod_univ_three, Function.update_apply]
  have h01 : v 0 ≠ v 1 := fun h => by have := hinj h; exact absurd this (by decide)
  have h02 : v 0 ≠ v 2 := fun h => by have := hinj h; exact absurd this (by decide)
  have h12 : v 1 ≠ v 2 := fun h => by have := hinj h; exact absurd this (by decide)
  by_cases e0 : v 0 = i
  · have n1 : v 1 ≠ i := fun h => h01 (e0.trans h.symm)
    have n2 : v 2 ≠ i := fun h => h02 (e0.trans h.symm)
    simp [e0, n1, n2]; ring
  · by_cases e1 : v 1 = i
    · have n2 : v 2 ≠ i := fun h => h12 (e1.trans h.symm)
      simp [e0, e1, n2]; ring
    · by_cases e2 : v 2 = i
      · simp [e0, e1, e2]; ring
      · simp [e0, e1, e2]; ring

theorem Eprod_affine (C : Finset κ) (v : κ → Fin 3 → ι) (hinj : ∀ c, Function.Injective (v c))
    (q : κ → Fin 3 → ℝ) :
    ∀ (y : ι → ℝ) (i : ι) (a b t : ℝ), 0 ≤ t → t ≤ 1 →
      Eprod C v q (Function.update y i ((1 - t) * a + t * b)) =
        (1 - t) * Eprod C v q (Function.update y i a) + t * Eprod C v q (Function.update y i b) := by
  intro y i a b t _ _
  unfold Eprod
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  exact term_affine (v c) (hinj c) (q c) y i a b t

/-- Regime A (every pair/triple moment is the product of singleton moments, i.e. a product measure) gains
nothing over vertices: for every interior point there is a Boolean vertex of no larger total violation
probability.  Minimising the Regime-A energy to 0 is therefore exactly deciding satisfiability. -/
theorem regimeA_is_the_box (S : Finset ι) (C : Finset κ) (v : κ → Fin 3 → ι)
    (hinj : ∀ c, Function.Injective (v c)) (q : κ → Fin 3 → ℝ) (y : ι → ℝ)
    (hy : ∀ i, -1 ≤ y i ∧ y i ≤ 1) :
    ∃ x : ι → ℝ, (∀ i, i ∈ S → x i = 1 ∨ x i = -1) ∧ (∀ i, i ∉ S → x i = y i) ∧
      Eprod C v q x ≤ Eprod C v q y :=
  vertex_dominates S (Eprod C v q) (Eprod_affine C v hinj q) _ y hy le_rfl

end ClauseEnergy

end SonnetPartH
