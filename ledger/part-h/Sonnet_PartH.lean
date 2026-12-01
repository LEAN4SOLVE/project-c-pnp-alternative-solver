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


/-! ## H-3 : residual smallness controls the LP value only up to eps*M/2 (all N), and this is tight up to a constant -/
section ResidualBound
variable {ι κ : Type*} [DecidableEq ι]

/-- Local energy of one clause with literal signs q0 q1 q2, singleton moments a0 a1 a2, pair moments p12 p13 p23
and triple moment p123: the probability of the all-literals-false pattern, (1/8)(1 - sum q a + sum qq p - qqq p123). -/
noncomputable def Eloc (q0 q1 q2 a0 a1 a2 p12 p13 p23 p123 : ℝ) : ℝ :=
  (1 - q0 * a0 - q1 * a1 - q2 * a2 + q0 * q1 * p12 + q0 * q2 * p13 + q1 * q2 * p23 - q0 * q1 * q2 * p123) / 8

/-- Per clause: if every Segre residual (pair: p - a a', triple: p123 - a0 a1 a2) is at most eps in absolute value,
the product (zero-residual) energy exceeds the true local energy by at most eps/2. -/
theorem clause_gap (q0 q1 q2 a0 a1 a2 p12 p13 p23 p123 ε : ℝ)
    (h0 : q0 = 1 ∨ q0 = -1) (h1 : q1 = 1 ∨ q1 = -1) (h2 : q2 = 1 ∨ q2 = -1)
    (r12 : |p12 - a0 * a1| ≤ ε) (r13 : |p13 - a0 * a2| ≤ ε) (r23 : |p23 - a1 * a2| ≤ ε)
    (r123 : |p123 - a0 * a1 * a2| ≤ ε) :
    (1 - q0 * a0) / 2 * ((1 - q1 * a1) / 2) * ((1 - q2 * a2) / 2) ≤
      Eloc q0 q1 q2 a0 a1 a2 p12 p13 p23 p123 + ε / 2 := by
  obtain ⟨l12, u12⟩ := abs_le.mp r12
  obtain ⟨l13, u13⟩ := abs_le.mp r13
  obtain ⟨l23, u23⟩ := abs_le.mp r23
  obtain ⟨l123, u123⟩ := abs_le.mp r123
  unfold Eloc
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    nlinarith [l12, u12, l13, u13, l23, u23, l123, u123]

/-- Total moment energy of a clause family. -/
noncomputable def Emom (C : Finset κ) (v : κ → Fin 3 → ι) (q : κ → Fin 3 → ℝ) (y : ι → ℝ)
    (p12 p13 p23 p123 : κ → ℝ) : ℝ :=
  ∑ c ∈ C, Eloc (q c 0) (q c 1) (q c 2) (y (v c 0)) (y (v c 1)) (y (v c 2)) (p12 c) (p13 c) (p23 c) (p123 c)

/-- LP value versus Boolean optimum.  If every clause of a (strict, distinct-variable) 3-CNF has all four
residuals at most eps, then some Boolean assignment has violation count at most (moment energy) + |C| eps / 2.
So smallness of residuals controls the energy only up to eps*M/2. -/
theorem residual_energy_bound (S : Finset ι) (C : Finset κ) (v : κ → Fin 3 → ι)
    (hinj : ∀ c, Function.Injective (v c)) (q : κ → Fin 3 → ℝ) (hq : ∀ c j, q c j = 1 ∨ q c j = -1)
    (y : ι → ℝ) (hy : ∀ i, -1 ≤ y i ∧ y i ≤ 1) (p12 p13 p23 p123 : κ → ℝ) (ε : ℝ)
    (r12 : ∀ c ∈ C, |p12 c - y (v c 0) * y (v c 1)| ≤ ε)
    (r13 : ∀ c ∈ C, |p13 c - y (v c 0) * y (v c 2)| ≤ ε)
    (r23 : ∀ c ∈ C, |p23 c - y (v c 1) * y (v c 2)| ≤ ε)
    (r123 : ∀ c ∈ C, |p123 c - y (v c 0) * y (v c 1) * y (v c 2)| ≤ ε) :
    ∃ x : ι → ℝ, (∀ i, i ∈ S → x i = 1 ∨ x i = -1) ∧
      Eprod C v q x ≤ Emom C v q y p12 p13 p23 p123 + (C.card : ℝ) * ε / 2 := by
  obtain ⟨x, hx1, _, hx3⟩ := regimeA_is_the_box S C v hinj q y hy
  refine ⟨x, hx1, le_trans hx3 ?_⟩
  unfold Eprod Emom
  have : ∀ c ∈ C, ∏ j : Fin 3, (1 - q c j * y (v c j)) / 2 ≤
      Eloc (q c 0) (q c 1) (q c 2) (y (v c 0)) (y (v c 1)) (y (v c 2)) (p12 c) (p13 c) (p23 c) (p123 c) + ε / 2 := by
    intro c hc
    rw [Fin.prod_univ_three]
    exact clause_gap _ _ _ _ _ _ _ _ _ _ ε (hq c 0) (hq c 1) (hq c 2) (r12 c hc) (r13 c hc) (r23 c hc) (r123 c hc)
  calc ∑ c ∈ C, ∏ j : Fin 3, (1 - q c j * y (v c j)) / 2
      ≤ ∑ c ∈ C, (Eloc (q c 0) (q c 1) (q c 2) (y (v c 0)) (y (v c 1)) (y (v c 2)) (p12 c) (p13 c) (p23 c) (p123 c) + ε / 2) :=
        Finset.sum_le_sum this
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring

/-! Tightness: the local table of the 4-variable example (4 odd-parity-forbidding XOR blocks on the four triples of
{1,2,3,4}, plus one clause forbidding x1=x2=x3=+).  Mass (1-s) on +++ and s/3 on each of +--, -+-, --+. -/

/-- all singleton moments, all pair moments, are 1 - 4s/3; the triple moment is 1; blocks cost 0;
the clause forbidding +++ costs 1 - s. -/
theorem family_point (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 3 / 4) :
    let y : ℝ := 1 - 4 * s / 3
    -- table is a probability distribution
    (0 ≤ 1 - s ∧ 0 ≤ s / 3 ∧ (1 - s) + 3 * (s / 3) = 1) ∧
    -- moments computed from the table
    ((1 - s) * 1 + (s / 3) * (1 + -1 + -1) = y) ∧            -- singleton
    ((1 - s) * 1 + (s / 3) * (-1 + -1 + 1) = y) ∧            -- pair
    ((1 - s) * 1 + (s / 3) * (1 + 1 + 1) = 1) ∧              -- triple (parity +)
    -- residual bounds, all at most 4 s
    |y - y * y| ≤ 4 * s ∧ |1 - y * y * y| ≤ 4 * s ∧
    -- clause energy equals (1/8)(1 + 3y + 3y + 1) = 1 - s
    (1 + 3 * y + 3 * y + 1) / 8 = 1 - s := by
  intro y
  have hy0 : 0 ≤ y := by simp only [y]; linarith
  have hy1 : y ≤ 1 := by simp only [y]; linarith
  refine ⟨⟨by linarith, by linarith, by ring⟩, by simp only [y]; ring, by simp only [y]; ring,
    by ring, ?_, ?_, by simp only [y]; ring⟩
  · have h1y : 1 - y = 4 * s / 3 := by simp only [y]; ring
    have e : y - y * y = y * (1 - y) := by ring
    rw [e, h1y, abs_le]
    constructor
    · nlinarith [mul_nonneg hy0 hs0]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hy1) hs0]
  · have h1y : 1 - y = 4 * s / 3 := by simp only [y]; ring
    have yy : y * y ≤ 1 := by nlinarith
    have e : 1 - y * y * y = (1 - y) * (1 + y + y * y) := by ring
    have pos : 0 ≤ (1 - y) * (1 + y + y * y) := by
      apply mul_nonneg (by linarith) (by nlinarith)
    rw [e, abs_of_nonneg pos, h1y]
    nlinarith [mul_nonneg hs0 (by linarith : (0:ℝ) ≤ 3 - (1 + y + y * y))]

/-- With t disjoint copies (M = 17 t clauses, optimum t, no cross-copy residuals) the deficiency below the
Boolean optimum is t*s while all residuals are at most 4 s = eps: deficiency = eps*M/68. At eps = 1/32 it exceeds
the sign-rounding basin 1/8 as soon as t >= 17 (M >= 289). -/
theorem deficiency_exceeds_basin (t : ℕ) (ht : 17 ≤ t) : (1 : ℝ) / 8 < (t : ℝ) * (1 / 128) := by
  have : (17 : ℝ) ≤ t := by exact_mod_cast ht
  linarith

/-- The 4-variable, 17-clause formula (four parity-forbidding blocks on the triples of {0,1,2,3} and one clause
forbidding +++ on (0,1,2)) has no solution: every vertex violates at least one clause (optimum = 1). -/
def G17 : List Clause :=
  (([(0,1,2), (0,1,3), (0,2,3), (1,2,3)] : List (Nat × Nat × Nat)).flatMap fun (a, b, c) =>
    [((a,1),(b,-1),(c,-1)), ((a,-1),(b,1),(c,-1)), ((a,-1),(b,-1),(c,1)), ((a,1),(b,1),(c,1))]) ++
  [((0,-1),(1,-1),(2,-1))]

theorem G17_length : G17.length = 17 := by decide +kernel

theorem G17_unsat : countSol G17 = 0 := by decide +kernel

end ResidualBound

end SonnetPartH
