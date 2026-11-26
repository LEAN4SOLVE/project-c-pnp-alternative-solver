import Mathlib

/-! # §94 [GPT Astra] Exact sparse escape radius in a degree-three 3-CNF family.

There are three distinct variables per layer. The first clause is the disjunction of
layer zero. Each true variable requires at least one of two successors in the next
layer. Variables are ordered by layer and lane. Each edge triple below lists the
negative parent first and the two positive children next. -/

abbrev NP003LayerRow := Bool × Bool × Bool

def np003LayerWeight (a : NP003LayerRow) : ℕ :=
  (if a.1 then 1 else 0) + (if a.2.1 then 1 else 0) + (if a.2.2 then 1 else 0)

def np003LayerHead (a : NP003LayerRow) : ℕ :=
  if a.1 || a.2.1 || a.2.2 then 0 else 1

def np003LayerGuard (u v w : Bool) : ℕ := if !u || v || w then 0 else 1

def np003LayerEdge (a b : NP003LayerRow) : ℕ :=
  np003LayerGuard a.1 b.1 b.2.1 + np003LayerGuard a.2.1 b.2.1 b.2.2 +
    np003LayerGuard a.2.2 b.2.2 b.1

def np003LayerLinks (a : NP003LayerRow) : List NP003LayerRow → ℕ
  | [] => 0
  | b :: bs => np003LayerEdge a b + np003LayerLinks b bs

def np003LayerMass : List NP003LayerRow → ℕ
  | [] => 0
  | b :: bs => np003LayerWeight b + np003LayerMass bs

def np003LayerViolations (a : NP003LayerRow) (bs : List NP003LayerRow) : ℕ :=
  np003LayerHead a + np003LayerLinks a bs

theorem np003_layer_head_active (a : NP003LayerRow) :
    np003LayerHead a = 0 → 0 < np003LayerWeight a := by
  rcases a with ⟨x, y, z⟩
  cases x <;> cases y <;> cases z <;> decide

theorem np003_layer_propagates (a b : NP003LayerRow) :
    0 < np003LayerWeight a → np003LayerEdge a b = 0 → 0 < np003LayerWeight b := by
  rcases a with ⟨x, y, z⟩
  rcases b with ⟨u, v, w⟩
  cases x <;> cases y <;> cases z <;> cases u <;> cases v <;> cases w <;> decide

theorem np003_layer_path_lower (a : NP003LayerRow) (bs : List NP003LayerRow)
    (ha : 0 < np003LayerWeight a) (hz : np003LayerLinks a bs = 0) :
    bs.length + 1 ≤ np003LayerWeight a + np003LayerMass bs := by
  induction bs generalizing a with
  | nil =>
    simp only [List.length_nil, np003LayerMass, Nat.add_zero, Nat.zero_add]
    omega
  | cons b bs ih =>
    change np003LayerEdge a b + np003LayerLinks b bs = 0 at hz
    have hb := np003_layer_propagates a b ha (by omega)
    have lower := ih b hb (by omega)
    simp only [List.length_cons, np003LayerMass]
    omega

theorem np003_layer_uniform (a : NP003LayerRow) (h : ℕ) :
    np003LayerLinks a (List.replicate h a) = h * np003LayerEdge a a ∧
    np003LayerMass (List.replicate h a) = h * np003LayerWeight a := by
  induction h with
  | zero => simp [np003LayerLinks, np003LayerMass]
  | succ h ih =>
    simp only [List.replicate_succ, np003LayerLinks, np003LayerMass, ih.1, ih.2, Nat.succ_mul]
    constructor <;> omega

/-- The corner violates one clause. Every assignment of weight at most h still violates
    a clause, and the fixed first lane gives a satisfying assignment of weight h+1. -/
theorem np003_layered_escape_radius (h : ℕ) :
    let zero : NP003LayerRow := (false, false, false)
    let path : NP003LayerRow := (true, false, false)
    np003LayerViolations zero (List.replicate h zero) = 1 ∧
    (∀ (a : NP003LayerRow) (bs : List NP003LayerRow), bs.length = h → np003LayerWeight a + np003LayerMass bs ≤ h →
      1 ≤ np003LayerViolations a bs) ∧
    np003LayerViolations path (List.replicate h path) = 0 ∧
    np003LayerWeight path + np003LayerMass (List.replicate h path) = h + 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [np003LayerViolations, (np003_layer_uniform _ h).1, np003LayerHead,
      np003LayerEdge, np003LayerGuard]
  · intro a bs len budget
    by_contra! bad
    change np003LayerHead a + np003LayerLinks a bs < 1 at bad
    have ha := np003_layer_head_active a (by omega)
    have bound := np003_layer_path_lower a bs ha (by omega)
    omega
  · simp [np003LayerViolations, (np003_layer_uniform _ h).1, np003LayerHead,
      np003LayerEdge, np003LayerGuard]
  · simp [np003LayerWeight, (np003_layer_uniform _ h).2, Nat.add_comm]

/-- Flatten the three parent/child clauses of one transition in evaluation order. -/
def np003LayerVarsStep (k : ℕ) : List (ℕ × Fin 3) :=
  [(k, 0), (k+1, 0), (k+1, 1), (k, 1), (k+1, 1), (k+1, 2),
   (k, 2), (k+1, 2), (k+1, 0)]

def np003LayerVars : ℕ → List (ℕ × Fin 3)
  | 0 => [(0, 0), (0, 1), (0, 2)]
  | h + 1 => np003LayerVars h ++ np003LayerVarsStep h

theorem np003_layer_step_count (k l : ℕ) (i : Fin 3) :
    (np003LayerVarsStep k).count (l, i) =
      (if k = l then 1 else 0) + (if k+1 = l then 2 else 0) := by
  by_cases a : k = l <;> by_cases b : k+1 = l <;> fin_cases i <;>
    simp_all [np003LayerVarsStep, List.count_cons, beq_iff_eq]

theorem np003_layer_occurrence_count (h l : ℕ) (i : Fin 3) :
    (np003LayerVars h).count (l, i) =
      (if l = 0 then 1 else 0) + (if l < h then 1 else 0) +
        (if 0 < l ∧ l ≤ h then 2 else 0) := by
  induction h with
  | zero =>
    by_cases z : l = 0
    · subst l; fin_cases i <;> decide
    · fin_cases i <;> simp_all [np003LayerVars, List.count_cons, beq_iff_eq, Ne.symm z]
  | succ h ih =>
    rw [np003LayerVars, List.count_append, ih, np003_layer_step_count]
    split_ifs <;> omega

theorem np003_layer_degree_three (h l : ℕ) (i : Fin 3) :
    (np003LayerVars h).count (l, i) ≤ 3 := by
  rw [np003_layer_occurrence_count]
  split_ifs <;> omega

theorem np003_layer_literal_slots (h : ℕ) :
    (np003LayerVars h).length = 3 * (1 + 3 * h) := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [np003LayerVars, List.length_append, ih]
    change 3 * (1 + 3 * h) + 9 = 3 * (1 + 3 * (h + 1))
    omega

/-- For a real move on a corner face, use the finite distribution from Boolean
    rounding. Every positive-mass vertex agrees with unchanged coordinates. -/
theorem np003_layer_expected_barrier {ι : Type*} [Fintype ι] (h : ℕ)
    (p : ι → ℝ) (hp : ∀ j, 0 ≤ p j) (hprob : ∑ j, p j = 1)
    (a : ι → NP003LayerRow) (bs : ι → List NP003LayerRow)
    (hlen : ∀ j, (bs j).length = h)
    (hsupport : ∀ j, 0 < p j → np003LayerWeight (a j) + np003LayerMass (bs j) ≤ h) :
    1 ≤ ∑ j, p j * (np003LayerViolations (a j) (bs j) : ℝ) := by
  rw [← hprob]
  apply Finset.sum_le_sum
  intro j _
  by_cases zero : p j = 0
  · simp [zero]
  · have pos := lt_of_le_of_ne (hp j) (Ne.symm zero)
    have lower := (np003_layered_escape_radius h).2.1 (a j) (bs j) (hlen j) (hsupport j pos)
    have realLower : (1 : ℝ) ≤ (np003LayerViolations (a j) (bs j) : ℝ) := by exact_mod_cast lower
    nlinarith [mul_nonneg (hp j) (sub_nonneg.mpr realLower)]
