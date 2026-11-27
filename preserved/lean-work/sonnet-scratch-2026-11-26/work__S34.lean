import Mathenv.PC
open Real
noncomputable section

/-! # §34  [Sonnet] CLAIM 009 — a formal DPLL model (branching with conflict pruning): correctness and the `2^(n+1)` node bound

CLAIM 009 contrasts a branching search tree with the continuous flow.  Here is the branching side as a Lean
program: depth-first search that fixes variables `0, 1, …` in order and abandons a node as soon as some clause whose
three variables are all fixed is falsified.  `dpll_correct` (all `n`, `m`) says it decides satisfiability;
`dpll_nodes_bound` says the tree has at most `2^(n+1) - 1` nodes — the exponential worst case that the sheet
contrasts with.  (Unit propagation and clause learning only prune this tree further; they are not modelled.) -/

section DPLLModel

/-- all three variables of the clause are among the first `k` and the clause fails under `x`. -/
def Clause3.conflictAt {n : ℕ} (c : Clause3 n) (k : ℕ) (x : Fin n → Bool) : Prop :=
  (∀ i, (c.1 i : ℕ) < k) ∧ ¬ c.holds x

def Formula3.conflictAt {n m : ℕ} (F : Formula3 n m) (k : ℕ) (x : Fin n → Bool) : Prop :=
  ∃ j, (F j).conflictAt k x

instance {n m : ℕ} (F : Formula3 n m) (k : ℕ) (x : Fin n → Bool) : Decidable (F.conflictAt k x) := by
  unfold Formula3.conflictAt Clause3.conflictAt; infer_instance

/-- DPLL search with `d` levels of fuel left, `k` variables already fixed (those of index `< k`), current assignment `x`.
    Returns (a solution below this node exists, number of nodes visited). -/
def dpllAux {n m : ℕ} (F : Formula3 n m) : ℕ → ℕ → (Fin n → Bool) → Bool × ℕ
  | 0, k, x => (decide (¬ F.conflictAt k x), 1)
  | d + 1, k, x =>
    if F.conflictAt k x then (false, 1)
    else if h : k < n then
      let a := dpllAux F d (k + 1) (Function.update x ⟨k, h⟩ false)
      let b := dpllAux F d (k + 1) (Function.update x ⟨k, h⟩ true)
      (a.1 || b.1, 1 + a.2 + b.2)
    else (true, 1)

/-- The DPLL decision procedure: start from the all-false assignment with nothing fixed. -/
def dpll {n m : ℕ} (F : Formula3 n m) : Bool × ℕ := dpllAux F n 0 (fun _ => false)

theorem Clause3.holds_congr {n : ℕ} (c : Clause3 n) {k : ℕ} (hk : ∀ i, (c.1 i : ℕ) < k) {x y : Fin n → Bool}
    (hxy : ∀ i : Fin n, (i : ℕ) < k → y i = x i) : c.holds y ↔ c.holds x := by
  unfold Clause3.holds
  constructor <;> rintro ⟨i, hi⟩ <;> refine ⟨i, ?_⟩
  · rw [← hxy _ (hk i)]; exact hi
  · rw [hxy _ (hk i)]; exact hi

theorem Clause3.idx_lt {n : ℕ} (c : Clause3 n) (i : Fin 3) : (c.1 i : ℕ) < n := (c.1 i).2

theorem agree_succ_update {n k : ℕ} (hk : k < n) (x y : Fin n → Bool) (v : Bool) :
    (∀ i : Fin n, (i : ℕ) < k + 1 → y i = Function.update x ⟨k, hk⟩ v i) ↔
      ((∀ i : Fin n, (i : ℕ) < k → y i = x i) ∧ y ⟨k, hk⟩ = v) := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · have h1 := h i (by omega)
      have hne : i ≠ ⟨k, hk⟩ := fun e => by have := congrArg Fin.val e; simp at this; omega
      rw [h1, Function.update_of_ne hne]
    · have h1 := h ⟨k, hk⟩ (by simp)
      simpa using h1
  · rintro ⟨h1, h2⟩ i hi
    by_cases e : i = ⟨k, hk⟩
    · subst e; simpa using h2
    · rw [Function.update_of_ne e]
      apply h1
      have : (i : ℕ) ≠ k := fun h => e (Fin.ext h)
      omega

theorem dpllAux_correct {n m : ℕ} (F : Formula3 n m) :
    ∀ (d k : ℕ) (x : Fin n → Bool), k + d = n →
      ((dpllAux F d k x).1 = true ↔ ∃ y, F.satBy y ∧ ∀ i : Fin n, (i : ℕ) < k → y i = x i) := by
  intro d
  induction d with
  | zero =>
    intro k x hk
    have hkn : k = n := by omega
    subst hkn
    simp only [dpllAux, decide_eq_true_eq]
    constructor
    · intro hc
      refine ⟨x, fun j => ?_, fun _ _ => rfl⟩
      by_contra hj
      exact hc ⟨j, ⟨fun i => (F j).idx_lt i, hj⟩⟩
    · rintro ⟨y, hy, hxy⟩ ⟨j, -, hj⟩
      apply hj
      have : y = x := funext fun i => hxy i i.2
      subst this
      exact hy j
  | succ d ih =>
    intro k x hk
    have hk' : k < n := by omega
    by_cases hc : F.conflictAt k x
    · simp only [dpllAux, hc, ite_true, Bool.false_eq_true, false_iff]
      rintro ⟨y, hy, hxy⟩
      obtain ⟨j, hj1, hj2⟩ := hc
      exact hj2 ((Clause3.holds_congr (F j) hj1 hxy).1 (hy j))
    · simp only [dpllAux, hc, ite_false, hk', dite_true, Bool.or_eq_true]
      rw [ih (k + 1) (Function.update x ⟨k, hk'⟩ false) (by omega),
        ih (k + 1) (Function.update x ⟨k, hk'⟩ true) (by omega)]
      simp only [agree_succ_update]
      constructor
      · rintro (⟨y, hy, h1, -⟩ | ⟨y, hy, h1, -⟩) <;> exact ⟨y, hy, h1⟩
      · rintro ⟨y, hy, h1⟩
        cases hyk : y ⟨k, hk'⟩
        · exact Or.inl ⟨y, hy, h1, hyk⟩
        · exact Or.inr ⟨y, hy, h1, hyk⟩

/-- CLAIM 009 (decision): DPLL decides satisfiability of every 3-CNF, for all `n`, `m`. -/
theorem dpll_correct {n m : ℕ} (F : Formula3 n m) : (dpll F).1 = true ↔ F.satisfiable := by
  unfold dpll Formula3.satisfiable
  rw [dpllAux_correct F n 0 (fun _ => false) (by omega)]
  constructor
  · rintro ⟨y, hy, -⟩; exact ⟨y, hy⟩
  · rintro ⟨y, hy⟩; exact ⟨y, hy, fun i hi => by omega⟩

theorem dpllAux_nodes_le {n m : ℕ} (F : Formula3 n m) :
    ∀ (d k : ℕ) (x : Fin n → Bool), (dpllAux F d k x).2 + 1 ≤ 2 ^ (d + 1) := by
  intro d
  induction d with
  | zero => intro k x; simp [dpllAux]
  | succ d ih =>
    intro k x
    have h2 : 2 ≤ 2 ^ (d + 1 + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (d + 1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hp : 2 ^ (d + 1 + 1) = 2 * 2 ^ (d + 1) := by rw [pow_succ]; ring
    by_cases hc : F.conflictAt k x
    · simp only [dpllAux, hc, ite_true]; omega
    · by_cases hk : k < n
      · simp only [dpllAux, hc, ite_false, hk, dite_true]
        have a1 := ih (k + 1) (Function.update x ⟨k, hk⟩ false)
        have b1 := ih (k + 1) (Function.update x ⟨k, hk⟩ true)
        omega
      · simp only [dpllAux, hc, ite_false, hk, dite_false]; omega

/-- CLAIM 009 (cost): the DPLL tree has at most `2^(n+1) - 1` nodes — the exponential worst case. -/
theorem dpll_nodes_bound {n m : ℕ} (F : Formula3 n m) : (dpll F).2 + 1 ≤ 2 ^ (n + 1) :=
  dpllAux_nodes_le F n 0 _

/-- CLAIM 009: the search tree on an unsatisfiable formula returns `false` (it must exhaust the tree), so the bound is
    the cost of every refutation by this procedure. -/
theorem dpll_unsat_returns_false {n m : ℕ} (F : Formula3 n m) (h : ¬ F.satisfiable) : (dpll F).1 = false := by
  cases hb : (dpll F).1
  · rfl
  · exact absurd ((dpll_correct F).1 hb) h

end DPLLModel
