import Mathlib.Tactic
namespace GroupG.Inference

def loss (p : Bool) : Nat := if p then 0 else 1

/-- Resolution charges one unit of conclusion loss to an actual violated premise. -/
theorem resolution_cost (left right pivot : Bool) :
    loss (left || right) ≤ loss (left || pivot) + loss (right || !pivot) := by
  cases left <;> cases right <;> cases pivot <;> decide

/-- A private pivot splits one original clause exactly, also for Max-SAT. -/
theorem split_cost (a b c : Bool) :
    min (loss (a||b||false)+loss (a||c||true))
        (loss (a||b||true)+loss (a||c||false)) = loss (a||b||c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem counting_resolvent_changes_opt :
    ∀ x : Bool, loss x + loss (!x) = 1 ∧ loss x + loss (!x) + loss false = 2 := by decide

theorem not_every_missing_row_is_implied :
    ∃ a b c d : Bool, (a||b||c)=true ∧ (a||b||d)=true ∧
    (a||c||d)=true ∧ (b||c||d)=false := by decide

/-- Iterated resolution charges a weighted multiset of input losses. -/
inductive ProofTree (ι : Type*) where
  | input (i : ι)
  | step (a b : ProofTree ι)
def ProofTree.charge {ι} (w : ι → ℝ) : ProofTree ι → ℝ
  | .input i => w i
  | .step a b => a.charge w + b.charge w

theorem charge_sound {ι} (w : ι → ℝ) (value : ProofTree ι → ℝ)
    (base : ∀ i, value (.input i) ≤ w i)
    (join : ∀ a b, value (.step a b) ≤ value a + value b) (t : ProofTree ι) :
    value t ≤ t.charge w := by
  induction t with
  | input i => exact base i
  | step a b ha hb => exact (join a b).trans (add_le_add ha hb)

theorem charged_margin (derived original δ κ : ℝ) (hκ : 0<κ)
    (h : δ≤derived) (hc : derived≤κ*original) : δ/κ≤original := by
  apply (div_le_iff₀ hκ).mpr; linarith [mul_comm original κ]

/-- Exact surviving budget for any ordered list of live branch factors. -/
def leftBudget : Nat → List Nat → Nat
  | b, [] => b
  | b, k::ks => leftBudget (b/k) ks
theorem budget_exact (b : Nat) (ks : List Nat) : leftBudget b ks = b/ks.prod := by
  induction ks generalizing b with
  | nil => simp [leftBudget]
  | cons k ks ih => simp [leftBudget,ih,Nat.div_div_eq_div_mul]
theorem viable_budget (b : Nat) (ks : List Nat) (hk : 0 < ks.prod) :
    0 < leftBudget b ks ↔ ks.prod ≤ b := by
  rw [budget_exact,Nat.div_pos_iff]; omega
theorem two_way_rule_drops_model :
    ∃ model : Fin 3 → Bool, (∃ k, model k=true) ∧ ∀ k, k.val<2 → model k=false := by
  exact ⟨fun k => decide (k.val=2),⟨2, rfl⟩,by intro k hk; simp; omega⟩

/-- A satisfiability-preserving dominance certificate can discard even a SAT child. -/
theorem safe_pruning {α : Type*} (valid kept : α → Prop)
    (cover : ∀ x, valid x → ¬kept x → ∃ y, valid y ∧ kept y) :
    (∃ x, valid x) ↔ ∃ y, valid y ∧ kept y := by
  classical
  constructor
  · rintro ⟨x,h⟩; by_cases k : kept x
    · exact ⟨x,h,k⟩
    · exact cover x h k
  · rintro ⟨y,h,_⟩; exact ⟨y,h⟩

theorem pair_guard (a b c g : ℝ) (total : a+b+c=1)
    (ab : a+b≤g) (ac : a+c≤g) (bc : b+c≤g) : 2/3 ≤ g := by linarith

theorem single_pair_star :
    ∃ a b c g : ℚ, 0≤a ∧ 0≤b ∧ 0≤c ∧ a+b+c=1 ∧ a+b≤g ∧
    a≤g ∧ b≤g ∧ c≤g ∧ 1+g=3/2 ∧ 1+g<5/3 := by
  exact ⟨1/2,0,1/2,1/2,by norm_num⟩

theorem one_pair_optimal (a b c g : ℝ) (total : a+b+c=1)
    (ab : a+b≤g) (hc : c≤g) : 3/2 ≤ 1+g := by linarith
end GroupG.Inference
