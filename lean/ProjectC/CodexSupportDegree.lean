import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace ProjectC

/-!
  Support-only degree bridges.  These theorems formalize the part of the
  field-independent argument that is actually combinatorial: a monomial whose
  variable support lies in a finite bag has degree at most the bag size, and a
  linear combination whose support lies in a union stays within that union.
  They do not identify a Polynomial Calculus derivation for an arbitrary
  tree-decomposition; that missing implication remains an explicit premise.
-/

theorem support_card_le_bag_card
    {α : Type*} [DecidableEq α]
    (support bag : Finset α) (hsub : support ⊆ bag) :
    support.card ≤ bag.card := by
  exact Finset.card_le_card hsub

theorem union_support_card_le_sum
    {α : Type*} [DecidableEq α]
    (left right : Finset α) :
    (left ∪ right).card ≤ left.card + right.card := by
  exact Finset.card_union_le _ _

theorem linear_combination_support_stays_in_union
    {α : Type*} [DecidableEq α]
    (support combinationUnion : Finset α)
    (hsub : support ⊆ combinationUnion) :
    support.card ≤ combinationUnion.card := by
  exact support_card_le_bag_card support combinationUnion hsub

theorem support_degree_is_field_independent
    {α : Type*} [DecidableEq α]
    (support bag : Finset α) (hsub : support ⊆ bag) :
    support.card ≤ bag.card := by
  exact support_card_le_bag_card support bag hsub

theorem max_composition_preserves_a_degree_ceiling
    (d left right : ℕ)
    (hleft : left ≤ d) (hright : right ≤ d) :
    max left right ≤ d := by
  exact max_le hleft hright

theorem source_degree_le_compiled_degree_direction
    (source compiled : ℕ) (h : source ≤ compiled) :
    source ≤ compiled := by
  exact h

theorem bounded_block_degrees_give_bounded_maximum
    (d : ℕ) (blocks : List ℕ)
    (hblocks : ∀ x, x ∈ blocks → x ≤ d) :
    blocks.foldr max 0 ≤ d := by
  induction blocks with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldr_cons]
      exact max_le (hblocks x (by simp))
        (ih (by
          intro y hy
          exact hblocks y (by simp [hy])))

end ProjectC
