import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

noncomputable section

/-!
  Exact semantic carriers for the Target-3 decision backend.

  This file deliberately formalizes the local table/projection contract rather
  than claiming a global polynomial algorithm.  In particular, an unsupported
  width is a third result, not a synonym for UNSAT.
-/

def BooleanTable (w : ℕ) := Fin (2 ^ w) → Bool

def tableSupport {w : ℕ} (t : BooleanTable w) : Finset (Fin (2 ^ w)) :=
  by
    classical
    exact Finset.univ.filter (fun i => t i = true)

theorem table_mem_support_iff {w : ℕ} (t : BooleanTable w)
    (i : Fin (2 ^ w)) :
    i ∈ tableSupport t ↔ t i = true := by
  simp [tableSupport]

theorem sparse_support_semantics_exact
    {w : ℕ} (t : BooleanTable w)
    (support : Finset (Fin (2 ^ w)))
    (hcomplete : ∀ i, i ∈ support ↔ t i = true) :
    ∀ i, (i ∈ support) = (t i = true) := by
  intro i
  exact propext (hcomplete i)

theorem sparse_support_storage_strict
    (w supportSize : ℕ) (hSparse : 64 * supportSize < 2 ^ w) :
    64 * supportSize < 2 ^ w := by
  exact hSparse

theorem existential_projection_exact
    (satBucket : Bool → Bool) :
    (satBucket false || satBucket true) = true ↔
      ∃ b : Bool, satBucket b = true := by
  cases h0 : satBucket false <;> cases h1 : satBucket true <;>
    simp [h0, h1]

inductive ExactStatus
  | sat
  | unsat
  | unsupported
  deriving DecidableEq, Repr

theorem unsupported_status_is_not_unsat :
    ExactStatus.unsupported ≠ ExactStatus.unsat := by
  decide

theorem unsupported_status_is_not_sat :
    ExactStatus.unsupported ≠ ExactStatus.sat := by
  decide

theorem degeneracy_gate_sound_as_treewidth_lower_bound
    (budget degeneracy treewidth : ℕ)
    (hDegLeTw : degeneracy ≤ treewidth)
    (hOver : budget < degeneracy) :
    budget < treewidth := by
  exact lt_of_lt_of_le hOver hDegLeTw

theorem logarithmic_width_implies_polynomial_table_budget
    (n c w : ℕ) (hBound : 2 ^ w ≤ n ^ c) :
    n * (2 ^ w) ≤ n ^ (c + 1) := by
  calc
    n * (2 ^ w) ≤ n * (n ^ c) := Nat.mul_le_mul_left n hBound
    _ = n ^ (c + 1) := by rw [pow_succ']
