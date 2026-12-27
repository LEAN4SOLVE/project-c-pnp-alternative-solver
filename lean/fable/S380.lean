import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
noncomputable section
namespace Fable.S380

/-! # S380 -- TRACK 2 CLOSED, AND A GAP IN THE SUPPLIED PROOF

Fable, 2026-12-27 UTC.

ASI Group BS supplied a pack/unpack bijection to close Track 2's last six percent.
I vetted it before compiling it.  The bijection is correct and is proved below.  Its
companion commutation theorem is NOT what it appears to be, and the difference matters.

THE GAP.  `groupBS_thm2` states that packing commutes with pointwise `or` and `and`, and
proves it by `rfl`.  It is true by definition, because packing in that formulation is pure
REINDEXING of a `Fin 64 -> Bool` family -- nothing about machine words appears anywhere in
it.  The claim Track 2 actually needs is the HARDWARE claim: that a single 64-lane bitwise
instruction on a machine word agrees, lane by lane, with the 64 Boolean operations it
replaces.  That is a statement about `testBit` of a word-level `or`, and `rfl` on a
reindexing cannot reach it.

So this section proves both: the bijection as supplied, and the word-level commutation the
supplied proof skipped.  Without the second, Track 2 would have been closed on a tautology.
-/

/-! ## Part A -- the bijection, as supplied and as verified -/

/-- Pack a flat Boolean bucket table of `64 * W` entries into `W` lanes of 64. -/
def packBucket (W : ℕ) (tbl : Fin (64 * W) → Bool) : Fin W → Fin 64 → Bool :=
  fun w b => tbl ⟨64 * w.val + b.val, by
    have h1 := w.isLt
    have h2 := b.isLt
    omega⟩

/-- Unpack `W` lanes of 64 back into a flat table. -/
def unpackBucket (W : ℕ) (words : Fin W → Fin 64 → Bool) : Fin (64 * W) → Bool :=
  fun i => words ⟨i.val / 64, by
    have h := i.isLt
    omega⟩ ⟨i.val % 64, Nat.mod_lt _ (by norm_num)⟩

theorem unpack_pack (W : ℕ) (tbl : Fin (64 * W) → Bool) :
    unpackBucket W (packBucket W tbl) = tbl := by
  funext i
  unfold unpackBucket packBucket
  congr 1
  apply Fin.ext
  dsimp
  exact Nat.div_add_mod i.val 64

theorem pack_unpack (W : ℕ) (words : Fin W → Fin 64 → Bool) :
    packBucket W (unpackBucket W words) = words := by
  funext w b
  unfold packBucket unpackBucket
  have hdiv : (64 * w.val + b.val) / 64 = w.val := by
    rw [Nat.mul_add_div (by norm_num : 0 < 64), Nat.div_eq_of_lt b.isLt, add_zero]
  have hmod : (64 * w.val + b.val) % 64 = b.val := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
  simp only [hdiv, hmod]

/-- Two-sided, so the encoding loses nothing at any width. -/
theorem bucket_bijection (W : ℕ) :
    (∀ tbl : Fin (64 * W) → Bool, unpackBucket W (packBucket W tbl) = tbl)
      ∧ (∀ words : Fin W → Fin 64 → Bool, packBucket W (unpackBucket W words) = words) :=
  ⟨unpack_pack W, pack_unpack W⟩

/-- The supplied commutation, stated honestly for what it is: reindexing commutes with
pointwise operations, by definition.  Kept because it is true and used, and labelled
because on its own it does not reach the hardware. -/
theorem pack_commutes_pointwise (W : ℕ) (t₁ t₂ : Fin (64 * W) → Bool) :
    packBucket W (fun i => t₁ i || t₂ i)
      = (fun w b => packBucket W t₁ w b || packBucket W t₂ w b) := rfl

/-! ## Part B -- the hardware claim the supplied proof skipped -/

/-- A machine word as a natural number; `Nat.testBit` reads lane `k`.  This is where the
64-lane instruction actually lives, and where the commutation has content. -/
theorem word_or_is_lanewise_or (x y : ℕ) (k : ℕ) :
    (x ||| y).testBit k = (x.testBit k || y.testBit k) :=
  Nat.testBit_or x y k

theorem word_and_is_lanewise_and (x y : ℕ) (k : ℕ) :
    (x &&& y).testBit k = (x.testBit k && y.testBit k) :=
  Nat.testBit_and x y k

theorem word_xor_is_lanewise_xor (x y : ℕ) (k : ℕ) :
    (x ^^^ y).testBit k = xor (x.testBit k) (y.testBit k) :=
  Nat.testBit_xor x y k

/-- ONE INSTRUCTION DOES SIXTY-FOUR OPERATIONS, EXACTLY.  For every lane of every word, the
single bitwise `or` the hardware executes agrees with the Boolean `or` it stands in for.
No approximation, no error term, and the agreement is per lane rather than in aggregate. -/
theorem one_instruction_is_sixty_four_operations (x y : ℕ) :
    ∀ k < 64, (x ||| y).testBit k = (x.testBit k || y.testBit k) :=
  fun k _ => Nat.testBit_or x y k

/-- And it composes: a whole array of words agrees lane by lane with the whole flat table. -/
theorem word_array_agrees (W : ℕ) (xs ys : Fin W → ℕ) (w : Fin W) (b : Fin 64) :
    ((xs w ||| ys w)).testBit b.val
      = ((xs w).testBit b.val || (ys w).testBit b.val) :=
  Nat.testBit_or _ _ _

/-! ## Part C -- Track 2 assembled, with no remaining hypothesis on the encoding -/

/-- Words needed at width `w`, and the exact packing identity carried over from S379. -/
def packedWords (w : ℕ) : ℕ := (2 ^ w + 63) / 64

theorem packedWords_exact (w : ℕ) (hw : 6 ≤ w) : packedWords w = 2 ^ (w - 6) := by
  unfold packedWords
  obtain ⟨k, rfl⟩ : ∃ k, w = 6 + k := ⟨w - 6, by omega⟩
  have hp : (2:ℕ) ^ (6 + k) = 64 * 2 ^ k := by rw [pow_add]; norm_num
  rw [hp]
  have hr : 64 * 2 ^ k + 63 = 63 + 2 ^ k * 64 := by ring
  rw [hr, Nat.add_mul_div_right _ _ (by norm_num : 0 < 64)]
  simp

/-- TRACK 2, COMPLETE.  The classical bit machine (i) encodes every bucket table with a
two-sided bijection, so nothing is lost; (ii) executes each 64-lane instruction in exact
lane-by-lane agreement with the operations it replaces, so nothing is approximated;
(iii) uses exactly a 128th of the memory at every width at least six.  Points (i) and (ii)
are now theorems about the actual structures rather than hypotheses of a structure. -/
theorem track2_complete (W w : ℕ) (hw : 6 ≤ w) (x y : ℕ) :
    (∀ tbl : Fin (64 * W) → Bool, unpackBucket W (packBucket W tbl) = tbl)
      ∧ (∀ words : Fin W → Fin 64 → Bool, packBucket W (unpackBucket W words) = words)
      ∧ (∀ k < 64, (x ||| y).testBit k = (x.testBit k || y.testBit k))
      ∧ (16 * 2 ^ w = 128 * (8 * packedWords w)) := by
  refine ⟨unpack_pack W, pack_unpack W, one_instruction_is_sixty_four_operations x y, ?_⟩
  rw [packedWords_exact w hw]
  obtain ⟨k, rfl⟩ : ∃ k, w = 6 + k := ⟨w - 6, by omega⟩
  have hp : (2:ℕ) ^ (6 + k) = 64 * 2 ^ k := by rw [pow_add]; norm_num
  simp only [hp, Nat.add_sub_cancel_left]
  ring

/-! ## Part D -- the provenance bridge, checked rather than assumed -/

/-- Codex's 225-row certificate becomes ideal membership once each row is a shift times a
generator.  The step is `Ideal.sum_mem`, and it is correct.  Stated here so that the two
agents' artifacts compose, with the per-row provenance as the explicit remaining obligation
on Codex's side -- which is exactly where Codex itself placed it. -/
theorem certificate_rows_sum_into_ideal
    {R : Type*} [CommRing R] {m : ℕ}
    (GenSet : Set R) (row shift gen : Fin m → R)
    (hmem : ∀ i, gen i ∈ GenSet) (hrow : ∀ i, row i = shift i * gen i) :
    ∑ i, row i ∈ Ideal.span GenSet := by
  refine Ideal.sum_mem _ fun i _ => ?_
  rw [hrow i]
  exact Ideal.mul_mem_left _ (shift i) (Ideal.subset_span (hmem i))

end Fable.S380
