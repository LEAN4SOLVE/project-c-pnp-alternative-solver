import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
import ProjectC.CodexBooleanMacaulayTransfer

noncomputable section

namespace ProjectC

/-! Exact bit packing and ideal-sum bridges used by the Project C release.
The first two results are executable layout identities; the third is the
algebraic finite-sum closure needed after every certificate row has been
mapped to a generator-times-shift term. -/

def packBucket (W : ℕ) (tbl : Fin (64 * W) → Bool) : Fin W → Fin 64 → Bool :=
  fun w b => tbl ⟨64 * w.val + b.val, by omega⟩

def unpackBucket (W : ℕ) (words : Fin W → Fin 64 → Bool) : Fin (64 * W) → Bool :=
  fun i => words ⟨i.val / 64, by omega⟩ ⟨i.val % 64, Nat.mod_lt _ (by decide)⟩

theorem groupBS_thm1_track2_pack_unpack_bucket_exact (W : ℕ) :
    (∀ tbl : Fin (64 * W) → Bool, unpackBucket W (packBucket W tbl) = tbl) ∧
    (∀ words : Fin W → Fin 64 → Bool, packBucket W (unpackBucket W words) = words) := by
  constructor
  · intro tbl
    funext i
    unfold unpackBucket packBucket
    congr 1
    apply Fin.ext
    dsimp
    exact Nat.div_add_mod i.val 64
  · intro words
    funext w b
    unfold packBucket unpackBucket
    have h_div : (64 * w.val + b.val) / 64 = w.val := by
      rw [Nat.mul_add_div (by decide : 0 < 64), Nat.div_eq_of_lt b.isLt, add_zero]
    have h_mod : (64 * w.val + b.val) % 64 = b.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
    simp only [h_div, h_mod]

theorem groupBS_thm2_track2_packed_word_or_and_commutes_exactly (W : ℕ)
    (t₁ t₂ : Fin (64 * W) → Bool) :
    (packBucket W (fun i => t₁ i || t₂ i) =
      fun w b => packBucket W t₁ w b || packBucket W t₂ w b) ∧
    (packBucket W (fun i => t₁ i && t₂ i) =
      fun w b => packBucket W t₁ w b && packBucket W t₂ w b) := by
  exact ⟨rfl, rfl⟩

theorem groupBS_thm4_word_or_and_xor_are_lanewise_exact
    (x y k : ℕ) :
    (x ||| y).testBit k = (x.testBit k || y.testBit k) ∧
    (x &&& y).testBit k = (x.testBit k && y.testBit k) ∧
    (x ^^^ y).testBit k = xor (x.testBit k) (y.testBit k) := by
  exact ⟨Nat.testBit_or x y k, Nat.testBit_and x y k, Nat.testBit_xor x y k⟩

def packedWordsBS (w : ℕ) : ℕ := (2 ^ w + 63) / 64

theorem groupBS_thm5_packed_words_exact (w : ℕ) (hw : 6 ≤ w) :
    packedWordsBS w = 2 ^ (w - 6) := by
  unfold packedWordsBS
  obtain ⟨k, rfl⟩ : ∃ k, w = 6 + k := ⟨w - 6, by omega⟩
  have hp : (2 : ℕ) ^ (6 + k) = 64 * 2 ^ k := by
    rw [pow_add]
    norm_num
  rw [hp]
  have hr : 64 * 2 ^ k + 63 = 63 + 2 ^ k * 64 := by ring
  rw [hr, Nat.add_mul_div_right _ _ (by norm_num : 0 < 64)]
  simp

theorem groupBS_thm6_track2_complete_at_word_level (W w : ℕ) (hw : 6 ≤ w)
    (x y : ℕ) :
    (∀ tbl : Fin (64 * W) → Bool, unpackBucket W (packBucket W tbl) = tbl) ∧
    (∀ words : Fin W → Fin 64 → Bool, packBucket W (unpackBucket W words) = words) ∧
    (∀ k < 64, (x ||| y).testBit k = (x.testBit k || y.testBit k)) ∧
    (16 * 2 ^ w = 128 * (8 * packedWordsBS w)) := by
  refine ⟨(groupBS_thm1_track2_pack_unpack_bucket_exact W).1,
    (groupBS_thm1_track2_pack_unpack_bucket_exact W).2, ?_, ?_⟩
  · intro k hk
    exact Nat.testBit_or x y k
  · rw [groupBS_thm5_packed_words_exact w hw]
    obtain ⟨k, rfl⟩ : ∃ k, w = 6 + k := ⟨w - 6, by omega⟩
    have hp : (2 : ℕ) ^ (6 + k) = 64 * 2 ^ k := by
      rw [pow_add]
      norm_num
    simp only [hp, Nat.add_sub_cancel_left]
    ring

def maskProdBS {n : ℕ} {R : Type*} [CommRing R]
    (g : Fin n → R) (m : ℕ) : R :=
  ∏ i : Fin n, if m.testBit i.val then g i else 1

theorem groupBS_thm7_mask_product_or_under_idempotence
    {n : ℕ} {R : Type*} [CommRing R] (g : Fin n → R)
    (hidem : ∀ i, g i * g i = g i) (a b : ℕ) :
    maskProdBS g (a ||| b) = maskProdBS g a * maskProdBS g b := by
  unfold maskProdBS
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.testBit_or]
  cases ha : a.testBit i.val <;> cases hb : b.testBit i.val
  · simp
  · simp
  · simp
  · simpa using (hidem i).symm

theorem groupBS_thm3_codex_bj_225_row_sum_in_ideal_span
    {R : Type*} [CommRing R] {m : ℕ}
    (GenSet : Set R) (row shift gen : Fin m → R)
    (h_gen_mem : ∀ i : Fin m, gen i ∈ GenSet)
    (h_row_prod : ∀ i : Fin m, row i = shift i * gen i) :
    ∑ i : Fin m, row i ∈ Ideal.span GenSet := by
  apply Ideal.sum_mem
  intro i _
  rw [h_row_prod i]
  exact Ideal.mul_mem_left (Ideal.span GenSet) (shift i)
    (Ideal.subset_span (h_gen_mem i))

theorem groupBS_thm4_certificate_rows_give_macaulay_witness
    {R α : Type*} [CommSemiring R] {m : ℕ}
    (gens : Fin m → MvPolynomial α R)
    (clause : Fin 225 → Fin m)
    (shift : Fin 225 → MvPolynomial α R)
    (row : Fin 225 → Nat)
    (rowPoly : Nat → MvPolynomial α R)
    (target : MvPolynomial α R)
    (h_target : target =
      ((Finset.univ : Finset (Fin 225)).toList.map (fun i => rowPoly (row i))).sum)
    (h_row : ∀ i : Fin 225,
      rowPoly (row i) = shift i * gens (clause i))
    (h_degree : ∀ i : Fin 225,
      (shift i).totalDegree +
        (gens (clause i)).totalDegree ≤ 5) :
    MacaulayWitnessRing gens 5 target := by
  let indices : Finset (Fin 225) := Finset.univ
  refine ⟨indices.toList.map (fun i =>
      (clause i, shift i)), ?_, ?_⟩
  · rw [h_target]
    simp only [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    exact h_row i
  · intro t ht
    rcases List.mem_map.mp ht with ⟨i, hi, rfl⟩
    exact h_degree i

end ProjectC
