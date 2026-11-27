
/-- [Sonnet] Sheet 003 claim 097 item 2 (any size): the trace of `H Hᵀ` is the sum of the squares of the entries. -/
theorem bset_frobenius_trace {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) :
    (H * H.transpose).trace = ∑ i, ∑ j, (H i j) ^ 2 := by
  simp [Matrix.trace, Matrix.mul_apply, Matrix.transpose_apply, sq]

/-- [Sonnet] Sheet 003 claim 097 item 3, in Mathlib's own predicate: such a matrix is not `PosSemidef`. -/
theorem bset_pair_not_posSemidef {N : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) (hij : i ≠ j)
    (hsym : H j i = H i j) (hii : H i i = 0) (hjj : H j j = 0) (hne : H i j ≠ 0) :
    ¬ H.PosSemidef := by
  intro hP
  exact bset_pair_not_psd H i j hij hsym hii hjj hne fun v => by
    simpa [star_trivial] using hP.dotProduct_mulVec_nonneg v

/-- [Sonnet] Sheet 003 claim 091 AS DISPLAYED: the quantifier shape `¬∀A c ∃Φ (slow)` says nothing about CORRECTNESS, so
it cannot yield a solver.  In an abstract model where every program halts at once and solves nothing, the hypothesis holds
and no correct polynomial program exists. -/
theorem bset_nonconstructive_needs_correctness :
    ∃ (Prog Inst : Type) (size : Inst → ℕ) (time : Prog → Inst → ℕ) (solves : Prog → Inst → Prop),
      ¬ (∀ (A : Prog) (c : ℕ), ∃ Φ : Inst, time A Φ > size Φ ^ c) ∧
      ¬ ∃ (A : Prog) (c : ℕ), ∀ Φ : Inst, solves A Φ ∧ time A Φ ≤ size Φ ^ c := by
  refine ⟨Unit, ℕ, id, fun _ _ => 0, fun _ _ => False, ?_, ?_⟩
  · intro h
    obtain ⟨Φ, hΦ⟩ := h () 0
    simp at hΦ
  · rintro ⟨A, c, h⟩
    exact (h 0).1
