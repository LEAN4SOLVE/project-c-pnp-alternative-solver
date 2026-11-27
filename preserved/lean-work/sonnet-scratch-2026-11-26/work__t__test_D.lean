import PCBase
noncomputable section
open Real


/-! # §103  [Sonnet] A concrete one-tape machine and its tape-visit invariant (claim 077; ledger row 1477).
After `t` steps the head is within `t` of its start and every tape cell farther than `t` from the start is unchanged; hence the cells
a `t`-step computation can have touched or changed are contained in a window of `2 t + 1` cells, and a machine that runs `T(N)` steps
uses at most `2 T(N) + 1 + (input length)` cells. -/

structure Tm1 (Q Γ : Type) where
  δ : Q → Γ → Q × Γ × ℤ
  hd : ∀ q g, |(δ q g).2.2| ≤ 1

structure Tm1Config (Q Γ : Type) where
  state : Q
  head : ℤ
  tape : ℤ → Γ

def Tm1.step {Q Γ : Type} (M : Tm1 Q Γ) (c : Tm1Config Q Γ) : Tm1Config Q Γ :=
  ⟨(M.δ c.state (c.tape c.head)).1, c.head + (M.δ c.state (c.tape c.head)).2.2,
    Function.update c.tape c.head (M.δ c.state (c.tape c.head)).2.1⟩

def Tm1.run {Q Γ : Type} (M : Tm1 Q Γ) (c : Tm1Config Q Γ) : ℕ → Tm1Config Q Γ
  | 0 => c
  | t + 1 => M.step (M.run c t)

theorem Tm1.head_dist {Q Γ : Type} (M : Tm1 Q Γ) (c : Tm1Config Q Γ) (t : ℕ) :
    |(M.run c t).head - c.head| ≤ t := by
  induction t with
  | zero => simp [Tm1.run]
  | succ t ih =>
    have h1 := M.hd (M.run c t).state ((M.run c t).tape (M.run c t).head)
    simp only [Tm1.run, Tm1.step]
    calc |(M.run c t).head + (M.δ (M.run c t).state ((M.run c t).tape (M.run c t).head)).2.2 - c.head|
        = |((M.run c t).head - c.head) + (M.δ (M.run c t).state ((M.run c t).tape (M.run c t).head)).2.2| := by ring_nf
      _ ≤ |(M.run c t).head - c.head| + |(M.δ (M.run c t).state ((M.run c t).tape (M.run c t).head)).2.2| :=
          abs_add_le _ _
      _ ≤ (t : ℤ) + 1 := by linarith
      _ = ((t + 1 : ℕ) : ℤ) := by push_cast; ring

theorem Tm1.tape_unchanged_far {Q Γ : Type} (M : Tm1 Q Γ) (c : Tm1Config Q Γ) (t : ℕ) (l : ℤ)
    (hl : (t : ℤ) < |l - c.head|) : (M.run c t).tape l = c.tape l := by
  induction t with
  | zero => simp [Tm1.run]
  | succ t ih =>
    have hl' : (t : ℤ) < |l - c.head| := by push_cast at hl; linarith
    have hd := M.head_dist c t
    have hne : l ≠ (M.run c t).head := by
      intro h
      rw [h] at hl'
      linarith
    simp only [Tm1.run, Tm1.step]
    rw [Function.update_of_ne hne]
    exact ih hl'

/-- [Sonnet] in `t` steps the machine changes only cells within `t` of the starting head. -/
theorem Tm1.changed_cells_window {Q Γ : Type} (M : Tm1 Q Γ) (c : Tm1Config Q Γ) (t : ℕ) (l : ℤ)
    (hchg : (M.run c t).tape l ≠ c.tape l) : |l - c.head| ≤ t := by
  by_contra h
  exact hchg (M.tape_unchanged_far c t l (not_le.1 h))

/-- [Sonnet] claim 077, with an input encoding: if the head starts at cell `0` and the tape holds the input on cells `[0, n)` and the
blank symbol elsewhere, then after `t` steps every non-blank cell lies in `[-t, max n (t+1))`, a window of at most `n + 2 t + 1` cells.
So a machine that runs `T` steps on an input of length `n` uses at most `n + 2 T + 1` tape cells: space is bounded by time plus input. -/
theorem Tm1.nonblank_window {Q Γ : Type} (M : Tm1 Q Γ) (c : Tm1Config Q Γ) (blank : Γ) (n t : ℕ)
    (hc : c.head = 0) (hblank : ∀ l : ℤ, (l < 0 ∨ (n : ℤ) ≤ l) → c.tape l = blank)
    (l : ℤ) (hl : (M.run c t).tape l ≠ blank) :
    l ∈ Finset.Ico (-(t : ℤ)) (max (n : ℤ) ((t : ℤ) + 1)) := by
  rw [Finset.mem_Ico]
  by_cases hnear : |l - c.head| ≤ t
  · rw [hc, sub_zero] at hnear
    have := abs_le.1 hnear
    exact ⟨this.1, lt_of_le_of_lt this.2 (lt_of_lt_of_le (by linarith) (le_max_right _ _))⟩
  · have hfar : (M.run c t).tape l = c.tape l := M.tape_unchanged_far c t l (not_le.1 hnear)
    rw [hfar] at hl
    have hin : ¬ (l < 0 ∨ (n : ℤ) ≤ l) := fun h => hl (hblank l h)
    push_neg at hin
    exact ⟨by have : (0:ℤ) ≤ t := by positivity
              linarith [hin.1], lt_of_lt_of_le hin.2 (le_max_left _ _)⟩

theorem Tm1.window_card (n t : ℕ) :
    (Finset.Ico (-(t : ℤ)) (max (n : ℤ) ((t : ℤ) + 1))).card ≤ n + 2 * t + 1 := by
  rw [Int.card_Ico]
  rcases le_total (n : ℤ) ((t : ℤ) + 1) with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega
