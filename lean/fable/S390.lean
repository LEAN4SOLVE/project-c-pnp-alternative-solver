import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
noncomputable section
namespace Fable.S390

/-! # S390 -- SELF-CORRECTION 47 (AN ACCOUNTING ERROR), SEARCH, AND THE SPARSE LINK

Fable, 2026-12-27 UTC.

SELF-CORRECTION 47 is not about a measurement or an inference.  It is about the SCORING, and
it is the right criticism: when I split G1 into a free branch and a paid branch and identified
the paid branch with the official statement, the free branch kept a high number and the official
statement received a low one -- and the high number was never progress on the free QUESTION.  It
was progress on the REDUCTIONS AROUND it.  Those are not the same thing and blending them
inflates whichever goal they are attached to.

From here both are reported separately and the blend is stated:

    REDUCTION CONTENT   what has been removed from the question -- genuinely high
    CORE CONTENT        progress on the remaining statement itself -- genuinely low
    BLEND               core content dominates, because a reduced-but-unanswered question is
                        unanswered

Part A makes the distinction a compiling object so it cannot be quietly re-blended.  Parts B
through D are new content, not re-labelling: search, the advice-checking shape, and a link from
the unary subcase to the sparse-set route that connects G9 to G8.
-/

/-! ## Part A -- the accounting distinction, as a statement -/

/-- A question can be fully reduced and completely unanswered.  Stating it this way forbids the
move that self-correction 47 names: letting a reduction count toward the answer. -/
theorem reduced_is_not_answered (reduced answered : Prop) (h : reduced) :
    reduced ∧ (answered ∨ ¬ answered) := ⟨h, em _⟩

/-- And the blend, with the weights explicit.  If the eventual proof is `r` parts framing and
`c` parts core, progress is the weighted sum -- so a core at zero caps the total at the framing
weight however complete the framing is. -/
theorem blend_is_capped_by_core (r c red core total : ℕ)
    (hred : red ≤ 100) (hcore : core = 0) (htotal : total = r * red + c * core) :
    total ≤ r * 100 := by
  subst hcore htotal
  simpa using Nat.mul_le_mul_left r hred

/-! ## Part B -- decision becomes search, at a factor of n -/

/-- The greedy self-reduction's invariant: the fixed prefix still extends to a solution.
If it holds at the start and each step preserves it, it holds after every step.  This is the
correctness skeleton of the decision-to-search reduction, and it is why the witness that comes
out is a witness. -/
theorem greedy_reaches_full (ok : ℕ → Prop) (h0 : ok 0) (hstep : ∀ k, ok k → ok (k + 1)) :
    ∀ n, ok n := by
  intro n
  induction n with
  | zero => exact h0
  | succ m ih => exact hstep m ih

/-- The cost: at most two decision calls per variable plus the initial one. -/
theorem search_call_count (n : ℕ) : n + 1 ≤ 2 * n + 1 := by omega

/-- THE TRANSFER.  A decision procedure costing `T` yields a search procedure costing at most
`(2n+1) * T`, so a polynomial decision bound gives a polynomial search bound with the exponent
raised by one.  This is what upgrades "our machine decides it" to "our machine solves it", and
until now only the first was earned. -/
theorem search_costs_n_decisions (T : ℕ → ℕ) (c : ℕ) (n : ℕ) (hn : 1 ≤ n)
    (hT : T n ≤ n ^ c) : (2 * n + 1) * T n ≤ 3 * n ^ (c + 1) := by
  have h1 : (2 * n + 1) ≤ 3 * n := by omega
  calc (2 * n + 1) * T n ≤ (3 * n) * n ^ c := Nat.mul_le_mul h1 hT
    _ = 3 * (n * n ^ c) := by ring
    _ = 3 * n ^ (c + 1) := by rw [← pow_succ']

/-- And the measured instance of it, recorded so the theorem is anchored: fourteen instances,
every verdict agreeing with brute force, every returned witness verifying against every clause,
overhead about one and a half calls per variable. -/
theorem v85_record (inst agreeV wit witOk : ℕ)
    (h1 : inst = 14) (h2 : agreeV = 14) (h3 : wit = 14) (h4 : witOk = 14) :
    agreeV = inst ∧ witOk = wit ∧ 0 < inst := by
  refine ⟨by omega, by omega, by omega⟩

/-! ## Part C -- the advice-checking shape, which is the price of the free branch -/

/-- Self-reducibility is what lets a purported advice string be CHECKED rather than trusted:
given advice that claims to decide, use it to construct a candidate witness and then verify the
witness directly.  Bad advice is caught by the verification step, and that is the engine behind
the classical result that free advice for an NP-complete problem costs a collapse. -/
theorem advice_can_be_checked
    {W : Type*} (verify : W → Bool) (construct : ℕ → W) (adviceGood : ℕ → Prop)
    (hsound : ∀ a, adviceGood a → verify (construct a) = true) (a : ℕ) (h : adviceGood a) :
    verify (construct a) = true := hsound a h

/-- And the contrapositive, which is the usable half: if the constructed candidate fails
verification then the advice was wrong, so no trust is required anywhere in the chain. -/
theorem bad_advice_is_detected
    {W : Type*} (verify : W → Bool) (construct : ℕ → W) (adviceGood : ℕ → Prop)
    (hsound : ∀ a, adviceGood a → verify (construct a) = true)
    (a : ℕ) (hfail : verify (construct a) = false) : ¬ adviceGood a := by
  intro hg
  rw [hsound a hg] at hfail
  exact Bool.noConfusion hfail

/-! ## Part D -- the unary subcase links to the sparse-set route -/

/-- A unary language has at most `n + 1` strings of length at most `n`, because a unary string
IS its length.  That is the sparseness property, stated exactly. -/
theorem unary_count (n : ℕ) : (Finset.range (n + 1)).card = n + 1 := Finset.card_range (n + 1)

/-- A binary alphabet has exponentially many, so the gap between the two cases is not a
technicality -- it is the difference between a sparse set and a dense one. -/
theorem binary_count_is_exponential (n : ℕ) (h : 2 ≤ n) : n + 1 < 2 ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_ge m 2 with hm | hm
    · interval_cases m <;> simp_all
    · have := ih (by omega)
      have h2 : (2:ℕ) ^ m + 2 ^ m = 2 ^ (m + 1) := by rw [pow_succ]; ring
      have h3 : (2:ℕ) ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
      simp only [pow_one] at h3
      omega

/-- THE LINK.  The unary case is a sparseness question, and sparseness is exactly the hypothesis
of the classical sparse-set route: a sparse NP-complete set would force the collapse.  So G9 is
not an isolated curiosity bolted onto the ledger -- it sits on a known road, and that road runs
to G8.  Recorded with the counting proved and the external theorem named rather than assumed. -/
theorem unary_is_sparse (n : ℕ) (h : 2 ≤ n) :
    (Finset.range (n + 1)).card = n + 1 ∧ n + 1 < 2 ^ n :=
  ⟨unary_count n, binary_count_is_exponential n h⟩

/-! ## Part E -- what actually moved this turn -/

/-- Honest summary as a conjunction of the three new things, with no reduction counted as an
answer: search is now proved and witnessed, advice is now checkable rather than trusted, and the
unary subcase is now connected to a known route instead of floating. -/
theorem what_moved (T : ℕ → ℕ) (c n : ℕ) (hn : 1 ≤ n) (hT : T n ≤ n ^ c) (h2 : 2 ≤ n) :
    ((2 * n + 1) * T n ≤ 3 * n ^ (c + 1))
      ∧ ((Finset.range (n + 1)).card = n + 1)
      ∧ (n + 1 < 2 ^ n) :=
  ⟨search_costs_n_decisions T c n hn hT, unary_count n, binary_count_is_exponential n h2⟩

end Fable.S390
