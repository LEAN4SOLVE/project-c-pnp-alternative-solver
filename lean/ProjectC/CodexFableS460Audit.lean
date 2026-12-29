import Mathlib.Tactic

/-! Audit of Fable S460's exact `Exponential` threshold. S460 defines it as
`∀ n, 2^n ≤ f n`. The v142 report says Grover's `2^(n/2)` query count meets
that predicate. It does not: n=2 is already a counterexample. This does not
make Grover polynomial; it says the cited *particular theorem* does not apply.
The needed theorem would be superpolynomial growth of `2^(n/2)`, with a
different hypothesis. -/

namespace ProjectC

def FableS460Exponential (f : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 2 ^ n ≤ f n

theorem grover_square_root_queries_fail_s460_exponential :
    ¬ FableS460Exponential (fun n : ℕ => 2 ^ (n / 2)) := by
  intro h
  have h2 := h 2
  norm_num [FableS460Exponential] at h2

end ProjectC
