import Base

/-! # §220  [Fable] The moment identity, the design square law, and an infinite refuted family.
    Written 2026-12-04, immediately after §218-§219.  §218 found that a solution makes a COUNTING
    functional attain its maximum.  §220 finds the sharper dual statement: a solution makes a
    QUADRATIC functional attain a SINGLE VALUE.  Each satisfied clause has pair-moment sum exactly
    -1 by row 13523, so the total over all k clauses is pinned at -k, and any certified LOWER bound
    strictly above -k refutes - an interface that accepts eigenvalues, sums of squares, counting
    arguments and design identities alike, with §218's cut bound as one special case through
    dis_spin_sum.  THE PAYOFF: when every pair of variables occurs in exactly lam clauses, the
    total pair-moment is not an optimisation problem at all but the exact identity
    lam*((sum of spins)^2 - n)/2, since the clause pairs then enumerate the complete graph with
    constant multiplicity.  Pinning that identity to -k gives THE SQUARE LAW,
    lam*S^2 = lam*n - 2k, so satisfiability becomes DIOPHANTINE: for lam = 1 the quantity n - 2k
    must be a perfect square, namely the square of the spin sum.  A square is non-negative, so
    lam*n < 2k is already impossible, and for a Steiner triple system 6k = n(n-1) makes that gap
    the pure arithmetic 3n < n(n-1), true for every n at least 5.  Hence steiner_system_unsat:
    EVERY Steiner triple system is NAE-unsatisfiable, for ALL n at once, by one quadratic identity
    and sq_nonneg.  This is an INFINITE family on which Codex's integer and modular pair test is
    provably empty, because each column of his matrix carries a single one and Ae = 1 is then
    solvable over the integers row by row for every modulus; it also recovers the classical failure
    of property B on Steiner systems, which is an independent check that the derivation is sound.
    Continues namespace FableF1. -/

namespace FableF1

/-! ### §220.1  The global form of §215.1a: a solution forces the TOTAL clause pair-moment to be
    exactly `-k`.  Each satisfied clause contributes exactly `-1` by `nae_pattern_pair_sum`, so
    the total is pinned, not merely bounded.  This is the dual of §218's cut ceiling: §218 says a
    solution makes a counting functional attain its MAXIMUM, §220 says it makes a quadratic
    functional attain a SINGLE VALUE. -/
theorem sol_moment_total {k n : ℕ} (T : Fin k → Fin 3 → Fin n) (a : Fin n → Bool)
    (h : Sol T a) :
    ∑ t : Fin k, (spin (a (T t 0)) * spin (a (T t 1))
                + spin (a (T t 0)) * spin (a (T t 2))
                + spin (a (T t 1)) * spin (a (T t 2))) = -(k : ℝ) := by
  have hone : ∀ t : Fin k, (spin (a (T t 0)) * spin (a (T t 1))
                + spin (a (T t 0)) * spin (a (T t 2))
                + spin (a (T t 1)) * spin (a (T t 2))) = (-1 : ℝ) := by
    intro t; simpa using nae_pattern_pair_sum (fun i => a (T t i)) (h t)
  rw [Finset.sum_congr rfl (fun t _ => hone t)]
  simp

/-! ### §220.2  THE MOMENT-BOUND CERTIFICATE.  Any certified LOWER bound on the total pair-moment
    that is strictly above `-k` refutes the instance.  This is strictly more flexible than §218's
    cut bound: the cut bound is the special case obtained through `dis_spin_sum`, while here the
    certifying object may be any lower bound at all - an eigenvalue, a sum of squares, a design
    identity, or a counting argument. -/
theorem moment_lower_bound_unsat {k n : ℕ} (T : Fin k → Fin 3 → Fin n) (L : ℝ)
    (hL : ∀ a : Fin n → Bool,
      L ≤ ∑ t : Fin k, (spin (a (T t 0)) * spin (a (T t 1))
                      + spin (a (T t 0)) * spin (a (T t 2))
                      + spin (a (T t 1)) * spin (a (T t 2))))
    (hgt : -(k : ℝ) < L) : ¬ ∃ a, Sol T a := by
  rintro ⟨a, ha⟩
  have h := hL a
  rw [sol_moment_total T a ha] at h
  exact absurd h (not_le.2 hgt)

/-! ### §220.3  THE DESIGN SQUARE LAW.  If every pair of variables occurs in exactly `lam` clauses
    then the total pair-moment is NOT an optimisation problem at all: it is the exact identity
    `lam * ((sum of spins)^2 - n)/2`, because the clause pairs then enumerate the pairs of the
    complete graph with constant multiplicity.  Combining with §220.1 pins the spin sum:
    `lam * S^2 = lam * n - 2k`.  So satisfiability becomes a DIOPHANTINE condition - a certificate
    of a kind this file had no instance of before: neither modular, nor spectral, nor semidefinite. -/
theorem design_square_law {k n : ℕ} (T : Fin k → Fin 3 → Fin n) (lam : ℝ)
    (a : Fin n → Bool)
    (hdesign : ∑ t : Fin k, (spin (a (T t 0)) * spin (a (T t 1))
                           + spin (a (T t 0)) * spin (a (T t 2))
                           + spin (a (T t 1)) * spin (a (T t 2)))
             = lam * (((∑ v : Fin n, spin (a v)) ^ 2 - (n : ℝ)) / 2))
    (h : Sol T a) :
    lam * (∑ v : Fin n, spin (a v)) ^ 2 = lam * (n : ℝ) - 2 * (k : ℝ) := by
  rw [sol_moment_total T a h] at hdesign
  linear_combination -2 * hdesign

/-! ### §220.3b  Specialised to `lam = 1`: a solution forces `n - 2k` to be a PERFECT SQUARE, namely
    the square of the spin sum.  Since the spin sum is an integer, this refutes every design with
    `n - 2k` not a square, and a fortiori every design with `n < 2k`. -/
theorem design_square_value {k n : ℕ} (T : Fin k → Fin 3 → Fin n) (a : Fin n → Bool)
    (hdesign : ∑ t : Fin k, (spin (a (T t 0)) * spin (a (T t 1))
                           + spin (a (T t 0)) * spin (a (T t 2))
                           + spin (a (T t 1)) * spin (a (T t 2)))
             = (((∑ v : Fin n, spin (a v)) ^ 2 - (n : ℝ)) / 2))
    (h : Sol T a) : (∑ v : Fin n, spin (a v)) ^ 2 = (n : ℝ) - 2 * (k : ℝ) := by
  have := design_square_law T 1 a (by simpa using hdesign) h
  simpa using this

/-! ### §220.4  THE DESIGN REFUTER.  A square is non-negative, so `lam * n < 2k` is already
    impossible.  No modulus, no face, no eigenvalue, no semidefinite program: one identity and
    `sq_nonneg`. -/
theorem design_unsat {k n : ℕ} (T : Fin k → Fin 3 → Fin n) (lam : ℝ) (hlam : 0 ≤ lam)
    (hdesign : ∀ a : Fin n → Bool,
      ∑ t : Fin k, (spin (a (T t 0)) * spin (a (T t 1))
                  + spin (a (T t 0)) * spin (a (T t 2))
                  + spin (a (T t 1)) * spin (a (T t 2)))
      = lam * (((∑ v : Fin n, spin (a v)) ^ 2 - (n : ℝ)) / 2))
    (hgap : lam * (n : ℝ) < 2 * (k : ℝ)) : ¬ ∃ a, Sol T a := by
  rintro ⟨a, ha⟩
  have hsq := design_square_law T lam a (hdesign a) ha
  have hnn : (0:ℝ) ≤ lam * (∑ v : Fin n, spin (a v)) ^ 2 := mul_nonneg hlam (sq_nonneg _)
  linarith

/-! ### §220.5  The arithmetic gap, for ALL `n` at once.  A Steiner triple system has `lam = 1` and
    `6k = n(n-1)`, so the refuter's hypothesis `n < 2k` is exactly `3n < n(n-1)`, which holds for
    every `n` at least `5`.  INFINITE FAMILY, no bounded range, no case list. -/
theorem steiner_gap (n : ℕ) (hn : 5 ≤ n) : 3 * n < n * (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 5 + m := ⟨n - 5, by omega⟩
  have h : 5 + m - 1 = 4 + m := by omega
  rw [h]; nlinarith [Nat.zero_le m]

theorem steiner_lam_n_lt_two_k {k n : ℕ} (hk : 6 * k = n * (n - 1)) (hn : 5 ≤ n) :
    (n : ℝ) < 2 * (k : ℝ) := by
  have h := steiner_gap n hn
  rw [← hk] at h
  have hn2 : n < 2 * k := by omega
  have hc : ((n : ℝ)) < ((2 * k : ℕ) : ℝ) := by exact_mod_cast hn2
  simpa using hc

/-! ### §220.6  THE HEADLINE, assembled.  Every 3-uniform instance on `n` at least `5` variables
    whose pairs are covered exactly once - every Steiner triple system, the Fano plane included -
    is NAE-unsatisfiable, for ALL `n` simultaneously.  This is an infinite family on which Codex's
    integer and modular pair test is PROVABLY EMPTY, since each column of his matrix carries a
    single one and `Ae = 1` is then solvable over the integers row by row for every modulus.  It
    recovers the classical failure of property B on Steiner systems from one quadratic identity. -/
theorem steiner_system_unsat {k n : ℕ} (T : Fin k → Fin 3 → Fin n)
    (hdesign : ∀ a : Fin n → Bool,
      ∑ t : Fin k, (spin (a (T t 0)) * spin (a (T t 1))
                  + spin (a (T t 0)) * spin (a (T t 2))
                  + spin (a (T t 1)) * spin (a (T t 2)))
      = (((∑ v : Fin n, spin (a v)) ^ 2 - (n : ℝ)) / 2))
    (hk : 6 * k = n * (n - 1)) (hn : 5 ≤ n) : ¬ ∃ a, Sol T a := by
  refine design_unsat T 1 zero_le_one (fun a => by simpa using hdesign a) ?_
  simpa using steiner_lam_n_lt_two_k hk hn

end FableF1


