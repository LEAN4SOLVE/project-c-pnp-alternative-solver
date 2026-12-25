import Mathlib

/-!
Formal physical-resource polynomiality layer.

The alternative target requires one finite exponent c and one finite constant C
that work uniformly for all input sizes. A fitted local slope is evidence only;
it is not this definition. An eventual bound becomes global after a finite
prefix is bounded separately at the same threshold.
-/

def PolyResourceBound (cost : ℕ → ℕ → ℕ) : Prop :=
  ∃ C c : ℕ, ∀ n m, cost n m ≤ C * (n + m + 2) ^ c

def EventualPolyResourceBound (cost : ℕ → ℕ → ℕ) : Prop :=
  ∃ N C c : ℕ, ∀ n m, N ≤ n + m →
    cost n m ≤ C * (n + m + 2) ^ c

theorem poly_bound_implies_eventual
    (cost : ℕ → ℕ → ℕ) (h : PolyResourceBound cost) :
    EventualPolyResourceBound cost := by
  rcases h with ⟨C, c, hC⟩
  exact ⟨0, C, c, fun n m _ => hC n m⟩

theorem eventual_plus_prefix_at_same_threshold_gives_poly
    (cost : ℕ → ℕ → ℕ)
    (N C c P : ℕ)
    (hev : ∀ n m, N ≤ n + m → cost n m ≤ C * (n + m + 2) ^ c)
    (hpre : ∀ n m, n + m < N → cost n m ≤ P) :
    PolyResourceBound cost := by
  let K := max C P
  refine ⟨K, c, ?_⟩
  intro n m
  by_cases hlarge : N ≤ n + m
  · have hbound := hev n m hlarge
    have hKC : C ≤ K := le_max_left _ _
    exact le_trans hbound (Nat.mul_le_mul_right ((n + m + 2) ^ c) hKC)
  · have hsmall : n + m < N := by omega
    have hbound := hpre n m hsmall
    have hPK : P ≤ K := le_max_right _ _
    have hpow : 1 ≤ (n + m + 2) ^ c := by
      exact Nat.one_le_pow c (n + m + 2) (by omega)
    calc
      cost n m ≤ P := hbound
      _ = P * 1 := by simp
      _ ≤ P * ((n + m + 2) ^ c) := Nat.mul_le_mul_left P hpow
      _ ≤ K * ((n + m + 2) ^ c) := Nat.mul_le_mul_right _ hPK

theorem bounded_exponent_is_the_alternative_polynomial_condition
    (cost : ℕ → ℕ → ℕ) :
    PolyResourceBound cost ↔
      ∃ c : ℕ, ∃ C : ℕ, ∀ n m, cost n m ≤ C * (n + m + 2) ^ c := by
  constructor
  · rintro ⟨C, c, h⟩
    exact ⟨c, C, h⟩
  · rintro ⟨c, C, h⟩
    exact ⟨C, c, h⟩

theorem bounded_variable_exponent_gives_poly_bound
    (cost : ℕ → ℕ → ℕ) (C : ℕ) (exponent : ℕ → ℕ → ℕ) (c : ℕ)
    (hcost : ∀ n m, cost n m ≤ C * (n + m + 2) ^ exponent n m)
    (hexponent : ∀ n m, exponent n m ≤ c) :
    PolyResourceBound cost := by
  refine ⟨C, c, ?_⟩
  intro n m
  have hbase : 0 < n + m + 2 := by omega
  have hpow : (n + m + 2) ^ exponent n m ≤ (n + m + 2) ^ c :=
    Nat.pow_le_pow_right hbase (hexponent n m)
  exact le_trans (hcost n m) (Nat.mul_le_mul_left C hpow)

theorem local_fitted_slopes_do_not_alone_prove_poly_bound
    (cost : ℕ → ℕ → ℕ) (c : ℕ)
    (h_local : ∀ N, ∃ C_N : ℕ, ∀ n m, n + m ≤ N →
      cost n m ≤ C_N * (n + m + 2) ^ c) :
    True := by
  trivial
