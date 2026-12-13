import BaseHi
open Finset
example (s : Finset ℕ) (f : ℕ → ℕ) (h : ∀ a ∈ s, f a ∈ s ∧ f (f a) = a ∧ f a ≠ a) : Even s.card :=
  Finset.even_card_of_involution f h
