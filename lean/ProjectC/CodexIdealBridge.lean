import Mathlib

/-!
Generic ideal-membership bridge for degree-preserving substitutions.

This is intentionally abstract: it proves the missing algebraic direction once
the concrete substitution homomorphism and ideal-containment theorem have been
constructed. It does not assert that a particular PC refutation exists.
-/

theorem codex_ideal_one_mem_transfer
    {R S : Type*} [CommRing R] [CommRing S]
    (f : S →+* R) (I : Ideal R) (J : Ideal S)
    (hmap : Ideal.map f J ≤ I)
    (hJ : (1 : S) ∈ J) :
    (1 : R) ∈ I := by
  have hm : f (1 : S) ∈ Ideal.map f J := Ideal.mem_map_of_mem f hJ
  have hi : f (1 : S) ∈ I := hmap hm
  simpa using hi
