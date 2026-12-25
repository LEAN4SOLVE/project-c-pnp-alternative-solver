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

theorem codex_map_span_le_of_generator_images
    {R S ι : Type*} [CommRing R] [CommRing S]
    (f : S →+* R) (gens : ι → S) (I : Ideal R)
    (hgen : ∀ i, f (gens i) ∈ I) :
    Ideal.map f (Ideal.span (Set.range gens)) ≤ I := by
  rw [Ideal.map_le_iff_le_comap]
  apply Ideal.span_le.2
  rintro x ⟨i, rfl⟩
  exact hgen i

theorem codex_span_refutation_transfer
    {R S ι : Type*} [CommRing R] [CommRing S]
    (f : S →+* R) (gens : ι → S) (I : Ideal R)
    (hgen : ∀ i, f (gens i) ∈ I)
    (h_one : (1 : S) ∈ Ideal.span (Set.range gens)) :
    (1 : R) ∈ I := by
  apply codex_ideal_one_mem_transfer f I (Ideal.span (Set.range gens))
    (codex_map_span_le_of_generator_images f gens I hgen) h_one
