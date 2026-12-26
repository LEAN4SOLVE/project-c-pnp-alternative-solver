import ProjectC.CodexMacaulayWitness
import ProjectC.CodexGroupBA
import Mathlib.Data.ZMod.Basic

noncomputable section
open MvPolynomial

/-! A coefficient-ring-independent bounded Macaulay witness carrier.

This is the exact bridge needed after the all-six gadget-image audit: it keeps
the multiplier-plus-generator degree bound explicit, transports a finite
certificate through a ring homomorphism, and does not silently strengthen
bounded span membership into unrestricted ideal membership.
-/

def MacaulayWitnessRing {R α ι : Type*} [CommSemiring R]
    (gens : ι → MvPolynomial α R) (d : ℕ)
    (p : MvPolynomial α R) : Prop :=
  ∃ terms : List (ι × MvPolynomial α R),
    p = (terms.map (fun t => t.2 * gens t.1)).sum ∧
    ∀ t ∈ terms, t.2.totalDegree + (gens t.1).totalDegree ≤ d

theorem map_macaulay_witness_ring_degree_nonincrease
    {R S α β ι : Type*} [CommSemiring R] [CommSemiring S]
    (φ : MvPolynomial β R →+* MvPolynomial α S)
    (gensβ : ι → MvPolynomial β R)
    (gensα : ι → MvPolynomial α S)
    (hgen : ∀ i, φ (gensβ i) = gensα i)
    (hdeg : ∀ q, (φ q).totalDegree ≤ q.totalDegree)
    {d : ℕ} {p : MvPolynomial β R}
    (hp : MacaulayWitnessRing gensβ d p) :
    MacaulayWitnessRing gensα d (φ p) := by
  rcases hp with ⟨terms, hsum, hbound⟩
  refine ⟨terms.map (fun t => (t.1, φ t.2)), ?_, ?_⟩
  · rw [hsum]
    have hmap : ∀ xs : List (MvPolynomial β R),
        φ xs.sum = (xs.map φ).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih => simp [ih, map_add]
    rw [hmap]
    simp only [List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    simp only [Function.comp_apply, map_mul]
    rw [hgen]
  · intro t ht
    rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
    have hu_bound := hbound u hu
    calc
      (φ u.2).totalDegree + (gensα u.1).totalDegree
          ≤ u.2.totalDegree + (gensβ u.1).totalDegree := by
            exact Nat.add_le_add (hdeg u.2) (by
              rw [← hgen u.1]
              exact hdeg (gensβ u.1))
      _ ≤ d := hu_bound

theorem macaulay_witness_ring_zero
    {R α ι : Type*} [CommSemiring R]
    (gens : ι → MvPolynomial α R) (d : ℕ) :
    MacaulayWitnessRing gens d 0 := by
  refine ⟨[], by simp, by simp⟩

/-! The source-plus-gadget specialization is deliberately stated with the
Boolean quotient/idempotence hypothesis explicit.  The six-generator image
theorem proved in `CodexGlobalGadgetImage` supplies the gadget half; source
generator preservation supplies the other half. -/

theorem globalPhiBA_macaulay_witness_ring_transfer
    {n : ℕ} {ι : Type*}
    (gensCompiled : ι → MvPolynomial (Fin n × Fin 7) (ZMod 2))
    (gensSource : ι → MvPolynomial (Fin n) (ZMod 2))
    (hgen : ∀ i, globalPhiBA (gensCompiled i) = gensSource i)
    (hdeg : ∀ q : MvPolynomial (Fin n × Fin 7) (ZMod 2),
      (globalPhiBA q).totalDegree ≤ q.totalDegree)
    {d : ℕ} {p : MvPolynomial (Fin n × Fin 7) (ZMod 2)}
    (hp : MacaulayWitnessRing gensCompiled d p) :
    MacaulayWitnessRing gensSource d (globalPhiBA p) := by
  apply map_macaulay_witness_ring_degree_nonincrease
    globalPhiBA.toRingHom gensCompiled gensSource hgen hdeg hp
