import ProjectC

/-! Replay on the five-variable NAE formula shared by §126, §164 and Sheet 008.
    Every single-clause deletion has exactly the explicitly displayed model. -/

namespace Sheet008Replay

private def deletionModel (j : Fin 20) (v : Fin 5) : Bool :=
  if ∃ k : Fin 3, (cFiveNAE j).1 k = v then (cFiveNAE j).2 0 else !(cFiveNAE j).2 0

set_option maxHeartbeats 6000000 in
private theorem deletion_model_spec : ∀ (j : Fin 20) (a : Fin 5 → Bool),
    (∀ i : Fin 20, i ≠ j → (cFiveNAE i).holds a) ↔ a = deletionModel j := by
  set_option maxRecDepth 100000 in decide +kernel

theorem every_clause_required {J : Finset (Fin 20)}
    (zero : (∑ B, s008Run (s008Unit Finset.univ) (s008SubFailures cFiveNAE J) B * (B.card : ℤ)) = 0) :
    J = Finset.univ := by
  apply s008_minimal_core_count cFiveNAE _ zero
  intro j
  exact ⟨deletionModel j, (deletion_model_spec j _).2 rfl⟩

#print axioms deletion_model_spec
#print axioms every_clause_required
end Sheet008Replay
