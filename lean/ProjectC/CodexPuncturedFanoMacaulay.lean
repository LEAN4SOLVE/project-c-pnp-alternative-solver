import ProjectC.CodexBooleanMacaulayTransfer
import ProjectC.CodexGlobalGadgetImage

noncomputable section
open MvPolynomial

/-!
  A concrete specialization of the generic MacaulayWitnessRing carrier to one
  punctured-Fano gadget.  The point of the theorem is diagnostic: the transfer
  survives the gadget once the Boolean idempotence hypothesis and the degree
  hypothesis are stated explicitly.  It does not silently assert either
  hypothesis for an unconstrained free polynomial ring.
-/

def puncturedFanoGensPFM {n : ℕ} (v : Fin n) :
    Fin 6 → MvPolynomial (Fin n × Fin 7) (ZMod 2)
  | 0 => naePolyBA (v, 0) (v, 3) (v, 4)
  | 1 => naePolyBA (v, 0) (v, 5) (v, 6)
  | 2 => naePolyBA (v, 1) (v, 3) (v, 5)
  | 3 => naePolyBA (v, 1) (v, 4) (v, 6)
  | 4 => naePolyBA (v, 2) (v, 3) (v, 6)
  | 5 => naePolyBA (v, 2) (v, 4) (v, 5)

def zeroGensPFM {n : ℕ} : Fin 6 → MvPolynomial (Fin n) (ZMod 2) :=
  fun _ => 0

theorem puncturedFanoGensPFM_globalPhi_zero
    {n : ℕ} (v : Fin n) (h_idem :
      (X v : MvPolynomial (Fin n) (ZMod 2)) * X v = X v) :
    ∀ i : Fin 6, globalPhiBA (puncturedFanoGensPFM v i) = zeroGensPFM i := by
  have h := globalPhiBA_punctured_fano_all_six_vanish_under_idempotence v h_idem
  intro i
  fin_cases i
  · simpa [puncturedFanoGensPFM, zeroGensPFM] using h.1
  · simpa [puncturedFanoGensPFM, zeroGensPFM] using h.2.1
  · simpa [puncturedFanoGensPFM, zeroGensPFM] using h.2.2.1
  · simpa [puncturedFanoGensPFM, zeroGensPFM] using h.2.2.2.1
  · simpa [puncturedFanoGensPFM, zeroGensPFM] using h.2.2.2.2.1
  · simpa [puncturedFanoGensPFM, zeroGensPFM] using h.2.2.2.2.2

theorem puncturedFano_macaulayWitnessRing_transfer
    {n : ℕ} (v : Fin n)
    (h_idem : (X v : MvPolynomial (Fin n) (ZMod 2)) * X v = X v)
    (hdeg : ∀ q : MvPolynomial (Fin n × Fin 7) (ZMod 2),
      (globalPhiBA q).totalDegree ≤ q.totalDegree)
    {d : ℕ} {p : MvPolynomial (Fin n × Fin 7) (ZMod 2)}
    (hp : MacaulayWitnessRing (puncturedFanoGensPFM v) d p) :
    MacaulayWitnessRing zeroGensPFM d (globalPhiBA p) := by
  apply globalPhiBA_macaulay_witness_ring_transfer
    (gensCompiled := puncturedFanoGensPFM v)
    (gensSource := zeroGensPFM)
    (hgen := puncturedFanoGensPFM_globalPhi_zero v h_idem)
    hdeg hp

