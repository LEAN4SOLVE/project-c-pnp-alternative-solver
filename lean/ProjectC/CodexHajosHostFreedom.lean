import ProjectC.CodexMergeCriterion
import Mathlib.Tactic

/-! The apparent host-side induction obligation is automatic from
edge-criticality. If deleting any edge `f` makes the host satisfiable, then
the resulting colouring satisfies every other edge, including the rooted
edge `e`. Thus it gives a nonconstant boundary profile after both `e` and
`f` are removed. This is the exact second-deletion relation used by the
criticality-preserving donor merge. -/

namespace ProjectC

def HostTwoDeletedRelation {I C : Type*}
    (edgeSat : I → C → Prop) (boundary : C → MergeProfile)
    (e f : I) (p : MergeProfile) : Prop :=
  ∃ c : C, boundary c = p ∧
    ∀ i : I, i ≠ e → i ≠ f → edgeSat i c

theorem critical_host_supplies_nonconstant_two_deletion_profile
    {I C : Type*} (edgeSat : I → C → Prop)
    (boundary : C → MergeProfile) (e : I)
    (hroot : ∀ c : C, edgeSat e c → ¬ profileMono (boundary c))
    (hcritical : ∀ f : I, ∃ c : C, ∀ i : I, i ≠ f → edgeSat i c) :
    ∀ f : I, f ≠ e →
      ∃ p : MergeProfile,
        HostTwoDeletedRelation edgeSat boundary e f p ∧
        ¬ profileMono p := by
  intro f hfe
  obtain ⟨c, hc⟩ := hcritical f
  refine ⟨boundary c, ⟨c, rfl, ?_⟩, hroot c (hc e (Ne.symm hfe))⟩
  intro i _ hif
  exact hc i hif

end ProjectC
