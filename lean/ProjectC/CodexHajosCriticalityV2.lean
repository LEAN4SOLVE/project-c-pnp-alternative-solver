import ProjectC.CodexFanoDonorProfilesV2
import Mathlib.Tactic

/-! Semantic preservation of edge-critical non-2-colourability under the
Fano-donor Hajós merge. The construction deletes one host edge and one Fano
edge, identifies the roots, and adds `{host.a, host.b, donor.d}`. The theorem
quantifies over an arbitrary host NAE-3 system, not a sampled chain. Structural
membership (pair-linearity, degrees, connectivity) is a separate theorem. -/

namespace ProjectC

def HostEdgeCritical {n m : ℕ} (edge : Fin m → Fin 3 → Fin n) : Prop :=
  (¬ ∃ a : Fin n → Bool, ∀ i : Fin m, naeClauseCheck a (edge i) = true) ∧
  (∀ f : Fin m, ∃ a : Fin n → Bool,
    ∀ i : Fin m, i ≠ f → naeClauseCheck a (edge i) = true)

set_option maxRecDepth 100000 in
theorem donor_fano_is_edge_critical : HostEdgeCritical donorFanoEdge := by
  constructor
  · exact donor_fano_full_is_unsatisfiable
  · intro f
    fin_cases f <;> decide

def HostExcept {n m : ℕ} (edge : Fin m → Fin 3 → Fin n)
    (e : Fin m) (a : Fin n → Bool) : Prop :=
  ∀ i : Fin m, i ≠ e → naeClauseCheck a (edge i) = true

def HostExceptTwo {n m : ℕ} (edge : Fin m → Fin 3 → Fin n)
    (e f : Fin m) (a : Fin n → Bool) : Prop :=
  ∀ i : Fin m, i ≠ e → i ≠ f → naeClauseCheck a (edge i) = true

theorem host_puncture_forces_monochromatic_root
    {n m : ℕ} (edge : Fin m → Fin 3 → Fin n) (e : Fin m)
    (hunsat : ¬ ∃ a : Fin n → Bool,
      ∀ i : Fin m, naeClauseCheck a (edge i) = true)
    (a : Fin n → Bool) (ha : HostExcept edge e a) :
    a (edge e 0) = a (edge e 1) ∧
    a (edge e 1) = a (edge e 2) := by
  classical
  by_contra hmono
  have hsat : naeClauseCheck a (edge e) = true :=
    (nae_clause_check_iff_not_all_equal a (edge e)).2 hmono
  apply hunsat
  refine ⟨a, ?_⟩
  intro i
  by_cases hie : i = e
  · simpa [hie] using hsat
  · exact ha i hie

theorem host_puncture_has_both_root_colours
    {n m : ℕ} (edge : Fin m → Fin 3 → Fin n) (e : Fin m)
    (hcrit : HostEdgeCritical edge) (b : Bool) :
    ∃ a : Fin n → Bool,
      HostExcept edge e a ∧ a (edge e 0) = b ∧
      a (edge e 1) = b ∧ a (edge e 2) = b := by
  obtain ⟨a, ha⟩ := hcrit.2 e
  have hm := host_puncture_forces_monochromatic_root edge e hcrit.1 a ha
  by_cases hroot : a (edge e 0) = b
  · exact ⟨a, ha, hroot, hm.1.symm.trans hroot,
      hm.2.symm.trans (hm.1.symm.trans hroot)⟩
  · let a' : Fin n → Bool := fun v => !(a v)
    have ha' : HostExcept edge e a' := by
      intro i hne
      simpa [a', nae_clause_check_complement_invariant] using ha i hne
    have hb : a' (edge e 0) = b := by
      dsimp [a']
      cases h : a (edge e 0) <;> cases b <;> simp_all
    have hm' := host_puncture_forces_monochromatic_root edge e hcrit.1 a' ha'
    exact ⟨a', ha', hb, hm'.1.symm.trans hb,
      hm'.2.symm.trans (hm'.1.symm.trans hb)⟩

theorem host_two_deletions_release_root_edge
    {n m : ℕ} (edge : Fin m → Fin 3 → Fin n) (e f : Fin m)
    (hcrit : HostEdgeCritical edge) (hef : e ≠ f) :
    ∃ a : Fin n → Bool,
      HostExceptTwo edge e f a ∧
      naeClauseCheck a (edge e) = true := by
  obtain ⟨a, ha⟩ := hcrit.2 f
  refine ⟨a, ?_, ha e hef⟩
  intro i _ hif
  exact ha i hif

theorem nae_rotation (x y z : Bool) :
    cNAEAU x y z = true → cNAEAU y z x = true := by
  cases x <;> cases y <;> cases z <;> decide

def FanoDonorMergeFull {n m : ℕ}
    (edge : Fin m → Fin 3 → Fin n) (e : Fin m) : Prop :=
  ∃ a : Fin n → Bool, ∃ b : Fin 7 → Bool,
    a (edge e 0) = b (donorFanoEdge 0 0) ∧
    HostExcept edge e a ∧
    donorFanoProperExcept 0 0 b = true ∧
    cNAEAU (a (edge e 1)) (a (edge e 2))
      (b (donorFanoEdge 0 2)) = true

def FanoDonorMergeWithoutHost {n m : ℕ}
    (edge : Fin m → Fin 3 → Fin n) (e f : Fin m) : Prop :=
  ∃ a : Fin n → Bool, ∃ b : Fin 7 → Bool,
    a (edge e 0) = b (donorFanoEdge 0 0) ∧
    HostExceptTwo edge e f a ∧
    donorFanoProperExcept 0 0 b = true ∧
    cNAEAU (a (edge e 1)) (a (edge e 2))
      (b (donorFanoEdge 0 2)) = true

def FanoDonorMergeWithoutDonor {n m : ℕ}
    (edge : Fin m → Fin 3 → Fin n) (e : Fin m) (g : Fin 7) : Prop :=
  ∃ a : Fin n → Bool, ∃ b : Fin 7 → Bool,
    a (edge e 0) = b (donorFanoEdge 0 0) ∧
    HostExcept edge e a ∧
    donorFanoProperExcept 0 g b = true ∧
    cNAEAU (a (edge e 1)) (a (edge e 2))
      (b (donorFanoEdge 0 2)) = true

def FanoDonorMergeWithoutNew {n m : ℕ}
    (edge : Fin m → Fin 3 → Fin n) (e : Fin m) : Prop :=
  ∃ a : Fin n → Bool, ∃ b : Fin 7 → Bool,
    a (edge e 0) = b (donorFanoEdge 0 0) ∧
    HostExcept edge e a ∧
    donorFanoProperExcept 0 0 b = true

theorem fano_donor_merge_preserves_edge_criticality
    {n m : ℕ} (edge : Fin m → Fin 3 → Fin n) (e : Fin m)
    (hcrit : HostEdgeCritical edge) :
    (¬ FanoDonorMergeFull edge e) ∧
    (∀ f : Fin m, f ≠ e → FanoDonorMergeWithoutHost edge e f) ∧
    (∀ g : Fin 7, g ≠ 0 → FanoDonorMergeWithoutDonor edge e g) ∧
    FanoDonorMergeWithoutNew edge e := by
  constructor
  · rintro ⟨a, b, hroot, ha, hb, hnew⟩
    have hmono := host_puncture_forces_monochromatic_root edge e hcrit.1 a ha
    have hdb := donor_fano_puncture_forces_constant_edge 0 b hb
    have hval : b (donorFanoEdge 0 2) = a (edge e 0) := by
      calc
        b (donorFanoEdge 0 2) = b (donorFanoEdge 0 1) := hdb.2.symm
        _ = b (donorFanoEdge 0 0) := hdb.1.symm
        _ = a (edge e 0) := hroot.symm
    have h1 : a (edge e 1) = a (edge e 0) := hmono.1.symm
    have h2 : a (edge e 2) = a (edge e 0) := hmono.2.symm.trans hmono.1.symm
    rw [h1, h2, hval] at hnew
    cases h : a (edge e 0) <;> simp [cNAEAU, h] at hnew
  constructor
  · intro f hfe
    obtain ⟨a, ha, he⟩ := host_two_deletions_release_root_edge edge e f hcrit (Ne.symm hfe)
    obtain ⟨b, hb, hroot⟩ := donor_fano_puncture_has_both_root_colours 0 0 (a (edge e 0))
    have hdb := donor_fano_puncture_forces_constant_edge 0 b hb
    refine ⟨a, b, hroot.symm, ha, hb, ?_⟩
    have hval : b (donorFanoEdge 0 2) = a (edge e 0) := by
      calc
        b (donorFanoEdge 0 2) = b (donorFanoEdge 0 1) := hdb.2.symm
        _ = b (donorFanoEdge 0 0) := hdb.1.symm
        _ = a (edge e 0) := hroot
    rw [hval]
    exact nae_rotation _ _ _ he
  constructor
  · intro g hge
    obtain ⟨a, ha, hroot, ha1, ha2⟩ := host_puncture_has_both_root_colours edge e hcrit false
    obtain ⟨b, hb, hb0, hb2⟩ :=
      donor_fano_two_deletions_separate_each_freed_terminal_oriented
        0 g (Ne.symm hge) 0 2 (by decide) false
    refine ⟨a, b, hroot.trans hb0.symm, ha, hb, ?_⟩
    rw [ha1, ha2]
    cases h : b (donorFanoEdge 0 2) <;> simp_all [cNAEAU]
  · obtain ⟨a, ha, hroot, _, _⟩ := host_puncture_has_both_root_colours edge e hcrit false
    obtain ⟨b, hb, hb0⟩ := donor_fano_puncture_has_both_root_colours 0 0 false
    exact ⟨a, b, hroot.trans hb0.symm, ha, hb⟩

end ProjectC
