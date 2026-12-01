import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Lattice
import Mathlib.Tactic

/-!
# Sonnet Part K2: where the optimal-face decoder (Codex I.3 / ASI "Decoder 3A") works exactly.

`horn_decode`: if the support S of a scope's local table is closed under pointwise AND (Horn), the
sign assignment "false iff some support atom has false there" lies in S.  Combined with marginal
consistency this decodes every scope at once, for any number of scopes.
`dualhorn_decode` is the mirror (closed under OR).
-/
set_option linter.unusedVariables false
open Finset

namespace SonnetPartK2

theorem horn_decode {n : ℕ} (S : Finset (Fin n → Bool)) (hne : S.Nonempty)
    (hcl : ∀ a ∈ S, ∀ b ∈ S, a ⊓ b ∈ S) :
    ∃ s ∈ S, ∀ i, s i = true ↔ ∀ a ∈ S, a i = true := by
  refine ⟨S.inf' hne id, ?_, ?_⟩
  · exact Finset.inf'_mem (S : Set (Fin n → Bool)) (fun x hx y hy => hcl x hx y hy) S hne id
      (fun i hi => hi)
  · intro i
    constructor
    · intro h a ha
      have h2 := (Finset.inf'_le id ha) i
      rw [h] at h2
      by_contra hc
      have hf : a i = false := by simpa using hc
      simp only [id] at h2
      rw [hf] at h2
      exact absurd h2 (by simp)
    · intro h
      rw [Finset.inf'_apply hne id i]
      obtain ⟨a, ha, hea⟩ := Finset.exists_mem_eq_inf' hne (fun a : Fin n → Bool => id a i)
      rw [hea]
      exact h a ha

/-- Global assembly: variable values `V` read off from marginal supports are a model of every scope. -/
theorem horn_global {ι : Type*} {n : ℕ} (scopes : Type*) (vars : scopes → Fin n → ι)
    (S : scopes → Finset (Fin n → Bool)) (hne : ∀ m, (S m).Nonempty)
    (hcl : ∀ m, ∀ a ∈ S m, ∀ b ∈ S m, a ⊓ b ∈ S m)
    (V : ι → Bool)
    (hmarg : ∀ m i, V (vars m i) = true ↔ ∀ a ∈ S m, a i = true) :
    ∀ m, (fun i => V (vars m i)) ∈ S m := by
  intro m
  obtain ⟨s, hs, hsi⟩ := horn_decode (S m) (hne m) (hcl m)
  have : (fun i => V (vars m i)) = s := by
    funext i
    rw [Bool.eq_iff_iff]
    exact (hmarg m i).trans (hsi i).symm
  rw [this]; exact hs

theorem dualhorn_decode {n : ℕ} (S : Finset (Fin n → Bool)) (hne : S.Nonempty)
    (hcl : ∀ a ∈ S, ∀ b ∈ S, a ⊔ b ∈ S) :
    ∃ s ∈ S, ∀ i, s i = false ↔ ∀ a ∈ S, a i = false := by
  refine ⟨S.sup' hne id, ?_, ?_⟩
  · exact Finset.sup'_mem (S : Set (Fin n → Bool)) (fun x hx y hy => hcl x hx y hy) S hne id
      (fun i hi => hi)
  · intro i
    constructor
    · intro h a ha
      have h2 := (Finset.le_sup' id ha) i
      rw [h] at h2
      by_contra hc
      have hf : a i = true := by simpa using hc
      simp only [id] at h2
      rw [hf] at h2
      exact absurd h2 (by simp)
    · intro h
      rw [Finset.sup'_apply hne id i]
      obtain ⟨a, ha, hea⟩ := Finset.exists_mem_eq_sup' hne (fun a : Fin n → Bool => id a i)
      rw [hea]
      exact h a ha

end SonnetPartK2
