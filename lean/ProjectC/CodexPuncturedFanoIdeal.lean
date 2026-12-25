import ProjectC
import ProjectC.CodexGroupAU

noncomputable section

abbrev BooleanTarget := (Fin 1 → Bool) → ZMod 2

def targetX : BooleanTarget := fun a => if a 0 then 1 else 0

theorem target_char_two (z : BooleanTarget) : z + z = 0 := by
  funext a
  calc
    z a + z a = (2 : ZMod 2) * z a := by ring
    _ = 0 := by
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [h2]
      simp

theorem targetX_idempotent : targetX * targetX = targetX := by
  funext a
  cases h : a 0 <;> simp [targetX, h]

theorem punctured_fano_generator_images_vanish_in_boolean_target :
    let P := fun (u v w : BooleanTarget) =>
      1 + u + v + w + u * v + v * w + u * w
    let t0 := targetX; let t1 := targetX; let t2 := targetX
    let p := 1 + targetX; let q := targetX; let r := 1 + targetX; let s := 1 + targetX
    P t0 p q = 0 ∧ P t0 r s = 0 ∧ P t1 p r = 0 ∧
    P t1 q s = 0 ∧ P t2 p s = 0 ∧ P t2 q r = 0 := by
  dsimp
  have h := groupAU_thm3_punctured_fano_ring_substitution target_char_two targetX targetX_idempotent
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using h.1
  · simpa using h.2.1
  · simpa using h.2.1
  · simpa using h.2.2
  · simpa using h.2.1
  · simpa using h.2.2

