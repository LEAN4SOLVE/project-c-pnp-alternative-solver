import Mathlib
/-- linear-time duplicate check using a Nat bit-mask (kernel GMP arithmetic) -/
def idsNoDupB : List Nat → Nat → Bool
  | [], _ => true
  | a :: l, m => (m.testBit a == false) && idsNoDupB l (m ||| 2 ^ a)

theorem idsNoDupB_sound : ∀ (l : List Nat) (m : Nat), idsNoDupB l m = true →
    l.Nodup ∧ ∀ x ∈ l, m.testBit x = false
  | [], m, _ => ⟨List.nodup_nil, by simp⟩
  | a :: l, m, h => by
    simp only [idsNoDupB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨ha, hl⟩ := h
    obtain ⟨hnd, hx⟩ := idsNoDupB_sound l (m ||| 2 ^ a) hl
    refine ⟨List.nodup_cons.2 ⟨fun hmem => ?_, hnd⟩, ?_⟩
    · have := hx a hmem
      rw [Nat.testBit_or, Nat.testBit_two_pow_self] at this
      simp at this
    · intro x hxm
      rcases List.mem_cons.1 hxm with rfl | hxl
      · exact ha
      · have := hx x hxl
        rw [Nat.testBit_or] at this
        exact (Bool.or_eq_false_iff.mp this).1

def testIds : List Nat := (List.range 1500).map (fun i => (i * 7919) % 100003)
theorem testIds_nodup : testIds.Nodup := (idsNoDupB_sound _ 0 (by decide +kernel)).1
