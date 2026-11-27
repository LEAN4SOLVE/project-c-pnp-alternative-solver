import Mathlib
def idsNoDup : List Nat → Bool
  | [] => true
  | a :: l => !(l.contains a) && idsNoDup l

theorem idsNoDup_sound : ∀ l : List Nat, idsNoDup l = true → l.Nodup
  | [] , _ => List.nodup_nil
  | a :: l, h => by
    simp only [idsNoDup, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.2 ⟨by simpa using h.1, idsNoDup_sound l h.2⟩

def testIds : List Nat := (List.range 1500).map (fun i => (i * 7919) % 100003)
theorem testIds_nodup : testIds.Nodup := idsNoDup_sound _ (by decide +kernel)
