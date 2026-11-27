import Init

namespace Sheet005

/-- At a Boolean vertex each violated clause contributes the base,
and each satisfied clause contributes one to the exponential sum. -/
def vertexPartition (base : Nat) : List Bool → Nat
  | [] => 0
  | violated :: rest => (if violated then base else 1) + vertexPartition base rest

theorem vertexPartition_eq (extra : Nat) (flags : List Bool) :
    vertexPartition (extra + 1) flags =
      flags.length + extra * flags.count true := by
  induction flags with
  | nil => simp [vertexPartition]
  | cons v vs ih =>
    cases v <;> simp [vertexPartition, ih, Nat.mul_add] <;> omega

/-- For two assignments of the same formula, comparing partition sums
compares exactly their violation counts whenever the base exceeds one. -/
theorem vertexPartition_lt_iff (extra : Nat) (a b : List Bool)
    (h : a.length = b.length) :
    vertexPartition (extra + 2) a < vertexPartition (extra + 2) b ↔
      a.count true < b.count true := by
  rw [vertexPartition_eq (extra + 1), vertexPartition_eq (extra + 1), h]
  simp

/-- Exact decoding from the unlogged partition sum at a Boolean vertex. -/
theorem vertexPartition_decode (extra : Nat) (flags : List Bool) :
    (vertexPartition (extra + 2) flags - flags.length) / (extra + 1) =
      flags.count true := by
  rw [vertexPartition_eq (extra + 1)]
  simp

/-- A move in any specified neighborhood strictly improves the vertex score
exactly when that same neighborhood contains an assignment with fewer violations. -/
theorem vertexPartition_improving_move_iff (extra : Nat) (start : List Bool)
    (reachable : List Bool → Prop)
    (fixedSize : ∀ v, reachable v → v.length = start.length) :
    (∃ v, reachable v ∧ vertexPartition (extra + 2) v < vertexPartition (extra + 2) start) ↔
      ∃ v, reachable v ∧ v.count true < start.count true := by
  constructor
  · rintro ⟨v, hv, h⟩
    exact ⟨v, hv, (vertexPartition_lt_iff extra v start (fixedSize v hv)).mp h⟩
  · rintro ⟨v, hv, h⟩
    exact ⟨v, hv, (vertexPartition_lt_iff extra v start (fixedSize v hv)).mpr h⟩

end Sheet005
