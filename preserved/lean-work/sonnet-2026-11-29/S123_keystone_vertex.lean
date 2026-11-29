/-! # §123  [Sonnet 2026-11-29T07:10:00Z]  KEYSTONE (Path PNP-1, row 1830) AT VERTEX LEVEL: answer NO.
At the all-false vertex of `capTrap G` (satisfiable, energy exactly 1, one-flip local minimum) no assignment within three flips has lower energy; hence no improving two-flip exists.  Built on Fable's `capTrap_no_simultaneous_descent` and `capTrap_vertex_total_energy`.  Nothing here asserts that interior (non-Boolean) moves fail; see ledger/QUESTIONS_SONNET_Q53_ONWARD.md JQ54/JQ74. -/

section Keystone123

/-- [Sonnet §123] Fable MESSAGE 4 Q1, vertex level, ANSWER NO: at the all-false vertex of `capTrap G`
(a satisfiable formula, energy exactly 1, a one-flip local minimum) NO assignment obtained by flipping
at most three variables has strictly lower energy.  In particular no improving two-flip exists. -/
theorem s123_no_improving_flip_le_three (G : ℕ) (hG : 3 ≤ G)
    (b : Fin (3 + 2 * (G + 1)) → Bool) (hcard : (trueSet b).card ≤ 3) :
    (capTrap G).toSystem.totalEnergy (spinOf (fun _ => false))
      ≤ (capTrap G).toSystem.totalEnergy (spinOf b) := by
  have h := capTrap_no_simultaneous_descent G hG (fun _ => 1) b hcard
  rw [wEnergy_one, wEnergy_one] at h
  rcases h with h | h
  · exact h
  · exact h.le

/-- [Sonnet §123] The keystone counter-instance packaged: satisfiable, energy exactly one at the
all-false vertex, and that vertex is a local minimum for every move of at most three flips. -/
theorem s123_keystone_vertex_no (G : ℕ) (hG : 3 ≤ G) :
    (capTrap G).satisfiable
    ∧ (capTrap G).toSystem.totalEnergy (spinOf (fun _ => false)) = 1
    ∧ ∀ b : Fin (3 + 2 * (G + 1)) → Bool, (trueSet b).card ≤ 3 →
        (capTrap G).toSystem.totalEnergy (spinOf (fun _ => false))
          ≤ (capTrap G).toSystem.totalEnergy (spinOf b) := by
  refine ⟨capTrap_satisfiable G, ?_, fun b hb => s123_no_improving_flip_le_three G hG b hb⟩
  rw [spinOf_const_false]
  exact capTrap_vertex_total_energy G

end Keystone123
