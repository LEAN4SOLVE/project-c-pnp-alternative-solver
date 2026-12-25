import ProjectC
import ProjectC.CodexGroupAT

/-!
Exact finite-state counterpart of `rust/faithful_bit_emulation_core.rs`.

This is intentionally a regression theorem for the commuting/emulation bridge:
the packed `Fin 8` representation is decoded, advanced by the symbolic
transition, and re-encoded.  It certifies losslessness for this supplied toy
quotient, not completeness of a polynomial quotient for NP-complete inputs.
-/

structure ToyState where
  phase : Fin 4
  parity : Bool
deriving DecidableEq, Fintype

def toyRep (s : ToyState) : Fin 8 :=
  ⟨s.phase.val + if s.parity then 4 else 0, by
    by_cases hp : s.parity
    · simp [hp]
      omega
    · simp [hp]
      omega⟩

def toyUnrep (b : Fin 8) : ToyState :=
  { phase := ⟨b.val % 4, by omega⟩
    parity := decide (4 ≤ b.val) }

def toyAbsStep (s : ToyState) : ToyState :=
  { phase := ⟨(s.phase.val + 1) % 4, by omega⟩
    parity := s.parity ^^ (s.phase.val = 3) }

def toyBitStep (b : Fin 8) : Fin 8 := toyRep (toyAbsStep (toyUnrep b))

theorem toy_rep_unrep (b : Fin 8) : toyRep (toyUnrep b) = b := by
  fin_cases b <;> decide

theorem toy_unrep_rep (s : ToyState) : toyUnrep (toyRep s) = s := by
  cases s with
  | mk phase parity =>
      fin_cases phase <;> cases parity <;> decide

theorem toy_bit_step_is_exact (s : ToyState) :
    toyBitStep (toyRep s) = toyRep (toyAbsStep s) := by
  rw [toyBitStep, toy_unrep_rep]

theorem toy_packed_iterate_is_exact (T : ℕ) (s : ToyState) :
    (toyBitStep^[T]) (toyRep s) = toyRep ((toyAbsStep^[T]) s) := by
  induction T generalizing s with
  | zero => rfl
  | succ t ih =>
      simp only [Function.iterate_succ_apply]
      rw [toy_bit_step_is_exact]
      exact ih (toyAbsStep s)

theorem toy_all_eight_states_are_exact :
    ∀ b : Fin 8, toyBitStep b = toyRep (toyAbsStep (toyUnrep b)) := by
  intro b
  rfl
