import Mathlib.Tactic

/-! Follow-up to Sonnet's K-5: majority closure determines any finite
relation from its binary projections, but local unary support can fail to
detect an inconsistent triangle even for affine and majority-closed scopes. -/
namespace SupportClosure
def maj (a b c : Bool) := (a && b) || (a && c) || (b && c)
theorem majority_laws (a b : Bool) : maj a a b = a ∧ maj a b a = a ∧ maj b a a = a := by decide +revert

variable {I : Type*} [DecidableEq I]
def AgreesOn (u v : I → Bool) (T : Finset I) := ∀ i ∈ T, v i = u i

/-- Finite scopes of any arity. Include the empty and unary projections so
that the statement works also for arities zero and one. -/
theorem binary_envelope (S : (I → Bool) → Prop) (u : I → Bool) (A : Finset I)
    (closed : ∀ x y z, S x → S y → S z → S (fun i => maj (x i) (y i) (z i)))
    (small : ∀ T ⊆ A, T.card ≤ 2 → ∃ x, S x ∧ AgreesOn u x T) :
    ∃ x, S x ∧ AgreesOn u x A := by
  induction A using Finset.strongInductionOn
  rename_i A ih
  by_cases few : A.card ≤ 2
  · exact small A (Finset.Subset.refl _) few
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp (Nat.lt_of_not_ge few)
  have withoutCoord (i : I) (hi : i ∈ A) := ih (A.erase i) (Finset.erase_ssubset hi)
    (fun T ht => small T (ht.trans (Finset.erase_subset ..)))
  obtain ⟨x,hx,xok⟩ := withoutCoord a ha
  obtain ⟨y,hy,yok⟩ := withoutCoord b hb
  obtain ⟨z,hz,zok⟩ := withoutCoord c hc
  refine ⟨_,closed x y z hx hy hz,?_⟩
  intro i hi
  change maj (x i) (y i) (z i) = u i
  by_cases ea : i=a
  · subst i
    rw [yok _ (Finset.mem_erase.mpr ⟨hab,hi⟩),zok _ (Finset.mem_erase.mpr ⟨hac,hi⟩)]
    exact (majority_laws _ _).2.2
  by_cases eb : i=b
  · subst i
    rw [xok _ (Finset.mem_erase.mpr ⟨ea,hi⟩),zok _ (Finset.mem_erase.mpr ⟨hbc,hi⟩)]
    exact (majority_laws _ _).2.1
  rw [xok _ (Finset.mem_erase.mpr ⟨ea,hi⟩),yok _ (Finset.mem_erase.mpr ⟨eb,hi⟩)]
  exact (majority_laws _ _).1

theorem complement_polymorphisms (a b c : Bool) :
    maj (!a) (!b) (!c) = !(maj a b c) ∧
    ((!a) ^^ (!b) ^^ (!c)) = !(a ^^ b ^^ c) := by decide +revert
theorem odd_cycle (x y z : Bool) : ¬(x ≠ y ∧ y ≠ z ∧ z ≠ x) := by decide +revert
theorem horn_spurious_atom (x y z : Bool) :
    ((!x || y) && (!y || z) && (!x || !z)) = true → x = false := by decide +revert
#print axioms binary_envelope
#print axioms odd_cycle
end SupportClosure
