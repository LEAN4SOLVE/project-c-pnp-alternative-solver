import Sonnet_PartL

namespace PartM.Switch
open SonnetPartL

/-- The complete switch core, as a unique assignment once d is selected. -/
theorem core_shape (a b c d e f h z : Bool)
    (hc : ∀ x ∈ coreClauses a b c d e f h z, x = true) :
    a = false ∧ b = false ∧ c = false ∧ e = d ∧ f = d ∧ h = false ∧ z = true := by
  revert hc
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases h <;> cases z <;> simp [coreClauses]

def encode (t : ℕ) (u : Bool) : Model t :=
  ⟨false,false,false,u,u,u,false,true,fun _ => true,
    by cases u <;> decide, by intro i; simp⟩

/-- Every model has just one free bit, for an arbitrary number of guards. -/
def modelEquiv (t : ℕ) : Model t ≃ Bool where
  toFun m := m.d
  invFun := encode t
  right_inv _ := rfl
  left_inv m := by
    have w := funext m.w_true
    obtain ⟨ha,hb,hc,he,hf,hh,hz⟩ := core_shape _ _ _ _ _ _ _ _ m.core
    rcases m with ⟨a,b,c,d,e,f,h,z,w',core,guards⟩
    simp only at ha hb hc he hf hh hz w
    subst a; subst b; subst c; subst e; subst f; subst h; subst z; subst w'
    rfl

theorem model_count (t : ℕ) : Nat.card (Model t) = 2 := by
  rw [Nat.card_congr (modelEquiv t),Nat.card_eq_fintype_card]; decide

#print axioms model_count
end PartM.Switch
