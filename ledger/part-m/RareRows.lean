import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace PartM.RareRows

/-- Any occurrence of k distinct symbols chooses k distinct positions. -/
theorem choose_positions {A : Type*} {m k : ℕ} (pattern : Fin k ↪ A)
    (word : Fin m → A) (h : ∀ i, ∃ j, word j = pattern i) :
    ∃ p : Fin k ↪ Fin m, ∀ i, word (p i) = pattern i := by
  classical
  let p := fun i => (h i).choose
  have ok (i) : word (p i) = pattern i := (h i).choose_spec
  exact ⟨⟨p,fun i j he => pattern.injective ((ok i).symm.trans ((congrArg word he).trans (ok j)))⟩,ok⟩

/-- Once k distinct positions in a word are fixed, its remaining m-k letters identify it. -/
theorem fixed_positions {q m k : ℕ} (p : Fin k ↪ Fin m) (a : Fin k → Fin q) :
    (Finset.univ.filter (fun w : Fin m → Fin q => ∀ i, w (p i) = a i)).card ≤ q^(m-k) := by
  classical
  let S := Finset.univ.map p
  let W := Finset.univ.filter (fun w : Fin m → Fin q => ∀ i, w (p i) = a i)
  let restrict : W → ((Sᶜ : Finset (Fin m)) → Fin q) := fun w i => w.val i.val
  have inj : Function.Injective restrict := by
    intro w z eq
    apply Subtype.ext
    funext j
    by_cases hj : j ∈ S
    · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hj
      exact ((Finset.mem_filter.mp w.property).2 i).trans ((Finset.mem_filter.mp z.property).2 i).symm
    · exact congrFun eq ⟨j,Finset.mem_compl.mpr hj⟩
  have hc := Fintype.card_le_of_injective restrict inj
  have cardS : S.card = k := by simp [S]
  change W.card ≤ q^(m-k)
  simpa only [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,Finset.card_compl,cardS] using hc

/-- A uniform word has at most |patterns| (m)_k q^(m-k) favorable samples.
Division by q^m gives the union bound for sampling clauses with replacement. -/
theorem some_pattern {q m k : ℕ} {R : Type*} [Fintype R] (patterns : R → Fin k ↪ Fin q) :
    (Finset.univ.filter (fun w : Fin m → Fin q => ∃ r, ∀ i, ∃ j, w j = patterns r i)).card ≤
      Fintype.card R * m.descFactorial k * q^(m-k) := by
  classical
  let sets := fun pair : R × (Fin k ↪ Fin m) =>
    Finset.univ.filter (fun w : Fin m → Fin q => ∀ i, w (pair.2 i) = patterns pair.1 i)
  have sub : Finset.univ.filter (fun w : Fin m → Fin q => ∃ r, ∀ i, ∃ j, w j = patterns r i) ⊆
       Finset.univ.biUnion sets := by
    intro w hw
    obtain ⟨r,h⟩ := (Finset.mem_filter.mp hw).2
    obtain ⟨p,hp⟩ := choose_positions _ _ h
    exact Finset.mem_biUnion.mpr ⟨(r,p),Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩⟩
  calc
    _ ≤ (Finset.univ.biUnion sets).card := Finset.card_le_card sub
    _ ≤ ∑ rp, (sets rp).card := Finset.card_biUnion_le
    _ ≤ ∑ _rp : R × (Fin k ↪ Fin m), q^(m-k) :=
      Finset.sum_le_sum (fun rp _ => fixed_positions rp.2 (patterns rp.1))
    _ = _ := by simp [Fintype.card_embedding_eq]

#print axioms some_pattern
end PartM.RareRows
