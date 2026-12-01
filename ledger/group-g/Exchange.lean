import Mathlib.Tactic
namespace GroupG.Exchange

/-- Predicates may be signed literals or whole subformulas. The chosen clause
covers every current model. Each discarded literal has a checked map of its
models into models realizing the retained literal. -/
theorem keep_one {X ι : Type*} (model : X → Prop) (lit : ι → X → Prop) (first : ι)
    (cover : ∀ x, model x → ∃ i, lit i x)
    (move : ι → X → X) (sound : ∀ i x, model x → lit i x → model (move i x))
    (pin : ∀ i x, lit i x → lit first (move i x)) :
    (∃ x, model x) ↔ ∃ x, model x ∧ lit first x := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨i,hi⟩ := cover x hx
    exact ⟨move i x,sound i x hx hi,pin i x hi⟩
  · rintro ⟨x,hx,_⟩; exact ⟨x,hx⟩

/-- A syntactic renaming certificate, with a preimage for each clause.
This is sufficient to transport any satisfying assignment. -/
theorem rename_model {V : Type*} (f : Finset (Finset (V × Bool))) (x : V → Bool)
    (r : V → V) (hcert : ∀ c ∈ f, ∃ d ∈ f, ∀ a ∈ d, ∃ b ∈ c, r b.1=a.1 ∧ b.2=a.2)
    (hx : ∀ c ∈ f, ∃ a ∈ c, x a.1=a.2) :
    ∀ c ∈ f, ∃ b ∈ c, (x ∘ r) b.1=b.2 := by
  intro c hc
  obtain ⟨d,hd,link⟩ := hcert c hc
  obtain ⟨a,ha,h⟩ := hx d hd
  obtain ⟨b,hb,hv,hs⟩ := link a ha
  exact ⟨b,hb,by simpa only [Function.comp_apply,hv,hs] using h⟩

/-- A retained branch can dominate every value threshold, not just SAT. -/
theorem keep_threshold {X : Type*} (cost : X → Nat) (kept : X → Prop)
    (choose : X → X) (pin : ∀ x, kept (choose x)) (better : ∀ x, cost (choose x) ≤ cost x)
    (t : Nat) : (∃ x, cost x ≤ t) ↔ ∃ y, kept y ∧ cost y ≤ t := by
  constructor
  · rintro ⟨x,hx⟩; exact ⟨choose x,pin x,(better x).trans hx⟩
  · rintro ⟨y,_,h⟩; exact ⟨y,h⟩
end GroupG.Exchange
