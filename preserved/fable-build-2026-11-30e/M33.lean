import Base

noncomputable section

/-! # §186  [Fable] The product-triangle relaxation as an object, two more forcing rows, and an
exponential lower bound on the control-rank solver

Timestamp 2026-11-30T19:10Z — Fable (Claude Fable 5.2).

* §186.1  `s186_TriClosed`: the relaxation cut out by the unit coordinate and every product triangle
  of §181, as a predicate on lift points.  The moment body lies in it.  Inside it, with NO reference
  to the body: every coordinate lies in `[-1, 1]`; a coordinate pinned at `±1` acts multiplicatively
  (`Y(P Δ Q) = p · Y(Q)`); pinned coordinates are closed under symmetric difference; and two
  derivations pinning one monomial to opposite signs leave the relaxation EMPTY.  This is the
  canonical-lift statement of what Sonnet measured in §182 and Codex abstracted in §183: the
  relaxation performs width-three GF(2) elimination by itself.
* §186.2  Two more rows of the ASI's unproved FQ-005 forcing table: six forbidden patterns leaving an
  antipodal pair pin all three pair moments; six leaving an edge pin two singletons and their pair.
* §186.3  SCRUTINY OF THE CONTROL-RANK SOLVER of §183, as a theorem.  A leaf of that solver is a
  region on which every AND gate has been made affine by fixing one of `a`, `b`, `a + b`.  On `m`
  gates over disjoint variable pairs every such region holds exactly `2^m` of the `4^m` assignments
  (`s186_region_card`), so ANY cover of a set of assignments by such regions has at least
  `|set| / 2^m` members (`s186_cover_card_le`), and a cover of everything has at least `2^m`
  (`s186_cover_needs_exponentially_many`).  The control rank is therefore `m` there and the `3^r`
  cost is not an artifact of the search order.  Scope: this bounds full leaves; a solver that prunes
  a subtree because the fixed controls are already affinely inconsistent is not counted, and
  independent components can be split first.  It says the parameter is linear on generic gate
  structure, which is the content of the remaining step.
-/

/-! ## §186.1  The product-triangle relaxation -/

/-- [Fable] The relaxation: unit coordinate, and every signed product triangle. -/
def s186_TriClosed {n : ℕ} (Y : cLiftIndex n → ℝ) : Prop :=
  (∀ E : cLiftIndex n, E.val = ∅ → Y E = 1) ∧
  ∀ P Q W : cLiftIndex n, W.val = (P.val \ Q.val) ∪ (Q.val \ P.val) →
    ∀ e1 e2 : ℝ, (e1 = 1 ∨ e1 = -1) → (e2 = 1 ∨ e2 = -1) →
      e1 * Y P + e2 * Y Q - e1 * e2 * Y W ≤ 1

/-- [Fable] It is an outer relaxation of the moment body, every `n`. -/
theorem s186_body_triClosed {n : ℕ} {Y : cLiftIndex n → ℝ} (hY : s117_InMomentBody Y) :
    s186_TriClosed Y :=
  ⟨fun E hE => s134_hull_empty_coord hY E hE,
   fun P Q W hW e1 e2 h1 h2 => s181_symmDiff_triangle_body P Q W hW e1 e2 h1 h2 hY⟩

/-- [Fable] Every coordinate of a point of the relaxation lies in `[-1, 1]`. -/
theorem s186_triClosed_abs_le {n : ℕ} {Y : cLiftIndex n → ℝ} (h : s186_TriClosed Y)
    (P : cLiftIndex n) : -1 ≤ Y P ∧ Y P ≤ 1 := by
  have hE : (⟨∅, by simp⟩ : cLiftIndex n).val = (P.val \ P.val) ∪ (P.val \ P.val) := by simp
  have hu := h.1 ⟨∅, by simp⟩ rfl
  have a := h.2 P P ⟨∅, by simp⟩ hE 1 1 (Or.inl rfl) (Or.inl rfl)
  have b := h.2 P P ⟨∅, by simp⟩ hE (-1) (-1) (Or.inr rfl) (Or.inr rfl)
  constructor <;> linarith

/-- [Fable] **A pinned coordinate acts multiplicatively.** -/
theorem s186_pin_multiplicative {n : ℕ} {Y : cLiftIndex n → ℝ} (h : s186_TriClosed Y)
    (P Q W : cLiftIndex n) (hW : W.val = (P.val \ Q.val) ∪ (Q.val \ P.val))
    (p : ℝ) (hp : p = 1 ∨ p = -1) (hP : Y P = p) : Y W = p * Y Q := by
  have a := h.2 P Q W hW p 1 hp (Or.inl rfl)
  have b := h.2 P Q W hW p (-1) hp (Or.inr rfl)
  rw [hP] at a b
  rcases hp with rfl | rfl <;> linarith

/-- [Fable] Pinned coordinates are closed under symmetric difference: width-three GF(2)
elimination, performed by the relaxation. -/
theorem s186_pinned_closed {n : ℕ} {Y : cLiftIndex n → ℝ} (h : s186_TriClosed Y)
    (P Q W : cLiftIndex n) (hW : W.val = (P.val \ Q.val) ∪ (Q.val \ P.val))
    (p q : ℝ) (hp : p = 1 ∨ p = -1) (hP : Y P = p) (hQ : Y Q = q) : Y W = p * q := by
  rw [s186_pin_multiplicative h P Q W hW p hp hP, hQ]

/-- [Fable] **Two derivations pinning one monomial to opposite signs empty the relaxation.** -/
theorem s186_opposite_pins_refute {n : ℕ} {Y : cLiftIndex n → ℝ} (h : s186_TriClosed Y)
    (P Q : cLiftIndex n) (hPQ : P.val = Q.val) (p q : ℝ) (hp : p = 1 ∨ p = -1)
    (hP : Y P = p) (hQ : Y Q = q) (hne : p * q = -1) : False := by
  have hE : (⟨∅, by simp⟩ : cLiftIndex n).val = (P.val \ Q.val) ∪ (Q.val \ P.val) := by
    simp [hPQ]
  have h1 := s186_pinned_closed h P Q ⟨∅, by simp⟩ hE p q hp hP hQ
  have hu := h.1 ⟨∅, by simp⟩ rfl
  linarith

/-! ## §186.2  Two more forcing rows -/

/-- [Fable] Six forbidden patterns leaving the antipodal pair `(a,b,c)`, `(-a,-b,-c)`: all three
pair moments are pinned. -/
theorem s186_six_antipodal_pins_pairs (M : PartE.Triple) (a b c : ℝ)
    (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hc : c ^ 2 = 1) (hn : M.unit = 1)
    (h1 : PartE.atom M (-a) b c = 0) (h2 : PartE.atom M a (-b) c = 0)
    (h3 : PartE.atom M a b (-c) = 0) (h4 : PartE.atom M (-a) (-b) c = 0)
    (h5 : PartE.atom M (-a) b (-c) = 0) (h6 : PartE.atom M a (-b) (-c) = 0) :
    M.xy = a * b ∧ M.xz = a * c ∧ M.yz = b * c := by
  have kxy : a * b * M.xy = 1 := by
    have e : PartE.atom M (-a) b c + PartE.atom M (-a) b (-c) + PartE.atom M a (-b) c
        + PartE.atom M a (-b) (-c) = (M.unit - a * b * M.xy) / 2 := by unfold PartE.atom; ring
    rw [h1, h5, h2, h6, hn] at e; linarith
  have kxz : a * c * M.xz = 1 := by
    have e : PartE.atom M (-a) b c + PartE.atom M (-a) (-b) c + PartE.atom M a b (-c)
        + PartE.atom M a (-b) (-c) = (M.unit - a * c * M.xz) / 2 := by unfold PartE.atom; ring
    rw [h1, h4, h3, h6, hn] at e; linarith
  have kyz : b * c * M.yz = 1 := by
    have e : PartE.atom M a (-b) c + PartE.atom M (-a) (-b) c + PartE.atom M a b (-c)
        + PartE.atom M (-a) b (-c) = (M.unit - b * c * M.yz) / 2 := by unfold PartE.atom; ring
    rw [h2, h4, h3, h5, hn] at e; linarith
  refine ⟨?_, ?_, ?_⟩
  · linear_combination a * b * kxy - M.xy * (b ^ 2 * ha + hb)
  · linear_combination a * c * kxz - M.xz * (c ^ 2 * ha + hc)
  · linear_combination b * c * kyz - M.yz * (c ^ 2 * hb + hc)

/-- [Fable] Six forbidden patterns leaving the edge `(a,b,c)`, `(a,b,-c)`: two singletons and
their pair moment are pinned. -/
theorem s186_six_edge_pins_face (M : PartE.Triple) (a b c : ℝ)
    (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hn : M.unit = 1)
    (g1 : PartE.atom M (-a) b c = 0) (g2 : PartE.atom M (-a) b (-c) = 0)
    (g3 : PartE.atom M (-a) (-b) c = 0) (g4 : PartE.atom M (-a) (-b) (-c) = 0)
    (g5 : PartE.atom M a (-b) c = 0) (g6 : PartE.atom M a (-b) (-c) = 0) :
    M.x = a ∧ M.y = b ∧ M.xy = a * b := by
  have kx : a * M.x = 1 := by
    have e : PartE.atom M (-a) b c + PartE.atom M (-a) (-b) c + PartE.atom M (-a) b (-c)
        + PartE.atom M (-a) (-b) (-c) = (M.unit - a * M.x) / 2 := by unfold PartE.atom; ring
    rw [g1, g3, g2, g4, hn] at e; linarith
  have ky : b * M.y = 1 := by
    have e : PartE.atom M a (-b) c + PartE.atom M (-a) (-b) c + PartE.atom M a (-b) (-c)
        + PartE.atom M (-a) (-b) (-c) = (M.unit - b * M.y) / 2 := by unfold PartE.atom; ring
    rw [g5, g3, g6, g4, hn] at e; linarith
  have kxy : a * b * M.xy = 1 := by
    have e : PartE.atom M (-a) b c + PartE.atom M (-a) b (-c) + PartE.atom M a (-b) c
        + PartE.atom M a (-b) (-c) = (M.unit - a * b * M.xy) / 2 := by unfold PartE.atom; ring
    rw [g1, g2, g5, g6, hn] at e; linarith
  refine ⟨?_, ?_, ?_⟩
  · linear_combination a * kx - M.x * ha
  · linear_combination b * ky - M.y * hb
  · linear_combination a * b * kxy - M.xy * (b ^ 2 * ha + hb)

/-! ## §186.3  An exponential lower bound on covers by linearising regions -/

/-- [Fable] The three controls of an AND gate on `(a, b)`: `a`, `b`, or `a + b`. -/
def s186_form (k : Fin 3) (y : Bool × Bool) : Bool :=
  if k = 0 then y.1 else if k = 1 then y.2 else xor y.1 y.2

/-- [Fable] The affine replacement of the gate once a control is fixed at `b`. -/
def s186_lin (k : Fin 3) (b : Bool) (y : Bool × Bool) : Bool :=
  if k = 0 then (b && y.2) else if k = 1 then (y.1 && b) else (!b && y.1)

/-- [Fable] Fixing any one control makes the gate equal to its affine replacement (Codex's
criterion of §183, restated on Booleans). -/
theorem s186_gate_affine_on_fibre :
    ∀ (k : Fin 3) (b : Bool) (y : Bool × Bool), s186_form k y = b →
      (y.1 && y.2) = s186_lin k b y := by decide

/-- [Fable] Each control value is taken on exactly two of the four input pairs. -/
theorem s186_form_fibre_card : ∀ (k : Fin 3) (b : Bool),
    (Finset.univ.filter fun y : Bool × Bool => s186_form k y = b).card = 2 := by decide

/-- [Fable] A full leaf: one control fixed for every one of `m` gates on disjoint pairs. -/
def s186_region {m : ℕ} (c : Fin m → Fin 3) (v : Fin m → Bool) :
    Finset (Fin m → Bool × Bool) :=
  Fintype.piFinset fun i => Finset.univ.filter fun y : Bool × Bool => s186_form (c i) y = v i

/-- [Fable] Every full leaf holds exactly `2^m` of the `4^m` assignments. -/
theorem s186_region_card {m : ℕ} (c : Fin m → Fin 3) (v : Fin m → Bool) :
    (s186_region c v).card = 2 ^ m := by
  unfold s186_region
  rw [Fintype.card_piFinset]
  simp [s186_form_fibre_card]

/-- [Fable] **Any cover of a set of assignments by full leaves has at least `|set| / 2^m`
members.** -/
theorem s186_cover_card_le {m : ℕ} {ι : Type} [Fintype ι]
    (c : ι → Fin m → Fin 3) (v : ι → Fin m → Bool)
    (Sol : Finset (Fin m → Bool × Bool))
    (hcov : ∀ x ∈ Sol, ∃ j, x ∈ s186_region (c j) (v j)) :
    Sol.card ≤ Fintype.card ι * 2 ^ m := by
  classical
  have hsub : Sol ⊆ (Finset.univ : Finset ι).biUnion fun j => s186_region (c j) (v j) := by
    intro x hx
    obtain ⟨j, hj⟩ := hcov x hx
    exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hj⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le (s := (Finset.univ : Finset ι))
    (t := fun j => s186_region (c j) (v j))
  have h3 : ∑ j : ι, (s186_region (c j) (v j)).card = Fintype.card ι * 2 ^ m := by
    simp [s186_region_card]
  omega

/-- [Fable] **A cover of ALL assignments needs at least `2^m` full leaves.**  So on `m`
independent gates the control rank is `m` and the `3^r` cost of §183's solver is exponential for
every search order. -/
theorem s186_cover_needs_exponentially_many {m : ℕ} {ι : Type} [Fintype ι]
    (c : ι → Fin m → Fin 3) (v : ι → Fin m → Bool)
    (hcov : ∀ x : Fin m → Bool × Bool, ∃ j, x ∈ s186_region (c j) (v j)) :
    2 ^ m ≤ Fintype.card ι := by
  have h := s186_cover_card_le c v Finset.univ (fun x _ => hcov x)
  have h4 : (Finset.univ : Finset (Fin m → Bool × Bool)).card = 2 ^ m * 2 ^ m := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin, ← mul_pow]
  rw [h4] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.pos_of_ne_zero (by positivity))

end
