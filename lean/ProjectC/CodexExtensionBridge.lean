import ProjectC

/-! Concrete local bridge for Mechanism 15: the two quadratic extension
variables are not merely a degree heuristic.  The equations have a unique
Boolean witness and preserve the exact weight-{1,4} predicate. -/

def weight14Bool (a b c d : Bool) : Bool :=
  ((a && b) ^^ (a && c) ^^ (a && d) ^^ (b && c) ^^ (b && d) ^^ (c && d) = false) &&
  ((true ^^ a ^^ b ^^ c ^^ d ^^ (a && b && c && d)) = false)

def extWeight14Bool (a b c d w u : Bool) : Bool :=
  (w = (a && b)) && (u = (c && d)) &&
  ((a && b) ^^ (a && c) ^^ (a && d) ^^ (b && c) ^^ (b && d) ^^ (c && d) = false) &&
  ((true ^^ a ^^ b ^^ c ^^ d ^^ (w && u)) = false)

theorem extension_bridge_unique :
    ∀ a b c d w u w' u' : Bool,
      extWeight14Bool a b c d w u = true →
      extWeight14Bool a b c d w' u' = true →
      w = w' ∧ u = u' := by
  decide

theorem extension_bridge_sat_iff :
    ∀ a b c d : Bool,
      weight14Bool a b c d = true ↔
        ∃ w u : Bool, extWeight14Bool a b c d w u = true := by
  decide

theorem extension_bridge_quartic_rewrite :
    ∀ a b c d w u : Bool,
      w = (a && b) → u = (c && d) →
      (a && b && c && d) = (w && u) := by
  decide

theorem extension_bridge_weight14_preservation :
    ∀ a b c d w u : Bool,
      w = (a && b) → u = (c && d) →
      weight14Bool a b c d =
        (((a && b) ^^ (a && c) ^^ (a && d) ^^ (b && c) ^^ (b && d) ^^ (c && d) = false) &&
          ((true ^^ a ^^ b ^^ c ^^ d ^^ (w && u)) = false)) := by
  decide
