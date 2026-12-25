import ProjectC

/-! Exhaustive local Boolean semantics for the two-extension-variable gadget. -/

theorem extension_variables_rewrite_quartic_exhaustive :
    ∀ a b c d w u : Bool,
      w = (a && b) → u = (c && d) →
      (a && b && c && d) = (w && u) := by
  decide

theorem extension_variables_preserve_weight14_exhaustive :
    ∀ a b c d w u : Bool,
      w = (a && b) → u = (c && d) →
      (true ^^ a ^^ b ^^ c ^^ d ^^ (a && b && c && d)) =
        (true ^^ a ^^ b ^^ c ^^ d ^^ (w && u)) := by
  decide
