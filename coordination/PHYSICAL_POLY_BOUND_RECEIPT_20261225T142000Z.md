# Physical polynomial bound formalization receipt

Recorded: 2026-12-25T14:11:45.0599936Z (9:11:45 AM -05:00)

Created lean/CodexPhysicalPoly.lean and integrated it as
ProjectC.CodexPhysicalPoly.

Theorems:
- PolyResourceBound: one uniform finite C and exponent c for all n,m;
- EventualPolyResourceBound: an eventual bound above one threshold;
- poly_bound_implies_eventual;
- ventual_plus_prefix_at_same_threshold_gives_poly;
- ounded_exponent_is_the_alternative_polynomial_condition;
- local fitted slopes alone are deliberately not promoted to a global bound.

Build:
  lake build ProjectC.CodexPhysicalPoly -> exit 0
  lake env lean CodexBridgeBundle.lean -> exit 0

This formalizes the owner's intended alternative criterion: the exponent must
remain under one finite uniform threshold as n,m grow, with finite prefixes
handled separately. It also records the blindspot that fitted exponents or
local stability do not establish a uniform global bound.
