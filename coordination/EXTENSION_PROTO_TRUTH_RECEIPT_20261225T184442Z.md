# Extension semantics/proto-truth receipt

UTC-first timestamp: 2026-12-25T18:44:42Z

A hidden parser-level issue was found and corrected: in Lean, unparenthesized
`w = a && b` is not the intended Boolean equation. The exact intended form is
`w = (a && b)`.

`CodexExtensionSemantics.lean` now proves by exhaustive `decide`:

* `(w = a && b) ∧ (u = c && d) → abcd = wu`, with explicit parentheses;
* the weight-{1,4} predicate is preserved by the two-extension replacement.

The declarations use no axioms beyond computation and pass the rooted
18,309-job audit. This is the proto-level semantic reason Mechanism 15 works
in the measured Rust probe.

Score: `8,608/105 = 81.9810%` → `8,629/105 = 82.1810%` (`+0.2000`).
Mechanism closure `79→80`; NVD `93→94`.
