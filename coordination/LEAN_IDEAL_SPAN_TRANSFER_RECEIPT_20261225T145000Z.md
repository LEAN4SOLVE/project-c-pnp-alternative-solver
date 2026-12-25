# Ideal span/refutation transfer extension receipt

Recorded: 2026-12-25T14:36:10.6077607Z (9:36:10 AM -05:00)

Extended CodexIdealBridge.lean with:
- codex_map_span_le_of_generator_images;
- codex_span_refutation_transfer.

These prove that if every generator maps into the source ideal, then a compiled
ideal membership proof 1 ∈ Ideal.span (Set.range gens) transfers to 1 in the
source ideal. This is the next formal step beyond the earlier abstract ideal
bridge.

Build:
  lake build ProjectC.CodexIdealBridge -> exit 0
  lake env lean CodexBridgeBundle.lean -> exit 0
