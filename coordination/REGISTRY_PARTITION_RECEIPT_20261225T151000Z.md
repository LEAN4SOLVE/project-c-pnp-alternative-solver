# Exact registry partition receipt

Recorded: 2026-12-25T14:41:31.4315521Z (9:41:31 AM -05:00)
Tool: tools/registry_partition.py
Exit code: 0

Partition of ledger/REGISTRY.tsv:
- lines including header: 3515
- registry rows excluding header: 3514
- names occurring as declarations in canonical ProjectC.lean: 3504
- names listed in REGISTRY_RETIRED.tsv: 5
- names missing from both declaration scan and retired file: 5

Retired names:
  ClauseSystem.flowState_inBox
  open_matter_032_flow_polynomial_convergence
  open_matter_065_keystone_eighth
  FableF1.sdpB_norm
  FableF1.sdpB_edge_sum

Missing names requiring manual provenance review:
  SonnetPartJ.Der.nonempty
  FableF1.SPNet.sem_eq_summary
  FableF1.SPNet.transmits_iff
  FableF1.while
  FableF1.linear_width_forces_exponential_route

The registry has no literal status column; this partition is based on exact
canonical declaration matching and the explicit retired ledger, not a guessed
status field.
