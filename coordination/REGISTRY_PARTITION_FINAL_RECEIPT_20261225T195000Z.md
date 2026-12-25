# Final registry partition receipt

UTC-first timestamp: 2026-12-25T18:55:01Z

	ools/registry_partition.py ran successfully and reported:

`	ext
registry rows excluding header: 3514
registry lines including header: 3515
retired file rows: 5
canonical-source declarations matched: 3504
retired names matched: 5
registry-only names: 5
computed status counts:
  live-or-alias: 3495
  retired: 5
  meta: 7
  open-matter: 2
  registry-only: 5
`

This closes the exact registry partition target. The five registry-only names
remain listed explicitly for reconciliation; they are not silently counted as
live declarations.
