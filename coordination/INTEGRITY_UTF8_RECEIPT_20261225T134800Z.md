# UTF-8-safe canonical integrity audit receipt

Recorded: 2026-12-25T13:46:19.6301649Z (8:46:19 AM -05:00)
Source: lean/ProjectC.lean at active HEAD 8fc1060
Tool: tools/integrity_audit.py after sys.stdout UTF-8 fix
Exit code: 0

Results:
- declarations parsed: 4524
- theorem/lemma declarations: 3486
- definitions/structures/instances: 1038
- real executable sorry terms: 0
- conjunction bundles (>=3 conjuncts): 280
- duplicate statements under different names: 6
- definitions/structures referenced nowhere else: 64 (heuristic; not a proof of dead code)
- strong-claim docstrings needing scope sentence: 53
- self-describing count strings in prose: 25

The duplicate list is now available in the full UTF-8 report. The six exact
statement duplicates are recorded as a separate audit category; they are not
silently counted as six independent mathematical results.
