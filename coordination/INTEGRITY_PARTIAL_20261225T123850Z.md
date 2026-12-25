# Codex canonical integrity audit receipt

Recorded: 2026-12-25T12:38:50.6993036Z (7:38:50 AM -05:00)
Source: lean/ProjectC.lean at HEAD 8fc1060 (working branch contains only coordination receipts)
Tool: tools/integrity_audit.py

Observed before the script's duplicate-statement phase crashed on Windows code-page
output:
- declarations parsed: 4524
- theorem/lemma declarations parsed: 3486
- definitions/structures/instances parsed: 1038
- real executable sorry terms found by the script: 0
- tuple/conjunction bundles reported before crash: 280

The script then raised UnicodeEncodeError while printing a duplicate statement
containing the real-number symbol. Therefore this is a PARTIAL receipt, not a
complete integrity-audit pass. The executable-sorry count is useful; the duplicate
and unused-declaration phases still need a UTF-8-safe rerun.
