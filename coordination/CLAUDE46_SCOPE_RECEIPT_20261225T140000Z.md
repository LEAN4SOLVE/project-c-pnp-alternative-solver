# Claude #46 scope audit

Recorded: 2026-12-25T13:55:00.5876241Z (8:55:00 AM -05:00)
Source: rust/claude46_scope_audit.rs
Compiler: rustc 1.96.0 -O
Exit code: 0

Measured exact 42-clause list supplied by ASI:
- variables: 28, all indices 0..27 used;
- clauses: 42;
- maximum variable degree: 6;
- maximum pair multiplicity: 1;
- strict max-degree-4 DEG4: false.

This confirms the pigeonhole warning 3m=126 > 4n=112. The list is proper and
linear but not strict DEG4. It remains a useful proper-linear benchmark only.
