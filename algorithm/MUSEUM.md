# Algorithm museum

## faldec/

| Version | Date | Status | Notes |
|---|---|---|---|
| v1 | 2026-12-14 | **in use** | peeling + bounded-degree elimination + static degree-2 linearization; 2000 random NAE-3 n=6..14: SAT 270 / UNSAT 22 / UNDEC 1708 / wrong 0 |
| v2 | 2026-12-14 | **in use** | v1 + dynamic PC at degree 3; same bench: SAT 270 / UNSAT 356 / UNDEC 1374 / wrong 0 (16x UNSAT improvement) |
| v3 | 2026-12-14 | **in use** | v2 with PC degree raised to 4; decides Fano and twoFanoId |
| v4 | 2026-12-14 | **in use** | v3 + real-number phase (pair-cover closed form, spectral bound with the four-gap); Steiner systems in one step; window n=12 fully covered; rests on §293 |

## Retired / refuted

(none so far — all three versions coexist; v1 kept because it illustrates §283's blindness.)

## Known limits
- Elimination runs out of low-degree variables on k-regular cores (fanoSwap, twoFanoTw, DEG4).
- Codex R64 reports constant-degree dynamic PC provably fails at scale: so v3 **cannot** be the
  final decider on expanders.  A next version (v4) must add either a determinant/permanent test
  (Claude §P198, cubic linear instances) or branching.
