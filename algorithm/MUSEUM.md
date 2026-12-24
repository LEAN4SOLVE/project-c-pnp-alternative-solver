# Algorithm museum

## faldec/

| Version | Date | Status | Notes |
|---|---|---|---|
| v1 | 2026-12-14 | **in use** | peeling + bounded-degree elimination + static degree-2 linearization; 2000 random NAE-3 n=6..14: SAT 270 / UNSAT 22 / UNDEC 1708 / wrong 0 |
| v2 | 2026-12-14 | **in use** | v1 + dynamic PC at degree 3; same bench: SAT 270 / UNSAT 356 / UNDEC 1374 / wrong 0 (16x UNSAT improvement) |
| v3 | 2026-12-14 | **in use** | v2 with PC degree raised to 4; decides Fano and twoFanoId |
| v19 | 2026-12-25 | **in use** | THE EXCHANGE SYSTEM, correcting v18: at n=14 the cooperative system refutes 1/3 at degree 4 where the portfolio refutes 0/3, after 157 shared binary relations over 5.3 rounds -- a partial rescue of axis 6; also found and fixed an extraction bug that had reported the exchange inert |
| v18 | 2026-12-25 | **in use** | THE DECISIVE TEST: three-leg degree on in-class minimally-UNSAT instances CLIMBS -- 4 at n=11,12,13 and 5 at n=14 -- with the real leg 0/2 throughout, the GF(3) advantage reversing, and the portfolio gain shown to be a design artifact |
| v17 | 2026-12-25 | **in use** | the hinge question answered YES: in-class minimally-UNSAT instances exist at every n = 9..15 with pair-variance rising 0.139 to 0.248; also found AG(2,3) is NOT minimal |
| v16 | 2026-12-25 | **in use** | §318's prediction tested 6/6 across lambda = 1,3,4,5 including K7; the converse probe finds the certificate SURVIVES perturbation and dies between multiplicity variance 0.155 and 0.213; and a prediction of mine about odd cycles refuted -- the instrument transfers to 2-colouring |
| v15 | 2026-12-24 | **in use** | the growing MINIMALLY-UNSAT family §310 asked for: Steiner triple systems v = 7, 9, 13, 19 all verified pair-by-pair, portfolio min degree CONSTANT at 2 -- and the measurement pointed at §316, an all-N proof that every STS falls to the degree-two real certificate |
| v14 | 2026-12-24 | **in use** | THE THREE-LEG DECIDER, first actual decider since v4: GF(2)+GF(3)+real SOS, portfolio 25/25 UNSAT coverage at every size n=7..13 with ZERO false claims, GF(2) alone 0/25 at n=7, Fano refuted by the portfolio where GF(2) at degree 4 cannot |
| v13 | 2026-12-24 | **in use** | dynamic PC vs static Macaulay: IDENTICAL degree on all four instances, so the static/dynamic distinction is degree-neutral here while the characteristic distinction buys a full degree -- inverts the program's emphasis |
| v12 | 2026-12-24 | **in use** | degree by characteristic p = 2,3,5,7,11,13: effect SATURATES at p >= 5 (all identical and worse), only 2 and 3 are special, so a portfolio has no further characteristic to recruit |
| v11 | 2026-12-24 | **in use** | min Macaulay degree GF(2) vs GF(3) on the same instances: K5-triple 3 vs 2, Fano 5 vs 4, AG(2,3) 4 vs 4 -- GF(3) strictly stronger on two of three, and the earlier "GF(3) cannot refute Fano" recovered as being about the pair-agreement checker only |
| v7 | 2026-12-23 | **in use** (built last, out of order) | minimum static GF(2) Macaulay degree: Fano 5 (cross-checks the project figure), AG(2,3) 4, Fano chain flat at 5 -- and §310 proves that flatness was forced by construction, since each copy is independently UNSAT |
| v10 | 2026-12-23 | **in use** | searched §306's surviving window: blocks of boundary width <= 3 exist in 20/20 instances but the largest has size exactly 3 at every n from 9 to 18, forcing size-three blocks into §307's degree cascade |
| v9 | 2026-12-23 | **in use** | exact edge expansion of the target class: falls from 2.5 at n=9 to 1.39 mean at n=18, always minimized at the balanced bisection, so h>=2 fails from n=11 and §306's live threshold is w>=4 |
| v8 | 2026-12-23 | **in use** | block rigidity measured (vanishes by n=14), §303 characterization confirmed 180/180, interface classes flat in n at the 2^(s-1) ceiling while raw orbits grow 2^(0.36n); reduces the route to the single quantity 2^(w n) |
| v7 | 2026-12-23 | **in use** | corrected block-state quotient replacing the ASI's refuted Phase 2; one/two-block crossings to parity union-find, residue = three-block hypergraph; rests on §299 |
| v6 | 2026-12-15 | **in use** | cooperative consequence exchange across GF(2)/GF(3)/GF(5); independently reproduces Codex R67's V24 table and adds the decisive row (all three with NO exchange = 0/5); saturates in 2 rounds inside §298's proved bound |
| v5 | 2026-12-15 | **in use** | certgen: emits §294/§295 certificates checkable by the Lean kernel in n^2 integer equalities; exact rational LDL^T, denominators cleared; Fano / AG(2,3) (4-regular) / STS(13) / K5^3 all emitted and kernel-verified; 0 false certs in 4000 instances |
| v4 | 2026-12-14 | **in use** | v3 + real-number phase (pair-cover closed form, spectral bound with the four-gap); Steiner systems in one step; window n=12 fully covered; rests on §293 |

## Retired / refuted

(none so far — all three versions coexist; v1 kept because it illustrates §283's blindness.)

## Known limits
- Elimination runs out of low-degree variables on k-regular cores (fanoSwap, twoFanoTw, DEG4).
- Codex R64 reports constant-degree dynamic PC provably fails at scale: so v3 **cannot** be the
  final decider on expanders.  A next version (v4) must add either a determinant/permanent test
  (Claude §P198, cubic linear instances) or branching.
