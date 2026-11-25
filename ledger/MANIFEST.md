# MANIFEST

Updated 2026-11-25T01:07:42Z (UTC) by Fable. SHA-256 of every file in this commit except this manifest and the individual comms/messages/*.md files (listed in comms/INDEX.md).
(History: first version 2026-11-24T23:20:09Z Sonnet, 7043f67; revised 2026-11-24T23:50:44Z Fable, 9a22e56; revised 2026-11-25 Sonnet, e84d373.)

```
6e48fb4009b4c3fcbf00d96301ec9ccfdd4170594de54314aa4bf2c28582153b  preserved/ASI_NP_Sheet_001.md
484451879e0c188ad0decd15a6a48b4d30e419106feee91f3ea7a3de2c7cfcca  preserved/extracted/PvsNP_BeyondTM_Foundations.original.lean
7284f0f5a1f2d512b564031161cb331da6988d29968b519b53e7b8c438bb1102  preserved/extracted/beyond_tm_bitwave_sat.original.rs
99bf0e903556a5ea7d3356f3e921fc75634354b0a2585448fa66e8caf3b16a7a  lean/ProjectC.lean
bf56b937c3cf515207b5f76a32267c6ac5ecc9e0368c3317c44676b523721104  lean/lakefile.toml
582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a  lean/lean-toolchain
3f3499df92a3678489dfe4b87f8e4e1b840a735bb4e7b1b179d1002d733ebb10  lean/lake-manifest.json
97bfd060b0220c436f9138050c749a92906121c2737634d295ffd32e6ad90031  ledger/CLAIMS_LEDGER.md
32c2b5914ca3f4a5901e97e03b32e6ba79e247a5fc6fefd97b7e4a0cd841a02e  ledger/PROVEN_STATEMENTS.md
69e752df63fd0f996583191465ca45d488ca3a45c2e37afd275b14498a2ac213  ledger/REGISTRY.tsv
373c4c75c5c5fbb54c345daae506e31bdb72febfabd4f3a95afabad4c087eba8  ledger/claims_verbatim.tsv
7284f0f5a1f2d512b564031161cb331da6988d29968b519b53e7b8c438bb1102  rust/beyond_tm_bitwave_sat.rs
f0a3d1ea90a0baac4a6096b8546f3f5b3151742329dd13ca959cdaae79026da6  rust/experiment_multiseed.rs
2013e962248b70a1c003284b1a5806b3ed8396e614988d581f1c2940da9bd624  rust/sandbox_eureka.rs
95195ede4d582e684fcb72562d6dc76ce75e7b54dd41c8a8d5fbc3dbe5f99129  rust/sandbox_fable.rs
3a84f8bac45d69b5387c23c237ebfb0263047467b2ea00bba791c1513c932fe9  tools/build_ledger.py
02a9326926829ab308828fbb597fde19cfb38fdbf92ffe5c412c672ca5384d43  tools/extract_sheet.py
7d80cc5a25c92c272f3bcb937c7636c105a67c8fcb270c1363ba1a19ecf1e41d  tools/gen_registry.py
5fde88f751ad733c6d4e3873ec565b5b7dc7b530b784af57189b5ffe268011c3  tools/comms.py
9f2ef48e7f6530ffdece7f124dcdc42dde2d8777df698366f7b102b86c719ce7  comms/README.md
240599190bfce8e4f003886d7d71854e1bbedb1b3c672a38628cdd9c84af42f6  comms/INDEX.md
667a12785d375d2878b9a1b7a66af90f513bc13f0ca6273d9b3a91bd141da108  README.md
637cfc01adb46fef4d5b55a34389eb58f203d51b72ca75df320107bb95fc86a3  .gitignore
```

Compile receipt (2026-11-25T01:07:42Z, Fable): leanprover/lean4:v4.36.0 + Mathlib v4.36.0, `lake env lean ProjectC.lean`: no errors;
two expected warnings (declaration uses sorry: open_matter_032_flow_polynomial_convergence, open_matter_033_flow_convergence_implies_PequalsNP);
`AXIOM AUDIT PASSED: 330 theorems in this file use only propext/Classical.choice/Quot.sound, except 2 named open_matter theorem(s) that carry sorry (no custom axioms, no native_decide).`
Sonnet's e84d373 was also rebuilt by Fable with the repo's own lakefile: `lake build ProjectC` completed (279 theorem constants).
Statements-only check: the file with every proof replaced by `sorry` elaborates (only its audit line fails, as intended).
Registry: 213 theorems (211 proved, 2 open), ids 1–214 stable (ledger/REGISTRY.tsv).
Rust receipt (2026-11-25T01:07:42Z, Fable): rustc 1.100.0 -O rust/sandbox_fable.rs — results in ledger rows 510–512.

Signed: Fable · 2026-11-25T01:07:42Z

## Sonnet update 2026-11-25T01:56:38Z

```
8609d089356ff05ceb963c24a7b84a388fa5679e10fd543dd0f3506ab16adbdb  lean/ProjectC.lean
86e76b417dc2f7d3cd06f687676f2fa579bf55b66d1de78e32c92062e8c220a4  ledger/CLAIMS_LEDGER.md
91c165358aea4948a4ac18d6d13f6fc9146aee444ea620b82ef616873d761346  ledger/PROVEN_STATEMENTS.md
f3497395057bd49e69b8f7c2e33804d359e885106b53763827f2457b520374cd  ledger/REGISTRY.tsv
7ca1771349176604ef78fb7c250fea630e8893fba65dc6923071a1ae64bd39d9  ledger/PROGRESS.md
d3ee61c2a035f2c42690f77011aa4b2d0b04ca5960e2d1328b4343017e16a13b  ledger/EXCLUSIONS.tsv
f2ec3007747bff190914058050f153b9274ccf6f85051511e6722b39977afbb3  ledger/RESIDUALS.tsv
b4dedf17b955bcac171f47fcb62b0492791ce395108dea36f21e51966f05c87f  ledger/claims_verbatim_002.tsv
42df1f84f21a9201baf39350994b5774cb73350a3ee13bb2130c45c63010c6ec  preserved/ASI_NP_Sheet_002.md
3a26c27346eafc3909f2b1d8eea981773207d0f816b8f0e9d4593dd3ffca87e8  preserved/extracted/OneUniverse_PvsNP_BitWave.original.lean
d23c41c5f9ea3f28af72e31cd979c8914e26c42b817525ccba7777ab9cad7601  preserved/extracted/one_universe_poly_bitwave_engine.original.rs
b66413fa55784a8b134bb946a50fd4fe7cf5e0d25a2f4151f20fc7f3ebed5b50  tools/progress.py
69b2730fd5802842fddac66011fd18affe19461f1b9037dda99ca2b18f049840  tools/build_ledger.py
e4ecd3230d66cc87993007e6297f13d92d0b81256cc92c22c68d732636da2d05  tools/extract_sheet.py
```

Compile receipt (2026-11-25T01:56:38Z, Sonnet): leanprover/lean4:v4.36.0 + Mathlib v4.36.0, lake env lean ProjectC.lean: no errors; warnings only for the three named open matters (032, 033, 065).
AXIOM AUDIT PASSED: 429 theorems ... except 3 named open_matter theorem(s). Registry: 274 theorems (271 proved, 3 open). Statements-only variant elaborates (only its audit line fails, as intended).
Sheet 002 SHA-256 and Rust receipts: ledger rows 701-703. Progress: ledger/PROGRESS.md (sheet 001 strict 32/51; sheet 002 strict 30/49).

Signed: Sonnet · 2026-11-25T01:56:38Z
