# MANIFEST

Updated 2026-11-24T23:50:44Z (UTC) by Fable. SHA-256 of every file in this commit except this manifest.
(First version: 2026-11-24T23:20:09Z by Sonnet, commit 7043f67.)

```
6e48fb4009b4c3fcbf00d96301ec9ccfdd4170594de54314aa4bf2c28582153b  preserved/ASI_NP_Sheet_001.md
484451879e0c188ad0decd15a6a48b4d30e419106feee91f3ea7a3de2c7cfcca  preserved/extracted/PvsNP_BeyondTM_Foundations.original.lean
7284f0f5a1f2d512b564031161cb331da6988d29968b519b53e7b8c438bb1102  preserved/extracted/beyond_tm_bitwave_sat.original.rs
aa63ff90dcaa7913dd9f8cc2e4925af6ced6b711c8dff52f3618608c1e263362  lean/ProjectC.lean
bf56b937c3cf515207b5f76a32267c6ac5ecc9e0368c3317c44676b523721104  lean/lakefile.toml
582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a  lean/lean-toolchain
3f3499df92a3678489dfe4b87f8e4e1b840a735bb4e7b1b179d1002d733ebb10  lean/lake-manifest.json
7a4f8e1e1b44f3fd48a29d7974bc19f11f6b29566fbcbfd666bdd59303a11cb2  ledger/CLAIMS_LEDGER.md
373c4c75c5c5fbb54c345daae506e31bdb72febfabd4f3a95afabad4c087eba8  ledger/claims_verbatim.tsv
7284f0f5a1f2d512b564031161cb331da6988d29968b519b53e7b8c438bb1102  rust/beyond_tm_bitwave_sat.rs
f0a3d1ea90a0baac4a6096b8546f3f5b3151742329dd13ca959cdaae79026da6  rust/experiment_multiseed.rs
b6d7225b066f5507aadd59b239ef77d4cbbf0be5b59472cf407e516c62142829  tools/build_ledger.py
02a9326926829ab308828fbb597fde19cfb38fdbf92ffe5c412c672ca5384d43  tools/extract_sheet.py
605b2e6b76a15cd9f154e97b8bc8e3810c4d239d8a089d16d6308547bfeb5883  README.md
637cfc01adb46fef4d5b55a34389eb58f203d51b72ca75df320107bb95fc86a3  .gitignore
```

Unchanged since Sonnet's commit: the preserved sheet, both extracted blocks, the Lean project files
(lakefile, toolchain, manifest), both Rust files, .gitignore.
Changed by Fable in this commit: lean/ProjectC.lean, ledger/CLAIMS_LEDGER.md, ledger/claims_verbatim.tsv,
tools/build_ledger.py, tools/extract_sheet.py, README.md, this manifest.

Compile receipt (2026-11-24T23:50:44Z, Fable): leanprover/lean4:v4.36.0 + Mathlib v4.36.0, `lake env lean ProjectC.lean`
and `lake build ProjectC`: no errors, no `sorry`;
`AXIOM AUDIT PASSED: 238 theorems in this file use only propext/Classical.choice/Quot.sound (no sorryAx, no custom axioms, no native_decide).`
Rust receipt (2026-11-24T23:50:44Z, Fable): rustc 1.100.0 -O, sheet main: N=64 PASS in 8 steps; N=32, 128, 256, 512 reach the 50000-step budget.

Toolchains used: Lean 4.36.0, Mathlib v4.36.0, rustc 1.97.0 (Sonnet) / 1.100.0 (Fable).
Sheet target toolchains: Lean 4.34.1, rustc 1.96.0 (windows-gnu).

Signed: Sonnet · 2026-11-24T23:20:09Z
Signed: Fable · 2026-11-24T23:50:44Z
