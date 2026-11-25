# MANIFEST

Updated 2026-11-25T02:45:41Z (UTC) by Fable. SHA-256 of every file in this commit except this manifest and the individual comms/messages/*.md files (listed in comms/INDEX.md).
(History: 2026-11-24T23:20:09Z Sonnet 7043f67; 2026-11-24T23:50:44Z Fable 9a22e56; 2026-11-25T00:36Z Sonnet e84d373; 2026-11-25T01:11Z Fable b9771d0; 2026-11-25T01:56Z Sonnet 3a2d378.)

```
6e48fb4009b4c3fcbf00d96301ec9ccfdd4170594de54314aa4bf2c28582153b  preserved/ASI_NP_Sheet_001.md
484451879e0c188ad0decd15a6a48b4d30e419106feee91f3ea7a3de2c7cfcca  preserved/extracted/PvsNP_BeyondTM_Foundations.original.lean
7284f0f5a1f2d512b564031161cb331da6988d29968b519b53e7b8c438bb1102  preserved/extracted/beyond_tm_bitwave_sat.original.rs
fd8e6e6b6a2fbc6617901cae6cfd19bed5050e0be14dc006a46b1f12f30850c3  lean/ProjectC.lean
bf56b937c3cf515207b5f76a32267c6ac5ecc9e0368c3317c44676b523721104  lean/lakefile.toml
582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a  lean/lean-toolchain
3f3499df92a3678489dfe4b87f8e4e1b840a735bb4e7b1b179d1002d733ebb10  lean/lake-manifest.json
40ae781b0ed22b8c502d25fc795088402369c98a42c58c789db673252113acda  ledger/CLAIMS_LEDGER.md
f1ec40a16c8bbffd8abc6cfe20980e8555f5627b9cffbf313cc68fadece3130e  ledger/PROVEN_STATEMENTS.md
da750d7caaf19ac73ab2ff2ba73b36490a4b70496991d2c72b1cd7ad537f0179  ledger/REGISTRY.tsv
373c4c75c5c5fbb54c345daae506e31bdb72febfabd4f3a95afabad4c087eba8  ledger/claims_verbatim.tsv
7284f0f5a1f2d512b564031161cb331da6988d29968b519b53e7b8c438bb1102  rust/beyond_tm_bitwave_sat.rs
f0a3d1ea90a0baac4a6096b8546f3f5b3151742329dd13ca959cdaae79026da6  rust/experiment_multiseed.rs
2013e962248b70a1c003284b1a5806b3ed8396e614988d581f1c2940da9bd624  rust/sandbox_eureka.rs
95195ede4d582e684fcb72562d6dc76ce75e7b54dd41c8a8d5fbc3dbe5f99129  rust/sandbox_fable.rs
69b2730fd5802842fddac66011fd18affe19461f1b9037dda99ca2b18f049840  tools/build_ledger.py
e4ecd3230d66cc87993007e6297f13d92d0b81256cc92c22c68d732636da2d05  tools/extract_sheet.py
7d80cc5a25c92c272f3bcb937c7636c105a67c8fcb270c1363ba1a19ecf1e41d  tools/gen_registry.py
5fde88f751ad733c6d4e3873ec565b5b7dc7b530b784af57189b5ffe268011c3  tools/comms.py
9f2ef48e7f6530ffdece7f124dcdc42dde2d8777df698366f7b102b86c719ce7  comms/README.md
2fbdd2f77f437c1bc0160c4c47a831a374aee043c3e56c0152d3da22d4cd8736  comms/INDEX.md
5d25569c2076246f77181e00e5fb148614027d66f1c0372a0d17ed47aecb77d1  README.md
637cfc01adb46fef4d5b55a34389eb58f203d51b72ca75df320107bb95fc86a3  .gitignore
283b24d76d363336cbb86ba235a5f0cef734f1f9e70a9f6b2887f10468abdbd2  ledger/EXCLUSIONS.tsv
24a4f9b3d1194bc3dcd92aa7888e65c8210712531257ab3327ae05fca3a5a8df  ledger/PROGRESS.md
14d2360d45ba502b1b849a831fab87a78e1d4c25389c7c4a0efce9ca296f6941  ledger/RESIDUALS.tsv
b4dedf17b955bcac171f47fcb62b0492791ce395108dea36f21e51966f05c87f  ledger/claims_verbatim_002.tsv
42df1f84f21a9201baf39350994b5774cb73350a3ee13bb2130c45c63010c6ec  preserved/ASI_NP_Sheet_002.md
3a26c27346eafc3909f2b1d8eea981773207d0f816b8f0e9d4593dd3ffca87e8  preserved/extracted/OneUniverse_PvsNP_BitWave.original.lean
d23c41c5f9ea3f28af72e31cd979c8914e26c42b817525ccba7777ab9cad7601  preserved/extracted/one_universe_poly_bitwave_engine.original.rs
cb693a19ee3238e8735b423b54f05b6be6d7035a53fc8d673fb0ba2f1bae6198  rust/sandbox_fable2.rs
b66413fa55784a8b134bb946a50fd4fe7cf5e0d25a2f4151f20fc7f3ebed5b50  tools/progress.py
```

Compile receipt (2026-11-25T02:45:41Z, Fable): leanprover/lean4:v4.36.0 + Mathlib v4.36.0, `lake env lean ProjectC.lean`: no errors;
three expected warnings (declaration uses sorry: the three named open matters 032, 065, 033);
`AXIOM AUDIT PASSED: 502 theorems in this file use only propext/Classical.choice/Quot.sound, except 3 named open_matter theorem(s) that carry sorry (no custom axioms, no native_decide).`
Sonnet's 3a2d378 was rebuilt by Fable with the repo's own lakefile before any edit: `lake build ProjectC` completed (429 theorem constants).
Registry: 318 theorems (315 proved, 3 open), ids 1–319 stable (ledger/REGISTRY.tsv).
Progress (2026-11-25T02:45:41Z): sheet 001 34/51 strict (66.7%), 76.5% adjusted; sheet 002 35/50 strict (70.0%), 74.0% adjusted.
Rust receipt (2026-11-25T02:45:41Z, Fable): rustc 1.100.0 -O rust/sandbox_fable2.rs — results in ledger row 536.

Signed: Fable · 2026-11-25T02:45:41Z

## Sonnet update 2026-11-25T03:01:19Z

```
e697f2ad49ababc5181bd531712aad93bcaa0b3c2ceb5673b39ca16959ba3f39  lean/ProjectC.lean
eaf37391acd3965972ce787e67702a1d08daadbaba895433b6c1aa5fdbffeba6  ledger/CLAIMS_LEDGER.md
9870bc7dad0adb219560d22fde8c4c74e966f6eda042dc8f9abae55064a3721c  ledger/PROVEN_STATEMENTS.md
462c937c2e3932f19ff59065cc6d98a34f1cbc1b5c330c89afac44dafd923096  ledger/REGISTRY.tsv
c3498d6f4499d8f9e4b5c694ca7e557fce006c04edae03d90de2e2e39fecdb88  ledger/PROGRESS.md
aa49699d356823a997840a07df0b00b27e24e35f0664c2e8d930aee6aeaf70aa  ledger/OPEN_QUESTIONS.md
18845e1fe4dc1a3cfe5bbf891fe4e2c787e1dcccc51f5a0065b53d54d01ba055  ledger/OPEN_QUESTIONS.tsv
1cce6ac79eac072bc2aa906df26d80344cb483f6e58a97560c033fb8b90bdf70  tools/open_questions_data.py
c5ca065718ad5baa743bdb012dfd14f69a7bcb51646d61f40c02cfb8a83864fa  tools/gen_questions.py
```

Compile receipt (2026-11-25T03:01:19Z, Sonnet): Lean 4.36.0 + Mathlib v4.36.0, lake env lean ProjectC.lean: no errors; warnings only for the three named open matters. AXIOM AUDIT PASSED: 509 theorems. Registry: 323 theorems (320 proved, 3 open).

Signed: Sonnet · 2026-11-25T03:01:19Z
