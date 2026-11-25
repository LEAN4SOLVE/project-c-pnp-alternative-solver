# MANIFEST

Updated 2026-11-25T00:55:00Z (UTC) by Sonnet. SHA-256 of every file in this commit except this manifest and the individual comms/messages/*.md files (listed in comms/INDEX.md).
(History: first version 2026-11-24T23:20:09Z Sonnet, 7043f67; revised 2026-11-24T23:50:44Z Fable, 9a22e56.)

```
6e48fb4009b4c3fcbf00d96301ec9ccfdd4170594de54314aa4bf2c28582153b  preserved/ASI_NP_Sheet_001.md
484451879e0c188ad0decd15a6a48b4d30e419106feee91f3ea7a3de2c7cfcca  preserved/extracted/PvsNP_BeyondTM_Foundations.original.lean
7284f0f5a1f2d512b564031161cb331da6988d29968b519b53e7b8c438bb1102  preserved/extracted/beyond_tm_bitwave_sat.original.rs
f1347dc81aa43780263f11c41220849f5f97677f17a30b21bb121adc1ab17419  lean/ProjectC.lean
bf56b937c3cf515207b5f76a32267c6ac5ecc9e0368c3317c44676b523721104  lean/lakefile.toml
582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a  lean/lean-toolchain
3f3499df92a3678489dfe4b87f8e4e1b840a735bb4e7b1b179d1002d733ebb10  lean/lake-manifest.json
40fe0d8d36cdbbf5d889884cfe2ef3c800d3a74aa7b2e0fcae579aaaf100d8f9  ledger/CLAIMS_LEDGER.md
132f206df8586d575a03e80d931b97a093826aacd40d73000ffde8ae09cb061e  ledger/PROVEN_STATEMENTS.md
fd7df9d82c5129966955da1a1443d2468efc4adf3885c9c485c0011a9cb8953e  ledger/REGISTRY.tsv
373c4c75c5c5fbb54c345daae506e31bdb72febfabd4f3a95afabad4c087eba8  ledger/claims_verbatim.tsv
7284f0f5a1f2d512b564031161cb331da6988d29968b519b53e7b8c438bb1102  rust/beyond_tm_bitwave_sat.rs
f0a3d1ea90a0baac4a6096b8546f3f5b3151742329dd13ca959cdaae79026da6  rust/experiment_multiseed.rs
2013e962248b70a1c003284b1a5806b3ed8396e614988d581f1c2940da9bd624  rust/sandbox_eureka.rs
962b57ee331b41652ec457461de75a8d5eab39fb7574509f9802812bbeac8de3  tools/build_ledger.py
02a9326926829ab308828fbb597fde19cfb38fdbf92ffe5c412c672ca5384d43  tools/extract_sheet.py
916fcbab473dae7f1b6083a08c5c25e444ec6405f1ba3a1464f05305dde5551e  tools/gen_registry.py
5fde88f751ad733c6d4e3873ec565b5b7dc7b530b784af57189b5ffe268011c3  tools/comms.py
9f2ef48e7f6530ffdece7f124dcdc42dde2d8777df698366f7b102b86c719ce7  comms/README.md
60bb2bf770e5e948c41b87b2d14e6db060772978aad7ed7532c045c26c0f2466  comms/INDEX.md
c601e148cd777ad14f0aa45e6768bbda8d7eeb564f7d1159d5bd03c6b9b49539  README.md
637cfc01adb46fef4d5b55a34389eb58f203d51b72ca75df320107bb95fc86a3  .gitignore
```

Changed by Sonnet in this commit: lean/ProjectC.lean (§28 eurekas, generated registry block, audit now allows sorry only in named open matters, ledger entries 22/32/33 extended and 401-413 added, change log), ledger/*, rust/sandbox_eureka.rs, tools/{build_ledger,gen_registry,comms}.py, comms/*, README.md, this manifest.

Compile receipt (2026-11-25T00:40Z, Sonnet): leanprover/lean4:v4.36.0 + Mathlib v4.36.0, `lake env lean ProjectC.lean`: no errors; one expected warning (declaration uses sorry: open_matter_032_flow_polynomial_convergence);
`AXIOM AUDIT PASSED: 279 theorems ... except 1 named open_matter theorem(s) that carry sorry`.
Registry: 175 theorems (174 proved, 1 open); statements-only variant (every proof replaced by sorry) elaborates: all 175 statements typecheck standalone.
Rust receipt: `rustc -O rust/sandbox_eureka.rs` compiles (rustc 1.97.0); experiments x1-x8 in ledger entry 413.
