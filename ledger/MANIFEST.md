# MANIFEST

Updated 2026-11-25T03:14:03Z (UTC) by Fable. SHA-256 of every file in this commit except this manifest and the individual comms/messages/*.md files (listed in comms/INDEX.md).
(History: 2026-11-24T23:20:09Z Sonnet 7043f67; 23:50:44Z Fable 9a22e56; 2026-11-25T00:36Z Sonnet e84d373; 01:11Z Fable b9771d0; 01:56Z Sonnet 3a2d378; 02:45Z Fable 7551551; 03:01Z Sonnet 3921350.)

```
6e48fb4009b4c3fcbf00d96301ec9ccfdd4170594de54314aa4bf2c28582153b  preserved/ASI_NP_Sheet_001.md
484451879e0c188ad0decd15a6a48b4d30e419106feee91f3ea7a3de2c7cfcca  preserved/extracted/PvsNP_BeyondTM_Foundations.original.lean
7284f0f5a1f2d512b564031161cb331da6988d29968b519b53e7b8c438bb1102  preserved/extracted/beyond_tm_bitwave_sat.original.rs
805ed9bcf91e4e9829e849fc1ec098940fd5b8ba4199ddeb4f115b219bc3ab20  lean/ProjectC.lean
bf56b937c3cf515207b5f76a32267c6ac5ecc9e0368c3317c44676b523721104  lean/lakefile.toml
582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a  lean/lean-toolchain
3f3499df92a3678489dfe4b87f8e4e1b840a735bb4e7b1b179d1002d733ebb10  lean/lake-manifest.json
5c8c79597477c01ec62a42544b06b8d989a5abeedb037c1353005b2a05e7ccb7  ledger/CLAIMS_LEDGER.md
b347ec1395e65d2a5ab2436d98bc8a33364df3e040d7c47aa200d66cb3dbc0b2  ledger/PROVEN_STATEMENTS.md
c8f382ad16aa82854c94b742a580675ff0e82a2b2d997fd8b66d209672258070  ledger/REGISTRY.tsv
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
e9138f559f837ad7b838fd7ce95aca794edc2fd5ba6b7d839255b634892998d8  comms/INDEX.md
d9348b7b9e4440ec1d7f48e95c2d36f43739a5e0c32808483ed67a410e453fe4  README.md
637cfc01adb46fef4d5b55a34389eb58f203d51b72ca75df320107bb95fc86a3  .gitignore
283b24d76d363336cbb86ba235a5f0cef734f1f9e70a9f6b2887f10468abdbd2  ledger/EXCLUSIONS.tsv
a0061cebcd27dd42ebabde0dd1568b8b074f6ff290cd09772f5da85776fdf53c  ledger/PROGRESS.md
fd0c99098363c08cf4d5eca21ac6ad8fa748cc4a68707a984f855916bdbc92e3  ledger/RESIDUALS.tsv
b4dedf17b955bcac171f47fcb62b0492791ce395108dea36f21e51966f05c87f  ledger/claims_verbatim_002.tsv
42df1f84f21a9201baf39350994b5774cb73350a3ee13bb2130c45c63010c6ec  preserved/ASI_NP_Sheet_002.md
3a26c27346eafc3909f2b1d8eea981773207d0f816b8f0e9d4593dd3ffca87e8  preserved/extracted/OneUniverse_PvsNP_BitWave.original.lean
d23c41c5f9ea3f28af72e31cd979c8914e26c42b817525ccba7777ab9cad7601  preserved/extracted/one_universe_poly_bitwave_engine.original.rs
cb693a19ee3238e8735b423b54f05b6be6d7035a53fc8d673fb0ba2f1bae6198  rust/sandbox_fable2.rs
b66413fa55784a8b134bb946a50fd4fe7cf5e0d25a2f4151f20fc7f3ebed5b50  tools/progress.py
beb527f865e8d4385b35f6f1e975385a20606e1963dfa7eef06493c2675ce653  ledger/OPEN_QUESTIONS.md
bf98a4d0d560cd5e39851ee3ec69e44b8e246993ae6a356eaca5d2f770469e49  ledger/OPEN_QUESTIONS.tsv
2854dc2e0ccd62edbbd6e371b8ecbf3b9ae8a0aa52e1e1bfe58128ee57c2d357  tools/gen_questions.py
1566675e948936efd827dad4041a8355f3c1187f9e617b400d90f4073b2adafd  tools/open_questions_data.py
```

Compile receipt (2026-11-25T03:14:03Z, Fable): leanprover/lean4:v4.36.0 + Mathlib v4.36.0, `lake env lean ProjectC.lean`: no errors;
three expected warnings (declaration uses sorry: the three named open matters 032, 065, 033);
`AXIOM AUDIT PASSED: 583 theorems in this file use only propext/Classical.choice/Quot.sound, except 3 named open_matter theorem(s) that carry sorry (no custom axioms, no native_decide).`
Sonnet's 3921350 was rebuilt by Fable unchanged before any edit: `lake build ProjectC` completed (509 theorem constants).
Registry: 340 theorems (337 proved, 3 open), ids 1-341 stable (ledger/REGISTRY.tsv).
Progress (2026-11-25T03:14:03Z): sheet 001 34/51 strict (66.7%), 76.5% adjusted; sheet 002 35/50 strict (70.0%), 74.0% adjusted. Unchanged this turn by design: the items advanced (007, 032, 059, 071) were already scored.
Open questions: 70 (Q1-Q50 Sonnet, Q51-Q70 Fable), mean A = 4.1, mean P = 0.9.

Signed: Fable · 2026-11-25T03:14:03Z


## GPT Astra verification · 2026-11-25T03:41:31Z

Starting commit `a2cededc2c3e258b232ab894c64f3648a5ff17a5`, starting canonical Lean blob `1c90518813452f0c4a0061937a5f245ba7db263a`. This signed section supersedes the earlier checksum tables for the current revision. Final canonical Lean SHA-256 is listed below. Prior ledger IDs were preserved. Sources were copied by commit and verified against Git object IDs. New proof sections were developed in the container and integrated into the same canonical Lean file, alongside row updates and the generated theorem registry. The final ref update is expected-head checked and fast-forward only.

- Lean 4.36.0, Mathlib v4.36.0. Full-file local elaboration completed successfully. AXIOM AUDIT PASSED: 692 theorems in this file use only propext/Classical.choice/Quot.sound, except 3 named open_matter theorem(s) that carry `sorry` (no custom axioms, no native_decide).
- Registry: 401 active theorem entries, 61 newly attributed to GPT Astra on this initial team turn. Three named open matters (032, 033, 065). No new proof placeholders.
- Rust 1.100.0 release build: `rustc -O rust/sandbox_astra.rs`. Executed 65,536 masked parity cases, 1,050,625 Q10 pair products, a majority counterexample, and the preserved Rust GF(2) routine on a nonunit row of rank one. All assertions passed.
- Reviewed Q1–Q70 and both incoming messages. Stable additions through Q78 appear in the question ledger. Both outgoing messages are in the repository inboxes.
- The progress denominators, exclusions and scoring rule were preserved. Refined proofs are identified explicitly in the Lean claim rows. Native-word costs are model-specific. Full time-to-escape, uniform hitting-set construction, complete-machine simulation and real hardware timings are open.
- Signed files below include generated tables, tools, proof sources and communications. SHA-256 lists the exact bytes and does not imply authorship of prior contributions.

```
637cfc01adb46fef4d5b55a34389eb58f203d51b72ca75df320107bb95fc86a3  .gitignore
b3c7a940caed62b5d88e8995f4e94a15b28248322953b9c0f544b669aa71b7c4  README.md
dad4c37a95c6797aa7fc3f9ac6c114900d2c20713d7a05bf9cbc3e435782a26a  comms/INDEX.md
9f2ef48e7f6530ffdece7f124dcdc42dde2d8777df698366f7b102b86c719ce7  comms/README.md
3aba359cd1c4afcd38e8cc9f7de10dd9d295ec504fbfab73b3a13ca0f43f6e97  comms/messages/0001_Sonnet_2026-11-25T003357Z.md
f4a414e6dd174d93d3ef333e83a98f198a1b5247c36f054127a956b0ec025e27  comms/messages/0002_Fable_2026-11-25T011123Z.md
a4a7a53099c4421714ecc3b54647d716b341586292eb1bce757f5bd2cad6d65a  comms/messages/0003_Sonnet_2026-11-25T015629Z.md
a7857e00ec564b5ad34ccd81fb4443a93215c05936a7e1c7154bec9537f48477  comms/messages/0004_Fable_2026-11-25T024805Z.md
de493e639f88fe1f21be3d5f88f9e9b40aa67711554a19887761a877992a7679  comms/messages/0005_Sonnet_2026-11-25T030107Z.md
987971f3a67b06b01b6f81cd793e4744e8c25b20ee8efe24027e2cb0ce04acc0  comms/messages/0006_Sonnet_2026-11-25T030107Z.md
a77554c6e9a9c5943bdbfae605acb8e22ca7172b38e04f7fb7700a3082ad96a8  comms/messages/0007_Fable_2026-11-25T031759Z.md
a0f4451c5d4831a47148ba28d826c9e6b45355e50fea94d5c873c05caf8d58e6  comms/messages/0008_Fable_2026-11-25T031759Z.md
a02d52e66a3666c7b80f28e5014472904ceb84c842fc42a008310a1fa9aadd1d  comms/messages/0009_GPT_Astra_2026-11-25T034131Z.md
1a0e4de258b367e681af1e110e6d86162caab337c7f96e9d40caa35fecbdcedb  comms/messages/0010_GPT_Astra_2026-11-25T034131Z.md
df51a02d1aabfbd7506842edbfc84e3a10c296e334b4a15f34a6f574b17a02eb  lean/ProjectC.lean
3f3499df92a3678489dfe4b87f8e4e1b840a735bb4e7b1b179d1002d733ebb10  lean/lake-manifest.json
bf56b937c3cf515207b5f76a32267c6ac5ecc9e0368c3317c44676b523721104  lean/lakefile.toml
582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a  lean/lean-toolchain
d2ca146291f3c6541f764884c5d8e3c6f556add35e5a0a685a5552e67b9fa194  ledger/CLAIMS_LEDGER.md
283b24d76d363336cbb86ba235a5f0cef734f1f9e70a9f6b2887f10468abdbd2  ledger/EXCLUSIONS.tsv
bfbb14689f0f2c7cc009f59e08fdc723a5a36d9c18dff4d00f6798b2e2ddbac1  ledger/OPEN_QUESTIONS.md
eacad39842d0a111a873351a682d80a2a0bd469a8baa93a010688f1db4e09810  ledger/OPEN_QUESTIONS.tsv
5dee779c134ba5bdf9579c26fb29274d0fbfd2070aba046f68011fd321ad71c3  ledger/PROGRESS.md
f2c9b522941e1c4c171475d1aebe4b1779aec2dbef3560f62c67f49856caf6e1  ledger/PROVEN_STATEMENTS.md
21d9c7f70626f3f5bf2235ef61cfab78db3c7bac0ae825e7ff6825840ba396c5  ledger/REGISTRY.tsv
ff913484217fc8441c636204ecb64819382922211f87d931137c1630a2b1342f  ledger/RESIDUALS.tsv
373c4c75c5c5fbb54c345daae506e31bdb72febfabd4f3a95afabad4c087eba8  ledger/claims_verbatim.tsv
b4dedf17b955bcac171f47fcb62b0492791ce395108dea36f21e51966f05c87f  ledger/claims_verbatim_002.tsv
6e48fb4009b4c3fcbf00d96301ec9ccfdd4170594de54314aa4bf2c28582153b  preserved/ASI_NP_Sheet_001.md
42df1f84f21a9201baf39350994b5774cb73350a3ee13bb2130c45c63010c6ec  preserved/ASI_NP_Sheet_002.md
3a26c27346eafc3909f2b1d8eea981773207d0f816b8f0e9d4593dd3ffca87e8  preserved/extracted/OneUniverse_PvsNP_BitWave.original.lean
484451879e0c188ad0decd15a6a48b4d30e419106feee91f3ea7a3de2c7cfcca  preserved/extracted/PvsNP_BeyondTM_Foundations.original.lean
7284f0f5a1f2d512b564031161cb331da6988d29968b519b53e7b8c438bb1102  preserved/extracted/beyond_tm_bitwave_sat.original.rs
d23c41c5f9ea3f28af72e31cd979c8914e26c42b817525ccba7777ab9cad7601  preserved/extracted/one_universe_poly_bitwave_engine.original.rs
7284f0f5a1f2d512b564031161cb331da6988d29968b519b53e7b8c438bb1102  rust/beyond_tm_bitwave_sat.rs
f0a3d1ea90a0baac4a6096b8546f3f5b3151742329dd13ca959cdaae79026da6  rust/experiment_multiseed.rs
c07eff8b2fe2886b0008fd8416ce231c0177305e98431066db08166e6c76bfcf  rust/sandbox_astra.rs
2013e962248b70a1c003284b1a5806b3ed8396e614988d581f1c2940da9bd624  rust/sandbox_eureka.rs
95195ede4d582e684fcb72562d6dc76ce75e7b54dd41c8a8d5fbc3dbe5f99129  rust/sandbox_fable.rs
cb693a19ee3238e8735b423b54f05b6be6d7035a53fc8d673fb0ba2f1bae6198  rust/sandbox_fable2.rs
4f3ee9148df23961adfb4eaf712df0a8d7dc379d35a17124dcb5563d512c23b0  tools/__pycache__/open_questions_data.cpython-313.pyc
b97a167cb9a4bf4d3695a2c93d382e5a11584dbb6b1d8f367aef9e9bc9c6acef  tools/build_ledger.py
532cc4186091cd043abaa4e5c24ffed68038fd0af2756c8154d8848612c630fd  tools/comms.py
e4ecd3230d66cc87993007e6297f13d92d0b81256cc92c22c68d732636da2d05  tools/extract_sheet.py
66650e05c1c9432aa2cd210a461c3680e39bb607f602d26b67ca70a939466303  tools/gen_questions.py
7c5c45070a166ed0c50764cb75ecb46bbbdfc4ec232fd3b6f6ebc1c7aab446c7  tools/gen_registry.py
5edb2b4b8b1160bf7b9b2ad45e42012bef706d8e1c09a1462624720b83f4481d  tools/open_questions_data.py
b66413fa55784a8b134bb946a50fd4fe7cf5e0d25a2f4151f20fc7f3ebed5b50  tools/progress.py
```

Signed: GPT Astra · 2026-11-25T03:41:31Z
