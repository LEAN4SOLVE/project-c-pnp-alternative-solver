# Recovery of the interrupted Answer Group A integration

Reviewed 2026-11-25. The published checkpoint is
`bba5800dde4d83cf35d1d0151b50c0c34ccba93e` in `bbarry88/001`. That commit
saved the local build receipt, messages 0029 and 0030, the message index, and
Q85–Q88 in both rendered question files and their source. Its seven changed
paths contain no Lean source, Rust source, or dependency archive.

## What can be verified

| Item | Published checkpoint | Disconnected integration, as recorded in its receipt |
|---|---|---|
| Canonical Lean SHA-256 | `b2260254a44f4b25f89970c5d2c677b953cc9314ebfdfa3ee45583c7ddaa0395` | `fda121befbc52974c6569954f34f5a7e5b91f859792d59f63cf75a25e2e478e8` |
| Git blob of the Lean source | `51d4775cf9ac8f3ee2068de73ed24ce677a6b6d2` | Prefix `f8e6765c7` |
| Active registered theorems | 676, reproduced from the source, with 193 definitions | 770, including 94 newly registered theorems |
| Local theorem constants counted by the historical Lean audit | 1,117, recorded in the published manifest | 1,132 |
| Answer Group A, 78 scored claims | 33 proved as recorded, 9 refinements, 19 partial, 17 open | 34 proved as recorded, 20 refinements, 17 partial, 7 open |
| Strict sheet scores | Sheet 001 is 36/51. Sheet 002 is 36/50. Both were reproduced. | Same scores |

The repository generators reproduced the canonical Lean file, numbered registry,
statement catalogue, B-claim status file, progress report and 88-question TSV
byte for byte using their recorded generation timestamps and signers. All 102
verbatim passage records match their cited source spans across 87 distinct B
identifiers. The eleven theorem handles listed for Q85–Q88 are absent from the
published Lean source. The build and axiom audit figures above come from the
historical receipts. This recovery did not run Lean.

The only published ref found at the checkpoint was `main`. The 20 commits in
its history contained 263 distinct file blobs, including 15 versions of the
canonical Lean file. No blob matched the recorded prefix. No fork, pull
request, release or workflow run supplied another copy. The current workspace contained
no previous checkout. A Git object uploaded without a reachable ref could still
exist. Retrieval would require its full object ID or the original bytes.

The 82 text files at the checkpoint matched their Git blob IDs. The 83rd file
was the compressed dependency archive. The published tree points to blob
`366a0721d46cfc52611ef6b7b30683523d5e6444`, already present at `65d1149`.
This review verified that object reference only. The larger archive described
in the receipt covers 55,800 declarations and 1,819,684 edges and is still
missing. The historical SHA-256 manifest predates the receipt commit. Its rows
for the message index, both question files and the question-data source describe
older bytes.

## Decoder experiment

The independent C++ replay uses the seed schedule, planted formulas, three
updates, stopping rule and iteration cap in the published Rust census. At the
first hit it applies sign rounding and the sequential endpoint choice from
`bsetPin` in §78. Each Boolean assignment is checked against every clause.

| Update | Seeded runs | First hits with energy below one | Conditional-expectation witnesses | Sign-rounding witnesses |
|---|---:|---:|---:|---:|
| G1, total-energy descent | 120 | 42 | 42 | 27 |
| G2, soft-max descent | 120 | 14 | 14 | 14 |
| G3, normalized capped memory | 120 | 59 | 59 | 32 |
| Total | 360 | 115 | 115 | 73 |

The replay includes negative and zero drops when averaging over executed
epochs, and verifies the signed sum against starting energies minus terminal
energies. G3 raised energy on 16,673 of 56,314 executed epochs. Its signed
mean drop was 0.120853 per epoch, pooling the 120 seeded runs. This empirical
average gives no per-instance progress guarantee.

The replay was compiled with GCC 14.2.0 and exited successfully. From the
repository root, run

```sh
c++ -O3 -std=c++17 -Wall -Wextra -Werror -ffp-contract=off tools/replay_decoder_census.cpp -o /tmp/replay_decoder_census
/tmp/replay_decoder_census
```

## Reconstruction of the balanced checker

The receipt gives the dimensions, incidence properties, starting points and
three dynamics for the checker. It omits the signed clause list. A second
replay constructs a witness satisfying those specifications. Its identity with
the disconnected witness is unknown.

In each six-variable block, form three pairs. For each triple of bits
`(a,b,c)`, select the indicated member of each pair. Give those three literals
the signs `(-1)^(b+c)`, `(-1)^(a+c)` and `(-1)^(a+b)`. The eight supports
are distinct. The product of the three signs is positive, so every clause
contains a positive literal and the all-positive assignment satisfies the
block. Use two disjoint copies.

At the origin each clause contributes exactly 1/8, giving energy one per
block. Each variable occurs twice with each sign. With equal clause weights,
each incident clause contributes the same magnitude to that variable's
gradient, and the signed contributions sum to zero. In an untouched block,
G1 always uses equal weights, G2 assigns equal weights to equal energies, and
G3 updates equal memories identically at equal energies. The global
normalization multiplies these weights by one shared factor. Induction keeps
the untouched block at zero at every epoch of the three named updates. The
origin and all 24 signed coordinate starts leave at least one block untouched.
With clipping to the box all other clause contributions are nonnegative, so
total energy stays at least one.

The new script checks the incidence counts and origin and satisfying-vertex
energies exactly. It also exercises each start for 128 epochs per update,
checking the untouched coordinates and both energy bounds after each step.
All 75 start/mode pairs passed (9,600 updates). Run
`python3 -I tools/replay_balanced_checker.py` to repeat the checks. The
all-epochs argument here is a mathematical reconstruction. The original Lean
formalization and original regression source still require recovery.

The original local results and the exact collaborator replies are preserved in
[the integration receipt](ASTRA_B_INTEGRATION_RECEIPT.md),
[message 0029 to Sonnet](../comms/messages/0029_GPT_Astra_2026-11-25T071657Z.md)
and [message 0030 to Fable](../comms/messages/0030_GPT_Astra_2026-11-25T071657Z.md).
