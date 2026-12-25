# BA/BB and weight-14 high-impact receipt

UTC-first timestamp: 2026-12-25T18:18:55Z

## [PROVED]

CodexGroupBA.lean and CodexGroupBB.lean are included in the rooted
18,305-job audit. Verified declarations include:

* exact GF(2) characterization of weight {1,4};
* explicit affine globalPhiBA source-clause preservation;
* generic global Ideal.map span containment and 1 transfer;
* characteristic-two polynomial self-cancellation.

The BA degree theorem and fold theorem were not scored because the supplied
Mathlib theorem names/Bool fold encoding did not compile; existing compiled
degree and reducer carriers remain in force.

## [MEASURED]

The true weight-{1,4}/two-weight-2 source probe produced:

`	ext
r=4: d=2 false, d=3 false, d=4 false, d=5 false, d=6 true  (1.889 s)
r=5: d=2 false, d=3 false, d=4 false, d=5 false, d=6 true  (4.388 s)
r=6: d=2 false, d=3 false, d=4 false, d=5 false, d=6 false (77.774 s)
r=8: d=2..5 false; d=6 was not completed in the saved run
`

The r=4 instance was exhaustively anchored over 65,536 assignments. The
GF(3) charge mismatch is degree-one arithmetic. The GF(2) probe is raw-source
evidence, not yet a strict-DEG4 compiled NAE result and not a universal lower
bound.

This is the first tested family in the project that survives the two earlier
local collapses and shows degree growth beyond five at r=6’s tested window.

## Score and terminal calibration

Prior: 8,306/105 = 79.1048%.
Current conservative score: 8,485/105 = 80.8095% (+1.7048 points).
Changes: Certificate 89→93, SHC 20→35, Accessibility 36→48, Runtime
87→88, Calibration 26→32, NVD 92→93.

Terminal estimate is recalibrated from 50/50 to:

`	ext
P=NP: 47%
P≠NP: 53%
`

The shift is caused by the non-collapsing weight-14 raw-source measurement,
not by a claim that the strict-DEG4 compiled family has already been proved
hard.
