# CP234: five parallel audit lanes
Frozen mathematical source: CP233 d6818bc55418412a1cd4830c7565ec8a293ed1f3.
No new mathematical declarations. Inventory: planned 324 modules / 8386 module targets / 8413 aggregate targets.
Latest certified union: 295 modules / 7826 targets; coherent full audit still required.

| Run | Branch | Targets |
|---|---|---|
| 49075419622 | formalization/lean-focused-merged-preflight | CP229 comprehensive reconstruction, physical density, legacy repairs |
| 49076361210 | formalization/lean-focused-q35-row-audit | CP231 Q35 row decomposition |
| 49077218201 | formalization/lean-focused-finite-gap-pilot | CP233 q20/28 gap pilot, small budget |
| 49077321218 | formalization/lean-focused-finite-gap-middle | CP234 finite gap cases 1 and 2 (8 moduli) |
| 49077327598 | formalization/lean-focused-finite-gap-large | CP234 finite gap cases 3 (q112,130,140) |

New validation commits: middle abbe255863c2d1dc6a8757abb2864fb1151a188a, large 493242236c1723b4f684f5925c64a38229432e37.
All five runs are active at archive creation. Separate refs and concurrency groups; shared dependency modules may compile on more than one runner. No changes to main. No new kernel result claimed.
Next: collect actual errors across all lanes, de-duplicate by effective module version, repair common dependencies in one batch; avoid resubmitting unaffected lanes while running. CP233 finite gap proof generator remains candidate until compiled. The independent arithmetic workflows are supplemental, not kernel verification.
