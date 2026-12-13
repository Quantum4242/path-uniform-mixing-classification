# Checkpoint 266 — targeted repairs, parallel verification

Base: ae2ab1c78cae5261422606684ad5c837cee18ab7; inventory unchanged: 352 candidate modules, 8497 named module audit targets (8524 aggregate). The grid verification branch is still at the 351-module CP264 inventory. No new declaration is counted as certified.

- Necessity repair: 3ab6a95c4728de85d2e1a7c8034f7c33ad9f7a6a, run 49090592786, pending. Previous run 49089912336: 6/7 modules, two failed declarations in folded recovery and uniqueness. Use exact conditional rewriting rather than broad simp. The archived script corrects doubled regex escapes in the inline guard; the Lean source changes are identical. Independently compare named audit targets and prohibited tokens before compiling.
- Grid repair: 6224a8ab2ed21597498b0d64545e437891aae3b2, run 49090679873, pending. Previous run 49089119362: 277/279. Apply ENNReal.toReal_ofReal (hp z), Circle.exp.continuous (confirmed in pinned mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842), and parser whitespace repairs. Preserve statements and dependencies.
- Finite cases: run 49089928624 (case 1 retry); run 49088018617 (cases 0,2,3 in progress; case 1 failed in original matrix). No duplicate submissions for active jobs.
- Exact arithmetic run 49090592745 passed; not a kernel certificate.

Apply repair scripts to reconstructed workspace only, using its path as argv[1]. No changes to main. No new modules or audit targets. Prioritize actual failed job diagnostics and main-theorem dependency integration. Deduplicated global certificate count still requires collection of successful audit logs and source fingerprints.
