# CP279 — final preflight synchronization

Recovered CP273–278 and the final PathClassification source, including all three final theorem statements. No new mathematical scope or candidate targets. Official inventory remains 365 modules / 8552 module targets / 8579 aggregate targets.

Verified CP278 is a direct descendant of CP277 (2 commits ahead, 0 behind). Final classification workflow had pinned CP277, excluding the CP278 even_energy_pos correction. Updated only the archive pin on formalization/lean-focused-final-classification to b4a1d3d4c6b69b3577f84ee7dcad481dd65ebb75; commit 94343d6db8db2c570d2779263018774ea4ba3dcb, run 49099308186 pending at check. The old CP277 final run 49097954080 was pending at check; do not interpret its eventual small-even results as testing CP278. No changes to main or Lean sources.

Re-read completed job logs:
- 151026525611 (run 49097099760): 278 modules / 7677 successful named targets. PathEvenFreeCoverage 3/3 and PathGridEvenTransport 4/4 passed. PathEvenSmallRelations failed at even_energy_pos (200000 heartbeats); dependent theorem failed and SmallDensity blocked.
- 151022170912 (run 49095724072): 283 modules / 7717 successful named targets; q7 full support unsolved goal and q35 elaboration timeout. CP277 repair addresses these without changing theorem statements.
- 151009074531 (run 49091575671): 9 modules / 51 successful named targets, physical necessity lane success.
- Union of these three logs by module name: 292 distinct passing modules / 7761 named targets (using maximum per-module count where repeated). This is a conservative historical evidence count, not an exact current-commit certification ledger; do not sum overlapping runs, nor count candidate edits as certified.

Concurrent verification at recovery:
- CP278 small-even readout: run 49098358787, job 151032551923 in progress.
- CP277 odd certificates: run 49097949339 in progress.
- CP278 sector-isolation diagnostic run 49098249003: Cases0, 1, 2 jobs 151030152854, 151030153139, 151030153129 in progress. Diagnostic split preserves target names, never add the 26 extra compilation units to official inventory.
- Outer finite retry: run 49093904409 in progress at check.
- New full classification run 49099308186 pending.

Next: use fresh logs to fix only actual Lean errors and confirm finite sector audit, odd grid certificates, small-even Fourier/readout and the unified PathClassification. Do not rerun unchanged sources solely to increase counts. No local Lean compilation or new Lean proof claimed in CP279.
