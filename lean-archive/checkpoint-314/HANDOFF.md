# CP314 — development-only resumable compilation pilot

Actual q80 job151108312944 run49122995916: both Base and b0 Coeff passed1/1, then runner shutdown exit143 in Cover. Three new historical original targets. Actual q130b1 job151119640555 run49126586336: Base and Coeff passed1/1, then runner shutdown exit143 during Cover. Two new targets, confirms CP308 scoped budget succeeds for this sector. q140b0 job151119640824 stopped exit143 during Base, no new certificate. q98b0 CP310 job151123441323 audit step failed, logs unavailable (404), do not infer diagnosis. q39, q56 and other active proofs remain auditing, no changes to those jobs. Historical336/365 and8343/8552, eight full sectors. No duplicate new targets. Remaining209 original targets.

CP314 dev-only verifier path lean-archive/checkpoint-314/verify_dev314.py at commit88c21d6d7479744634df6c5695c49ec75c601e84, derived from strict CP204 but isolated; original CP204 and CP298.8 final verifier unchanged. Content-addressed module keys include exact source, external Lean binary/version, platform, pinned configuration, hashes of external Lean/Mathlib compiled files, expected named axioms and transitive direct dependency input/compiled-artifact hashes. Validate every artifact and companion file hash and raw audit against standard3; cache successful exit0 only; temporary entry then atomic rename; cache hits and fresh-development marked separately. Exit75 denotes a partial successful slice, actual errors fail. No cached development result counted as fresh formal certification. Not a cryptographic trust anchor against malicious cache writers. Final strict gate must recompile all from scratch.

Pilot q80 workflow commit e881c311fc6424f22e71aef90f122e9b221903df on formalization/dev-resumable-cp314, run49130505337 pending. Six 600-second scheduling slices; active declaration can run beyond slice boundary, save persistent Actions cache at completed slice boundary; abrupt runner shutdown may lose unsaved current slice, not previously saved cache. Restore prefix scoped to same branch (use this persistent development branch for retries, do not assume sibling-branch cache sharing). Synthetic fixtures test valid restore, source/dep/environment/target invalidation, companion corruption, forbidden axiom rejection. Tests and actual Lean cache hit/speedup not yet measured. Initial pilot cc7c38d12e3d84011f626d5ed90cf303a69280c9 run49130485085 superseded by Bash errexit handling fix; same-branch cancellation requested, not confirmed. No other active proof job cancelled. Do not dispatch further recovery until actual pilot evidence or real errors justify it; q130b1 and q140b0 await recovery, q98b0 actual logs pending. No main edits or scope expansion. Keep CP313 integration recipe and CP307 source preflight, final CP298.8 fresh full gate 8552/8579, CP292 manuscript/seven reviews.

```json
{
  "base": {
    "modules": 336,
    "targets": 8338
  },
  "additions": [
    {
      "originalOwner": "PathEvenFiniteGapCases2",
      "declaration": "PathUAM.EvenFiniteInteger.Certificates.q80_b0.target_checked",
      "diagnosticOwner": "PathEvenFiniteGapQ80B0Base",
      "job": 151108312944,
      "run": 49122995916
    },
    {
      "originalOwner": "PathEvenFiniteGapCases2",
      "declaration": "PathUAM.EvenFiniteInteger.Certificates.q80_b1.target_checked",
      "diagnosticOwner": "PathEvenFiniteGapQ80B1Base",
      "job": 151108312944,
      "run": 49122995916
    },
    {
      "originalOwner": "PathEvenFiniteGapCases2",
      "declaration": "PathUAM.EvenFiniteInteger.Certificates.q80_b0.checked_coefficients",
      "diagnosticOwner": "PathEvenFiniteGapQ80B0Coeff",
      "job": 151108312944,
      "run": 49122995916
    },
    {
      "originalOwner": "PathEvenFiniteGapCases3",
      "declaration": "PathUAM.EvenFiniteInteger.Certificates.q130_b1.target_checked",
      "diagnosticOwner": "PathEvenFiniteGapQ130B1Base",
      "job": 151119640555,
      "run": 49126586336
    },
    {
      "originalOwner": "PathEvenFiniteGapCases3",
      "declaration": "PathUAM.EvenFiniteInteger.Certificates.q130_b1.checked_coefficients",
      "diagnosticOwner": "PathEvenFiniteGapQ130B1Coeff",
      "job": 151119640555,
      "run": 49126586336
    }
  ],
  "counts": {
    "modules": 336,
    "targets": 8343
  },
  "certifiedSectors": 8
}
```
