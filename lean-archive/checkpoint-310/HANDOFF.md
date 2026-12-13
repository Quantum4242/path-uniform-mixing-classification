# CP310 — preserve exact Cases2 proof blocks, recover two stopped sectors

Actual CP300 q98b0 job151104652499 (run49121827078) passed Base1/1 and Coeff1/1, then runner shutdown exit143 during Cover. Base already counted CP300; checked_coefficients is one new original target. q100b0 job151104652587 failed at PathEvenFiniteCases2 exit124 after1800s, all own finite-gap proof modules blocked. This is a repeat of the shared reconstruction resource bottleneck (Cases2 historical56/56), not an established mathematical error. Preserve all original reconstruction blocks and their audit targets.

CP310 workflow commitbfa1436b47dd68ef08c44dafead766fc20d571fd on formalization/lean-focused-cases2-recovery-cp310, run49127762853 queued, two independent jobs q98b0 and q100b0 only. Uses exact CP301 namespace isolation method that already compiled four Cases3 blocks (7/7 each), adapted to the eight original Cases2 blocks q80,q98,q100,q110 both biases (56 named targets). No proof statement or block content change; sector imports narrowed; 365 diagnostic units/8394 targets preflight, 7200s per module,300min job. Existing CP300 local literalList budget q100b0 retained. This candidate source isolation has not yet been validated in generated workspace. No duplicate active target.

CP309 q39 revised job151121923079 run49127259773 entered actual audit; superseded run49127221478 now confirmed cancelled. CP309 q70 recovery two jobs, CP308 q130/q140 four jobs, q98b1 recovery, CP302 q80, CP303 q110/q112, CP305 q56/q40q50 and CP300 q100b1 still auditing. No new q39 result. CP307 successful source integration frozen, no rerun. Historical union336/365 and8315/8552; six full sectors. No main edits, no scope extension, retain final CP298.8 full gate and CP292 seven-review manuscript specification.

```json
{
  "base": {
    "modules": 336,
    "targets": 8314
  },
  "additions": [
    {
      "originalOwner": "PathEvenFiniteGapCases2",
      "declaration": "PathUAM.EvenFiniteInteger.Certificates.q98_b0.checked_coefficients",
      "diagnosticOwner": "PathEvenFiniteGapQ98B0Coeff",
      "run": 49121827078,
      "job": 151104652499
    }
  ],
  "counts": {
    "modules": 336,
    "targets": 8315
  },
  "certifiedSectors": 6
}
```
