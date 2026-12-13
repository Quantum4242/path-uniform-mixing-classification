# CP311 — q40/q50 complete, q56 core certified; recover naming linter only

Actual CP305 job151111214452 run49123913081 SUCCESS, FOCUSED RESULT284/284. q40b1 and q50b1 each Base/Coeff/Cover/Pos 1/1, final wrappers2/2. Twelve newly counted original named declarations. Both biases of q40 and q50 now certified; q-level readouts not counted. Actual CP305 job151111214232 FAILURE, FOCUSED RESULT282/284. q56b0/b1 all four core modules each passed1/1. Eight new original named declarations. Both wrappers printed valid and positive_gap with exactly propext, Classical.choice, Quot.sound but exit1 due to Lean.Linter.constructorNameAsVariable at line17:0, deterministic 200000-heartbeat whnf timeout. Do not count four wrapper targets or full sectors until exit0. No theorem proof error reported.

CP311 candidate workflow commit9404ff0cdb4e43c4f91ce296f1cb82ff5aa73d0f branch formalization/lean-focused-q56-linter-cp311, run49128204271 in progress. Two independent q56 recovery jobs. Only add set_option linter.constructorNameAsVariable false to respective final wrapper before local irreducibility attribute, byte-for-byte reversible source patch. Naming style linter only, all Lean elaboration/kernel/axiom checks unchanged. Exact existing shared-cache/core proof versions preserved. Module timeout7200s, job cap300min, expected358 diagnostic units/8394 targets. No actual result for new option yet; do not claim success. No other repair or speculative proof splitting this round.

Dedup against CP293 whole-module ledger and CP298.11 through CP310 target deltas: twenty new original identities; historical336/365 modules,8335/8552 module targets; eight of26 complete sectors, remaining217 original targets. CP309 q39 still auditing, CP310 two Cases2 recovery jobs entered actual audit, other active jobs unchanged. CP307 source integration proof-of-concept remains frozen; final integration should include generic certified q40b1/q50b1 (CP305) as well as q20b1/q50b0 (CP303), preserving special q20b0 generator. No repeated partial preflight. Final strict CP298.8 full gate, original8552/8579 identities, no main edits, no scope expansion. CP292 manuscript and seven independent reviews preserved.

```json
{
  "base": {
    "modules": 336,
    "targets": 8315
  },
  "additions": [
    {
      "originalOwner": "PathEvenFiniteGapCases1",
      "declaration": "PathUAM.EvenFiniteInteger.Certificates.q40_b1.target_checked",
      "diagnosticOwner": "PathEvenFiniteGapQ40B1Base",
      "run": 49123913081,
      "job": 151111214452
    },
    {
      "originalOwner": "PathEvenFiniteGapCases1",
      "declaration": "PathUAM.EvenFiniteInteger.Certificates.q40_b1.checked_coefficients",
      "diagnosticOwner": "PathEvenFiniteGapQ40B1Coeff",
      "run": 49123913081,
      "job": 151111214452
    },
    {
      "originalOwner": "PathEvenFiniteGapCases1",
      "declaration": "PathUAM.EvenFiniteInteger.Certificates.q40_b1.coverage",
      "diagnosticOwner": "PathEvenFiniteGapQ40B1Cover",
      "run": 49123913081,
      "job": 151111214452
    },
    {
      "originalOwner": "PathEvenFiniteGapCases1",
      "declaration": "PathUAM.EvenFiniteInteger.Certificates.q40_b1.positive_integer",
      "diagnosticOwner": "PathEvenFiniteGapQ40B1Pos",
      "run": 49123913081,
      "job": 151111214452
    },
    {
      "originalOwner": "PathEvenFiniteGapCases1",
      "declaration": "PathUAM.EvenFiniteInteger.Certificates.q40_b1.valid",
      "diagnosticOwner": "PathEvenFiniteGapQ40B1",
      "run": 49123913081,
      "job": 151111214452
    },
    {
      "originalOwner": "PathEvenFiniteGapCases1",
      "declaration": "PathUAM.EvenFiniteInteger.Certificates.q40_b1.positive_gap",
      "diagnosticOwner": "PathEvenFiniteGapQ40B1",
      "run": 49123913081,
      "job": 151111214452
    },
    {
      "originalOwner": "PathEvenFiniteGapCases1",
      "declaration": "PathUAM.EvenFiniteInteger.Certificates.q50_b1.target_checked",
      "diagnosticOwner": "PathEvenFiniteGapQ50B1Base",
      "run": 49123913081,
      "job": 151111214452
    },
    {
      "originalOwner": "PathEvenFiniteGapCases1",
      "declaration": "PathUAM.EvenFiniteInteger.Certificates.q50_b1.checked_coefficients",
      "diagnosticOwner": "PathEvenFiniteGapQ50B1Coeff",
      "run": 49123913081,
      "job": 151111214452
    },
    {
      "originalOwner": "PathEvenFiniteGapCases1",
      "declaration": "PathUAM.EvenFiniteInteger.Certificates.q50_b1.coverage",
      "diagnosticOwner": "PathEvenFiniteGapQ50B1Cover",
      "run": 49123913081,
      "job": 151111214452
    },
    {
      "originalOwner": "PathEvenFiniteGapCases1",
      "declaration": "PathUAM.EvenFiniteInteger.Certificates.q50_b1.positive_integer",
      "diagnosticOwner": "PathEvenFiniteGapQ50B1Pos",
      "run": 49123913081,
      "job": 151111214452
    },
    {
      "originalOwner": "PathEvenFiniteGapCases1",
      "declaration": "PathUAM.EvenFiniteInteger.Certificates.q50_b1.valid",
      "diagnosticOwner": "PathEvenFiniteGapQ50B1",
      "run": 49123913081,
      "job": 151111214452
    },
    {
      "originalOwner": "PathEvenFiniteGapCases1",
      "declaration": "PathUAM.EvenFiniteInteger.Certificates.q50_b1.positive_gap",
      "diagnosticOwner": "PathEvenFiniteGapQ50B1",
      "run": 49123913081,
      "job": 151111214452
    },
    {
      "originalOwner": "PathEvenFiniteGapCases1",
      "declaration": "PathUAM.EvenFiniteInteger.Certificates.q56_b0.target_checked",
      "diagnosticOwner": "PathEvenFiniteGapQ56B0Base",
      "run": 49123913081,
      "job": 151111214232
    },
    {
      "originalOwner": "PathEvenFiniteGapCases1",
      "declaration": "PathUAM.EvenFiniteInteger.Certificates.q56_b0.checked_coefficients",
      "diagnosticOwner": "PathEvenFiniteGapQ56B0Coeff",
      "run": 49123913081,
      "job": 151111214232
    },
    {
      "originalOwner": "PathEvenFiniteGapCases1",
      "declaration": "PathUAM.EvenFiniteInteger.Certificates.q56_b0.coverage",
      "diagnosticOwner": "PathEvenFiniteGapQ56B0Cover",
      "run": 49123913081,
      "job": 151111214232
    },
    {
      "originalOwner": "PathEvenFiniteGapCases1",
      "declaration": "PathUAM.EvenFiniteInteger.Certificates.q56_b0.positive_integer",
      "diagnosticOwner": "PathEvenFiniteGapQ56B0Pos",
      "run": 49123913081,
      "job": 151111214232
    },
    {
      "originalOwner": "PathEvenFiniteGapCases1",
      "declaration": "PathUAM.EvenFiniteInteger.Certificates.q56_b1.target_checked",
      "diagnosticOwner": "PathEvenFiniteGapQ56B1Base",
      "run": 49123913081,
      "job": 151111214232
    },
    {
      "originalOwner": "PathEvenFiniteGapCases1",
      "declaration": "PathUAM.EvenFiniteInteger.Certificates.q56_b1.checked_coefficients",
      "diagnosticOwner": "PathEvenFiniteGapQ56B1Coeff",
      "run": 49123913081,
      "job": 151111214232
    },
    {
      "originalOwner": "PathEvenFiniteGapCases1",
      "declaration": "PathUAM.EvenFiniteInteger.Certificates.q56_b1.coverage",
      "diagnosticOwner": "PathEvenFiniteGapQ56B1Cover",
      "run": 49123913081,
      "job": 151111214232
    },
    {
      "originalOwner": "PathEvenFiniteGapCases1",
      "declaration": "PathUAM.EvenFiniteInteger.Certificates.q56_b1.positive_integer",
      "diagnosticOwner": "PathEvenFiniteGapQ56B1Pos",
      "run": 49123913081,
      "job": 151111214232
    }
  ],
  "counts": {
    "modules": 336,
    "targets": 8335
  },
  "certifiedSectors": [
    "20:0",
    "20:1",
    "28:0",
    "28:1",
    "40:0",
    "40:1",
    "50:0",
    "50:1"
  ]
}
```
