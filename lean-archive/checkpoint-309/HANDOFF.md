# CP309 — q39 weighted classification and interrupted q70 recovery

Actual q39 CP301 job151106810543 (run49122514185) stopped exit143, shutdown signal, after 26m45s in TripleQ39, no declaration error. CP309 candidate replaces two overlapping 228-row calculations with a single weighted residual classification and direct scaled coefficient deduction via existing representative coefficients and scaled_dead. Preserves all public theorem statements and original audit targets; exact independent replay of 4332 ordered pairs (all six k, both signs, all ordered i,j) confirms classification and six sums3134880. No Lean certification or measured speedup yet. Initial workflow commit91241c0efda5603e170d936d197db630e6b8f2ab, run49127221478, superseded by self-check correction a9ba3b35efb810f8da29afee6eda1aefbf75c89f (tactic sequencing rw <;> decide), run49127259773 pending; same branch concurrency cancel-in-progress true requests replacement of initial candidate; cancellation not yet verified. Module budget7200s, job cap300min. No unnecessary module split.

Actual CP302 q70 job151108312716 run49122995916 passed q70b0/b1 Base and q70b0 Coeff; runner shutdown exit143 during q70b0 Cover. Three new original targets; q70 literal budget fixed actual prior elaboration failures. CP309 q70 recovery commitc526867525338c64cae9516983b50e7d79d1e0b0 run49127280078 queued, two independent jobs, exact same proof variants, no new proof change. Other active replacement jobs unchanged. CP307 source integration success remains frozen, 407/8552/8579. Historical 336/365 and8314/8552, six full sectors. Only actual kernel certificates counted, no new whole module. Original full inventory and CP298.8 strict final gate retained. No main edits, no scope expansion. Preserve CP292 manuscript and seven independent review requirements.

```json
{
  "base": {
    "modules": 336,
    "targets": 8311
  },
  "additions": [
    {
      "originalOwner": "PathEvenFiniteGapCases1",
      "declaration": "PathUAM.EvenFiniteInteger.Certificates.q70_b0.target_checked",
      "diagnosticOwner": "PathEvenFiniteGapQ70B0Base",
      "run": 49122995916,
      "job": 151108312716
    },
    {
      "originalOwner": "PathEvenFiniteGapCases1",
      "declaration": "PathUAM.EvenFiniteInteger.Certificates.q70_b1.target_checked",
      "diagnosticOwner": "PathEvenFiniteGapQ70B1Base",
      "run": 49122995916,
      "job": 151108312716
    },
    {
      "originalOwner": "PathEvenFiniteGapCases1",
      "declaration": "PathUAM.EvenFiniteInteger.Certificates.q70_b0.checked_coefficients",
      "diagnosticOwner": "PathEvenFiniteGapQ70B0Coeff",
      "run": 49122995916,
      "job": 151108312716
    }
  ],
  "counts": {
    "modules": 336,
    "targets": 8314
  },
  "certifiedSectors": 6,
  "orderedPairChecks": 4332,
  "sums": [
    3134880,
    3134880,
    3134880,
    3134880,
    3134880,
    3134880
  ]
}
```
