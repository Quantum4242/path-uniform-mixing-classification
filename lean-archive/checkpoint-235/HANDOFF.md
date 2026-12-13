# CP235 Q35 row-certificate audit

Source run 49076361210, job 150961199640. Focused result 34/35 modules, 161 complete module targets. Q35Mixing exit=1, audited=6 expected=6. Sole compiler error: PathUAM/PathZZZZZZZZZZZZQ35Mixing.lean:243:2: error: No goals to be solved.

Actual audit output:

```
'PathUAM.Q35.error_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'PathUAM.Q35.base_targets' depends on axioms: [propext, Classical.choice, Quot.sound]
'PathUAM.Q35.total_error_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'PathUAM.Q35.exact_error' depends on axioms: [propext, Classical.choice, Quot.sound]
'PathUAM.Q35.uniform_thirty_four' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The extra tactic on line 243 follows rw [h], which already closes the goal. repair235.py removes only that tactic. Original public declarations unchanged. The module is not counted as passed until the rerun returns success.

Replacement run 49077495323, validation commit ed1c3021485332515505b7380d12f02c37ff5739. Other four runs remain active: 49075419622, 49077218201, 49077321218, 49077327598. No change to main or public audit inventory. Latest complete-module union remains 295/324 and 7826/8386 targets pending de-duplicated new passes.
