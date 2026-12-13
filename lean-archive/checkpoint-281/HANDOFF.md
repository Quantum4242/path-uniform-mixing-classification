# CP281 — small-even density positivity

Completed CP278 job 151032551923/run 49098358787: 279/282 modules and 7680 named targets passed. PathEvenSmallRelations (including even_energy_pos) now certified. PathEvenSmallDensity lines 20 and 26 fail because simp already turned 0 < 1 - ... into ... < 1; applying sub_pos.mpr again is ill-typed. Removed exactly those two redundant tactic lines, preserving all statements and audit targets. Archive source commit 4bcfa8e0bb19ba994410438af9df5eb72f5409f4. No local Lean compilation claimed.

Pinned CP281 into small-even lane c44cd00e57208ca4aa0b052f43c999ffed6580db, run 49101385627 in progress; final lane f5ae0d73c3760beddb41c4b435a086669e0fc186, run 49101391513 pending. Odd CP280 run 49099768721 in progress; its source is unaffected by this correction.

Finite isolated Case0 job 151030152854 stopped with runner shutdown (exit 143) after starting PathEvenFiniteGapQ20B0. Original Case3 job 151016393926 certified PathEvenFiniteCases3 42/42, then runner shutdown during PathEvenFiniteGapCases3 (exit 143). No actual Lean error observed for either finite-gap module; do not claim it passed. Consider splitting expensive polynomial and gap subproofs or minimizing the import closure before repeated retries; do not weaken arithmetic obligations. Case1/2 still underway at first check.

Union of eight completed job logs (previous CP280 five plus 151032551923, 151030152854, 151016393926): 305 distinct historically passing modules / 7930 named targets by max successful count per module. Conservative historical coverage, not exact current commit ledger. Official candidate inventory unchanged 365 / 8552 (8579 aggregate). No main change, no new theorem or target. Full root audit still required.
