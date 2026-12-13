# CP323 — recover 16 historical named audits from a stopped CP229 job

Parent CP322 aa131c2b1f1003a7ecdb476365fc5131fb45aaac confirmed before write. Historical reconciliation only: no new kernel run and no new mathematical result.

Actual run49139765194 job151161724925, q70b0 run49139352847 job151160408439, q39 run49134567932 job151145217192 and q80 run49130505337 attempt2 job151160356446 all still in progress per jobs/steps. Three development lanes have successful restore step and first slice in progress, which is not evidence of cross-runner cache hits. No duplicate dispatch.

Historical audit recovery: run49075419622 job150958203287, head6c2f3396ccbbb38a6de6831e1ec5ec07a7256f95, overall failed due runner shutdown, nevertheless log explicitly reports PathEvenSelectedTransport exit=0 audited=8 expected=8 passed=True at 06:25:52.327Z, PathEvenSymTransport exit=0 audited=6 expected=6 passed=True at 06:25:57.233Z, PathEven385Closure exit=0 audited=2 expected=2 passed=True at 06:26:02.330Z (2026-12-13 UTC). Exact effective verifier checks exit0, output file, sorted actual fully qualified named audit equality, accepted axioms, no sorryAx or declaration uses. All three owners absent from CP293 historical-coverage.json, job absent from its jobIds; CP298.8 module delta adds only PathGridFiniteEven, CP300 module delta only PathEvenFiniteCases2, subsequent finite sector deltas do not include these three. Old workflow logs emit effective source and audit names; CP222/225/228 repair scripts explicitly preserve audit names. Old archive pin ac6dbeb710ac18dc5c2fd97b02408f39ed3038e3 and final baseline archive pin9a0ea3c31af553ce2693843c2e14914f632ebb8b have identical 37 blobs across CP214–229 (recursive trees not truncated). Exact assembled source/dependency hashes not reconstructed; this is historical cross-snapshot coverage, NOT proof of final snapshot certification. Freeze old successful proof bodies; do not independently resubmit unchanged proofs; final full fresh gate remains.

Named identities recovered:
- PathUAM.EvenSelectedTransport.minimal_unscale
- PathUAM.EvenSelectedTransport.shift_congruence
- PathUAM.EvenSelectedTransport.term_factor
- PathUAM.EvenSelectedTransport.selected_data
- PathUAM.EvenSelectedTransport.coset_budget
- PathUAM.EvenSelectedTransport.large_half_turn_excluded
- PathUAM.EvenSelectedTransport.five_large_half_turn_excluded
- PathUAM.EvenSelectedTransport.block_geometry_large_origin
- PathUAM.EvenSymTransport.origin_even
- PathUAM.EvenSymTransport.lift_abs_stat
- PathUAM.EvenSymTransport.origin_abs_stat
- PathUAM.EvenSymTransport.origin_half_data
- PathUAM.EvenSymTransport.unit_inventory
- PathUAM.EvenSymTransport.unit_histogram
- PathUAM.Even385Closure.selected_385_half_turn_impossible
- PathUAM.Even385Closure.block_geometry_385_origin

Other old runs inspected: 49086479003 job150992967817, 49092371856 jobs151011581107/151011581305, 49077327598 job150964226265, 49077321218 job150964204855: no further additions (Cases2 already counted). CP293 already lists jobs151016393724/151016393926/151015221027/150968765434, not repeated. Prior turn traversed all907 metadata records, but historical job-level reconciliation is incomplete; continue older unaccounted jobs in next rounds. No assumption that old source identities are universally unchanged.

Historical comparable counts: modules336+3=339/365, targets8358+16=8374/8552, complete finite sectors10/26 unchanged. Remaining26 original modules,178 named targets,16 sectors. Candidate365/365. No fresh certification or new workflow this round. Preserve Lean4.36.0, original8552/8579 full fresh CP298.8 gate, CP317 integration, CP292 manuscript/seven reviews, no main edits or scope expansion.
