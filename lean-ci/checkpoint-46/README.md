# Candidate: exact q35 budget and general odd-modulus bridge

The last completely verified checkpoint is 40 modules / 214 aggregate
audit targets (run 48493101044). The 43-module run 48495212808 stopped at
Q35Lattice.axis_bounds with a deterministic elaboration timeout.
Q35Lattice.kernel itself compiled and reported the three permitted axioms.
The subsequent two candidate modules were not compiled.

This overlay replaces only the failed Q35Lattice candidate, factoring
its absolute-value inequalities through small natural-number lemmas.
Three further candidate modules prove the pruning of the exact occupancy
recurrence, the universal normalization and total relation-cost criterion,
and the explicit q35 error budget leading to physical UAM on P34.
The target inventory is 46 modules, 212 module-level audit entries and
239 aggregate entries. These are submission counts, not pass counts.

Independent exact integer arithmetic on all 73 short relations and
289 target vectors gives error 31239432/83521 and remaining slack
60515127/83521, matching the manuscript. The sum-of-absolute-contributions
bound is 38013192/83521. The integer calculation is supporting evidence,
not a substitute for Lean. No new mathematical module is claimed
kernel-verified before its actual CI run. Historical source and logs
are retained.
