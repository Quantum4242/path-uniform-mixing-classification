# CP298.1 — incremental verification status (2026-12-13 12:27 UTC)

User requested decimal subcheckpoints for incremental changes. Continue the CP298 archive branch; reserve CP299/300 for substantive proof milestones. CP300 is a target for full acceptance, never a substitute for kernel certification.

Retrieved actual workflow/job metadata: degree-pruned q20 b0 run 49108877214/job 151063773527 and unpruned run 49107839260/job 151060469354 both completed CP278 isolated-sector assembly and are in the final audit step. The CP298 exact-arithmetic workflow 49108877285 succeeded but is not Lean certification. Both coefficient-job logs returned BlobNotFound. No coefficient theorem certified this round. Keep both distinct proof approaches running; do not resubmit either unchanged.

Sibling run 49103940734: q20 b1 job 151048136279 remains in final audit; q28 b1 job 151048136483 reports in_progress despite previously retrieved runner shutdown signal. q28 b0 job 151048136494 now reports the final CP278 audit step failed and upload/post steps skipped, while overall job metadata remains in_progress. Actual log returned BlobNotFound. Cause unclassified; do not invent a Lean diagnostic or rerun unchanged based solely on this metadata.

Odd run 49102653429/job 151044085724 and final classification run 49102385748/job 151050674738 remain in final dependency preflight, with CP276/277 overlay installation completed. CP291 run 49104705917 success already counted; CP292 diagnostic run 49105768840 failed overall, with three certified individual obligations previously recorded. Do not double count.

Reviewed CP297 generator, CP295 all-sector recurrence profile and CP278 split source. CP298 workflow diff changes branch, archive pin, and generator only. The CP297 pilot is fixed to n=5, b=false; extension to b=true must include the iOffset recurrence term and a proof of its unchanged-histogram child (for step 1). CP295 exact recurrence already includes this term, so a successful b=false pilot must not be mechanically copied to b=true sectors. Preserve all target names and audit ownership. Generalize only after actual pilot diagnostics, to avoid duplicative or speculative submissions.

Official historical coverage unchanged: 334/365 modules, 8213/8552 named targets; candidate source 365/365. No main modification, no new Lean source submission, no new certified results. Retain CP292 manuscript requirements. Next: inspect actual failed job logs, then repair or generalize proven coefficient route. No research-scope expansion.
