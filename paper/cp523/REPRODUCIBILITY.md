# Reproducibility and acceptance statement (CP523)

16 December 2026 — companion to the CP523 internally reviewed manuscript candidate. This is a static review of existing artifacts; no Lean compilation, export, kernel replay, or packaged reproduction script was executed in this review. The frozen project is unchanged.

## 1. Exact candidate and provenance

The staged archive is `PathUAM-CP514-source-release-candidate.zip` (3,128,447 bytes), SHA-256:

`bd4e7c29a4188344fd1ab21c2431b726f638cf04e55b3901b1ce80b2f959ad11`

The public-facing candidate has 1,255 ZIP file entries; the outer manifest covers all 1,254 other entries, and the project manifest covers all 1,223 other project files. CP522 checked exact manifest inventory, unique ZIP paths, no traversal or symlinks, all listed byte hashes, and byte equality of all 1,224 project files with CP512. No .olean or .ilean is present. Production provenance: commit d83c8435a7839d1ba4b1c9518fbd1c88c9a72ce4, tree 2a5dfc0bb988183b314cf7b483a2cf2301d06eca; the assembled project is in the archive, not necessarily in a plain checkout of that commit. The past production [job](https://github.com/Quantum4242/path-uniform-mixing-classification/actions/runs/49563352030/job/152608825984) is corroborating evidence, not a durable substitute for the archive.

The CP492 object evidence, CP512 reproduction archive and CP513 independent evidence archive were recovered as actual files and their previously recorded SHA-256 digests matched. CP512's entire 3,665-entry manifest also matched. The CP492/CP512/CP514 ledger is byte-identical, SHA-256 `0fbc1fddf13f66562b5afead6e4a57b5ea1ccd5f299a25c66cf085ba10c5a5a9`. CP522 separately checked all 1,214 ledger source hashes against CP514, the distinct target sets, each module and root result, and the CP359 inventory projection. CP492 and CP512 contain 1,210 identical raw axiom-output files (including the root); static parsing reproduced exactly 19,941 target records (9,957 module + 9,984 root, overlapping), with no nonpermitted axiom or sorryAx record. This is a check of recorded evidence, not independent execution or a count of distinct original theorems.

## 2. Dependencies and accepted fresh-project procedure

Toolchain: leanprover/lean4:v4.36.0; actual production Lean commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9 (Linux x86_64). The bundled lake-manifest.json fixes nine direct/transitive Lake package revisions:

| Package | Commit |
|---|---|
| mathlib | fc4f59e577feb1a4956671bc04ac18aaaf8cd842 |
| plausible | 054b228ce0ac61d767c6e71ba73a24728f191b72 |
| LeanSearchClient | 4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9 |
| importGraph | 8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0 |
| proofwidgets | 2f0f3520daeac2d9310ff25b7a877a0e5cdaa203 |
| aesop | 66ff77cf0c4c898799e4b94d14db55f7a02d0c5a |
| Qq | ff055a2fcc835935e0ae607339b455a5f5896b4b |
| batteries | b4b25a3886a16daacaf6615c2eea7170a6e8f458 |
| Cli | 50810f72af7618bee62fe9800dc26e806c188703 |

Use a newly extracted copy in a controlled, nonprivileged and preferably isolated Linux environment without credentials or unrelated private files, Python 3.11+, bash, GNU coreutils, Git, elan, network connectivity to obtain the pinned toolchain/packages/cache, and ample storage, memory and time. Before extraction, verify the archive hash against an independently obtained immutable publication record; verify the manifests, including that no unspecified files or links have been inserted. Do not use a development cache, old PathUAM objects, historical audit ledger, or historical fresh-certification state. Do not enable Python optimization (the unchanged verifier uses assertions). Use a fresh environment and distinct lineage, keep the working output separate from retained evidence, and do not activate the historical CI prototype. No lake update.

From the extracted candidate directory, the documented commands for a future reproducer are:

```bash
unset PYTHONOPTIMIZE LEAN_PATH
python3 verify_candidate.py
bash reproduce-fresh.sh setup
(cd project && lean --version)
bash reproduce-fresh.sh --lineage reviewer-fresh-1 --seconds 360 --slices 1
# Repeat the preceding command in the same workspace and lineage.
# At the final pass require:
bash reproduce-fresh.sh --lineage reviewer-fresh-1 --seconds 360 --slices 1 --require-complete
```

These commands are **not executed in CP522**. The preflight is offline integrity checking of the packaged evidence; setup is not offline because it uses lake exe cache get for pinned third-party dependencies. Verify the Lean version/commit before certification; certify.py also enforces the version and commit prefix. This is a fresh **project-source** run with trusted external Lean/Mathlib dependencies; not a clean rebuild of the entire dependency graph, not an enhanced independent kernel replay.

Static inspection: reproduce-fresh.sh clears LEAN_PATH, checks the project manifest and rejects an old PathUAM Lake output. run_slices.py checks the source manifest, calls the original certify.py with --all, one job and a 3600-second per-module timeout; --seconds is a scheduling budget, not a hard total wall time. certify.py enforces root import coverage, unique audit names, topological dependency scheduling, exit code zero, object existence, exact target lists and the permitted-axiom set. Checkpoint identity binds lineage, all tracked source hashes, exact Lean version string and verifier hash; resume checks persisted object/record inventory and raw audit contents. It persists a complete module checkpoint before the aggregate root phase. An abrupt interruption may invalidate a partially written checkpoint; restore a trustworthy earlier checkpoint from the same fresh run or restart cleanly, never edit state or import historical output to get a pass.

Positive completion requires the newly generated audit/certification-ledger.json to report complete/all, sources_unchanged, 1,209 passing modules, 9,957 module targets, 9,984 root targets, root status passed, exact source/name correspondence, no rejected axioms, and successful independent CP359 original-inventory projection (8,552/8,579). A zero exit from an incomplete slice is not completion; use --require-complete. run_slices.py can short-circuit on an existing complete ledger before rechecking it, so a copied historical ledger must never be accepted as a new run; the checker validates identity and counts, not independent-run provenance. Save actual command logs, fresh-run lineage, resource/environment record, exit codes and final hashes. This distinction is essential for a third-party reproducibility claim.

The Python sources were syntax-parsed and the shell file syntax-checked without running the packaged scripts. Runtime success of this release workflow on a third-party machine remains unestablished.

## 3. Independent acceptance boundary

Lean's official [Validating a Lean Proof](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) distinguishes semantic validation of the statement, ordinary elaboration/kernel acceptance, transitive axiom checks, rechecking serialized proof objects, and the stronger independently checked comparator route. A complete paranoid comparator verdict requires all configured kernels to accept the proofs as well as the statement and axiom gates. The statuses below apply to the frozen 4.36.0 artifacts and archived logs, not to an assumed behavior of a later tool version.

| Stage | Observed result |
|---|---|
| Original CP492 source production compilation and root audit | 1,209/1,209 modules; 9,957/9,957 module targets; 9,984/9,984 root targets |
| Original inventory CP359 independent ledger projection | 8,552 original module targets; 8,579 original root targets, present |
| CP498 independent Challenge/Solution exports, strict statement and definition comparison and permitted-axiom gate | Exports and pre-kernel gates completed; three core statements |
| CP498 entire paranoid comparator | Interrupted on first paranoid kernel, runner shutdown / exit 143; not a success |
| CP493, CP500, CP501 enhanced independent efforts | No completed full success; one historic log unavailable |
| CP510 ordinary leanchecker pilot | PathWalk passed; heavy PathEvenFiniteGapQ140B1PosBlock04 timed out |
| Third-party clean project-source replay | Not completed |
| Rebuild of all third-party dependencies from source | Not established |

CP522 read the actual CP513 comparator log, including first paranoid-kernel start and exit 143; CP510 actual pilot logs distinguish the passed light module from the timed-out heavy module. The comparator's preserved configuration names three statements and only propext, Classical.choice and Quot.sound. The matched manuscript-specific grid statement is specialized to nonnegative origin and positive algebraic step; the independently specified grid classification includes the broader domain, as does the frozen production grid sufficiency. Challenge is a specification with intentional theorem placeholders; it is never part of the proved project. Separate exports and raw runner evidence stay preserved privately. Neither a static source match nor a production certificate constitutes a completed independent enhanced kernel verdict.

## 4. Publication package and privacy

Stage one immutable release (tag/archive or archival repository with a persistent identifier) after editorial and author approval, containing the final paper and full mathematical supplement, the exact CP514 source ZIP and SHA-256, this guide, theorem map (already within CP514), license/NOTICE files, and a sanitized evidence summary. Cite the exact archive identifier and SHA-256 in the paper; no provisional DOI or public download URL is invented. The production commit is provenance, not the sole code release. Do not imply an artifact has been deposited before it actually is. CP512, CP492 objects and CP513 retain their original private evidence contents; raw logs, exported proof closures and compiled objects must not be published indiscriminately. A request for additional evidence should be handled with approved sanitized extracts, not private storage links.

Original code is MIT (maintainer-approved, Copyright (c) 2026 Quantum4242), original documentation/manuscript CC BY 4.0 (author metadata separate). Three compatibility backports retain Apache-2.0 and their original attribution; NOTICE identifies the actual compatibility changes. All 11 pinned license records were independently checked against the archived Git blob hashes and all nine Lake revisions match. The third-party dependency sources themselves are not bundled, and their terms are unchanged. The final author/affiliation, acknowledgments, AI-assistance wording, manuscript license/venue choice and publication authorization remain to be settled. This is a packaging check, not a legal determination.

A ZIP-wide heuristic scan found no private-library identifier, signed-URL pattern, credential-token pattern, runner/scratch path, or searched personal-name forms. It is not a guarantee of anonymity or the absence of all sensitive metadata. GitHub repository visibility is public; historical handoffs contain internal storage references. Do not include these in the public artifact or new publication text. Remove storage identifiers from the current handoff index, retain underlying historical evidence, and handle any historical Git cleanup separately with maintainer approval; an index edit cannot erase existing Git history. Check final PDF/TeX metadata, Git author identity, acknowledgments and release contents before public deposit; do not expose contact or identity details without approval.

## 5. Joint delivery gate

CP523 checks title, abstract, notation, equations, supplement, shared references and mathematical scope. The manuscript candidate and the frozen CP514 source archive are paired in the staged joint delivery; no tag, DOI, or public release is implied. Venue-native REVTeX typesetting and final author/venue/publication metadata require confirmation before public deposition. Do not rebuild, simplify or modify the frozen source. No claim of full third-party replay or enhanced kernel verification may appear unless actual completed evidence exists. Under the current freeze those two gates remain explicitly incomplete; no new execution is requested.
