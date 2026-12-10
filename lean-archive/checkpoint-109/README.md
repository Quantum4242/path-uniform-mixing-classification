# PathUAM checkpoint-109 — frozen candidate archive

**NOT a verified release.** This branch is an archival snapshot only. No changes to main or the active Lean validation branch. The archive includes all 39 not-yet-submitted candidate modules (71–109), the complete 109-module root/audit inventory, pinned toolchain and checker, independent exact checks, and Chinese handoff instructions.

Restore by using the effective 70-module workspace assembled at commit 02ae620f781f66ab0dbe4adf39a79d2cb3d09479, applying the ZIP overlay, and replacing the root/audit list. The complete local handoff ZIP additionally includes the assembled 109-module workspace and historical repairs.

- Candidate: 109 modules, 723 module audit targets, 750 aggregate targets.
- Last fully certified aggregate: 60 modules / 349 targets, run 48624941013.
- Latest completed partial run: 63/70 modules passed, run 48638657954.
- Active validation: repair5, run 48641011064. Query fresh status before continuing.
- ZIP SHA256: 1ea3e3e4014a8358f78566429dc9d9ced6feba5beb166f79ca878d0e47995814.
- Git blob SHA: 2870584d99115995006c9e97138072b790066428.

Part I and II are candidate-complete, not fully kernel-certified. Part III, necessity, final equivalence and grid/support strengthening remain open formalization tasks. Do not trigger CI on this archival branch.
