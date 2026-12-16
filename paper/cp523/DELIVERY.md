# PathUAM – CP523 joint delivery candidate (16 December 2026)

Seven internal manuscript review rounds are complete. This is a **staged, author-anonymous review candidate**, not a submitted or published article, not an immutable public code release, and not a claim of peer review. The final author/affiliation, acknowledgements, AI-assistance wording, journal choice, and public deposition require the maintainer's confirmation.

## Contents

- **main.tex**: authoritative English REVTeX 4.2 source (PRL/PRX-style long manuscript pending venue selection).
- **supplement.md**: complete six-section mathematical supplement, seven arithmetic/statement tables, shared bibliography, and exact archival readouts. Some detailed equations retain literal linearized mathematical notation to preserve the exact original proof.
- **PathUAM-CP523-main-review.pdf** (4 pages) and **PathUAM-CP523-supplement-review.pdf** (25 pages): local typeset review copies using an article-class two-column main layout and single-column supplement. The environment did not supply revtex4-2.cls; neither PDF claims native APS typesetting or a formal PRL length verdict. Both PDFs were rendered locally with XeLaTeX, checked for unresolved references, missing glyphs, overfull boxes, page count, out-of-page text and blank author metadata; every page was reviewed in montage, with detailed spot checks of equation and arithmetic-table pages. No manuscript was sent to an online typesetting service.
- **main-review.tex**, **supplement-review.tex**: derived TeX for the above PDFs, not replacements for the canonical manuscript sources.
- **REPRODUCIBILITY.md**: precise verifier, toolchain, dependency, evidence, and acceptance boundaries; CP514's internal README and THEOREM-MAP.md predate this manuscript, so consult S6 and this guide for the current paper.
- **code/PathUAM-CP514-source-release-candidate.zip**: exact original 3,128,447-byte archive, SHA-256 bd4e7c29a4188344fd1ab21c2431b726f638cf04e55b3901b1ce80b2f959ad11. No original proof or certification artifact was edited, rebuilt, simplified, or inserted into the ZIP.

## Verify package identity

Extract the joint ZIP and verify SHA256SUMS with GNU sha256sum (from the extracted root). The nested source ZIP is stored byte-for-byte, not repacked. Each file in the joined package is covered by the checksum manifest, except the manifest itself. See REPRODUCIBILITY.md for the documented future independent run, not executed in CP523. Retained CP492/CP512/CP513 evidence packages are separate and unchanged; no private storage identifiers, raw runner logs, or old compiled objects are included here.

The production certification includes 1209/1209 modules, 9957/9957 module audit targets and 9984/9984 aggregate-root targets, with original CP359 projection 8552/8579. The CP498 comparison and permitted-axiom gates passed; the paranoid kernel was interrupted. Full enhanced independent kernel replay, third-party clean-project-source replay and a from-source rebuild of all dependencies remain incomplete. Checksum validation and PDF typesetting do not establish new Lean verdicts.

Original code: MIT (Quantum4242); original documentation and manuscript: CC BY 4.0; third-party backports: Apache-2.0 with attribution/NOTICE in the nested candidate. The anonymous metadata in the staged review files is intentional; do not publish author information or formal release identifiers without confirmation. The paper's exact title was tightened to specify open chains; the theorem scope is unchanged.
