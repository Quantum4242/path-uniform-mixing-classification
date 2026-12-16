# PathUAM CP524 — bilingual research edition (2026-12-16)

Seven internal reviews completed at CP523. CP524 adds the complete Chinese companion manuscript and anonymous English final research edition. This is a research release, not a journal acceptance, peer-reviewed publication, or new independent Lean verdict. The exact CP514 source-release candidate is retained without alteration.

## Contents
- main.tex: canonical English PRL-style REVTeX 4.2 source.
- main-zh.tex: corresponding Chinese manuscript, one-column XeLaTeX source. All 17 display environments and all ten bibliography entries match the English source exactly. The 9 main sections cover the same claims, scope and evidence. 
- PathUAM-CP524-main-en.pdf (4 pages), PathUAM-CP524-main-zh.pdf (6 pages): locally rendered manuscripts.
- supplement.md and PathUAM-CP524-supplement.pdf (25 pages): common complete English mathematical proof (S1--S6). The mathematical body S1--S5 is byte-identical to CP523. Seven tables, detailed arithmetic inventories and historical certification boundaries remain included. Some detailed formulas retain the original linearized notation. The supplement is integral to both papers, not a separately translated Chinese proof.
- main-review.tex and supplement-review.tex: XeLaTeX typesetting sources for the corresponding English PDFs.
- REPRODUCIBILITY.md: pinned toolchain, dependency revisions, acceptance criteria, historical provenance and limitations.
- code/PathUAM-CP514-source-release-candidate.zip: exact enclosed original, 3,128,447 bytes; SHA-256 bd4e7c29a4188344fd1ab21c2431b726f638cf04e55b3901b1ce80b2f959ad11.

The PDF sources are locally typeset using XeLaTeX; the English main PDF uses a two-column article-class approximation. Native REVTeX 4.2 was unavailable, so native APS appearance and final venue length compliance remain unverified. For native typesetting, use an established local REVTeX 4.2 installation and latexmk -pdf on main.tex. No online typesetting, external submission or personal author information is included. The Chinese and English abstracts and text match in claims; the mathematical equations and reference entries are identical. All three PDF author metadata fields are empty.

## Verification and scope
Extract this joint archive and run sha256sum -c SHA256SUMS at its root. All files except the checksum manifest itself are covered. Verify the original CP514 digest above; see REPRODUCIBILITY.md for the future fresh-project procedure. Do not run that procedure merely to inspect this release. It has not been rerun in CP524. The 1209 original modules remain frozen; ordinary production recorded 9957 module and 9984 root audit targets passing. The independent specification and permitted-axiom gates passed, but the subsequent paranoid kernel was interrupted (exit 143). Full enhanced independent replay, third-party fresh project-source replay, and a from-source rebuild of all dependencies have not been established. Historical raw evidence remains private and unchanged. Neither archive checksum verification nor document rendering is a new kernel test.

Original code: MIT (Quantum4242), original manuscript and documentation: CC BY 4.0, Mathlib compatibility backports: Apache-2.0 with attribution. AI assistance is disclosed in both manuscripts. No identifying author/affiliation/contact details are added. This edition does not imply a DOI or journal submission. The published GitHub version, if available, is identified by its actual commit or release URL, not a fabricated persistent identifier.
