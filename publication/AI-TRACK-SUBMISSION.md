# Proposed AI Track submission metadata

Preferred venue: alphaXiv AI Track (consistent with the project's earlier AI-assisted publication workflow). This is a prepared preprint, not a live platform submission or a peer-reviewed result. The integrated PDF contains the revised English manuscript and all 25 unchanged supplement pages. The main paper's references 1–10 match the supplement; references 11–17 document the public candidate and later related work.

## Title

Arithmetic Classification of Uniform Average Mixing on Open Quantum Spin Chains

## Abstract

Can readout-time randomization alone yield exact uniform output probabilities in a fixed quantum chain? For a uniform open spin chain of N = q − 1 ≥ 2 sites in the single-excitation sector, we establish that one common time law yielding exact uniform average mixing exists if and only if neither 15 nor 21 divides q and q is not a multiple of 6 above 6. The sufficiency proof constructs full-support phase laws by controlling Fourier corrections induced by cyclotomic spectral relations. On every admitted chain, exact uniformity is attainable on any normalized-time grid t₀ + δℤ≥0 with real t₀ and nonzero real algebraic δ, using at most ⌊N²/4⌋ + 1 atoms. The mathematical supplement and Lean formalization accompany the result.

## Proposed metadata

- Primary subject: quantum physics (quant-ph); secondary: combinatorics (math.CO), mathematical physics (math-ph), if available.
- URL slug suggestion: path-uniform-average-mixing-classification.
- Manuscript license: CC BY 4.0; original Lean code: MIT; third-party backports: Apache-2.0.
- Code and proof: https://github.com/Quantum4242/path-uniform-mixing-classification
- Author metadata: no byline or personal identity in the PDF. Confirm the actual authorized author/byline selection before uploading; do not invent names or attribute authorship to a model.
- AI use: AI tools, including OpenAI GPT-6.2, assisted mathematical exploration, Lean formalization, literature review, and manuscript drafting and editing. Verification outcomes and limitations are reported separately.
- Suggested structured disclosure for author review: idea — mixed (human-directed project and AI exploration); literature — AI-assisted; computational/formalization work — AI-assisted; analysis — AI-assisted; writing — AI-assisted. Confirm the venue's exact stage choices (AI, mixed, human) and all relevant models/harnesses from the actual workflow. GPT-6.2 is explicitly identified; this is not a complete historical record of every model used. Do not invent unknown model identities or imply that all work was performed by this model.
- Evidence: recorded production Lean 4.36.0 certification of 1,209 modules and 9,957 module / 9,984 overlapping aggregate targets; the complete enhanced independent kernel replay and third-party clean-project-source replay remain incomplete. No new Lean checks are claimed in this editorial release.
- Submission PDF: PathUAM-CP529-AI-Track-preprint.pdf (31 pages; 6 main + 25 supplement).

Platform policy: https://www.alphaxiv.org/docs/submission-policy
Platform publication metadata documentation: https://www.alphaxiv.org/docs/mcp

Publication on the AI Track requires accurate author and AI-use metadata and does not establish mathematical peer review. Confirm the author choices and the absence of a duplicate preprint before actual submission.
