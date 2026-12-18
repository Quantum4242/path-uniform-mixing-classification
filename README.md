# Arithmetic Classification of Uniform Average Mixing on Open Quantum Spin Chains

**PathUAM · CP528 revised manuscript · 18 December 2026**

[中文说明](README.zh-CN.md) · [Current manuscript](publication/PathUAM-CP528-main-en.pdf) · [v1.0.1 release snapshot](https://github.com/Quantum4242/path-uniform-mixing-classification/releases/tag/v1.0.1)

## Read and reproduce

| Publication | File |
|---|---|
| English paper | [PDF (5 pages, illustrated)](publication/PathUAM-CP528-main-en.pdf) |
| Chinese paper | [PDF (7 pages, illustrated)](publication/PathUAM-CP528-main-zh.pdf) |
| Full mathematical supplement | [PDF (25 pages)](publication/PathUAM-CP524-supplement.pdf) · [Text](publication/supplement.md) |
| Frozen Lean 4 source and scripts | [Source ZIP](https://github.com/Quantum4242/path-uniform-mixing-classification/releases/download/v1.0.1/PathUAM-CP514-source-release-candidate.zip) |
| Complete research package | [Download ZIP](publication/PathUAM-CP528-bilingual-research-release.zip?raw=true) |
| Figure sources | [Vector PDFs and plotting script](publication/figures) |
| Reproducibility and integrity | [Guide](publication/REPRODUCIBILITY.md) · [SHA-256 manifest](publication/SHA256SUMS) |

Three original figures illustrate the exact three-site protocol, the complete arithmetic period, and the positive certificate margins and grid-existence argument. CP528 revises the scientific narrative, attribution, proof exposition and physical interpretation of both manuscripts, retaining the refined vector figures of CP527. The AI assistance statement explicitly names OpenAI GPT-6.2. The tagged v1.0.1 snapshot and frozen proof/code remain unchanged.

## Result

For the unweighted path $P_N$ with $N=q-1\ge 2$, a common readout-time probability measure producing exact uniform average mixing exists if and only if

$$15\nmid q,\qquad 21\nmid q,\qquad (6\nmid q\ \text{or}\ q=6).$$

The same distribution must work for all initial sites. For every admissible length, every real origin, and every nonzero real algebraic step in normalized time, an exactly uniform average can be realized on the prescribed one-sided time grid, with support at most $\lfloor N^2/4\rfloor+1$.

The main contribution is the all-length sufficiency proof using positive Fourier densities and exact short-relation bounds on cyclotomic phase groups, together with the prescribed-grid existence theorem. The paper credits the known spectral obstructions of Kang and the finite exact certificates of Viren. No priority claim is made for overlapping results.

## Verification status

- Historical production certification: **1,209/1,209 modules**, **9,957/9,957 module audit targets**, **9,984/9,984 aggregate-root audit targets** (Lean 4.36.0; pinned dependencies).
- Independent statement and permitted-axiom gates passed for three core endpoints. Complete enhanced independent kernel replay and third-party fresh-project replay remain incomplete. The full dependency-source rebuild is not established.
- Seven internal manuscript review rounds are complete. The paper is AI-assisted research, not a peer-reviewed journal publication. The PDF is locally typeset in a PRL-style layout, not a verified native REVTeX journal output.

All original code and recorded certification evidence remain frozen. The source ZIP is byte-identical to CP514 (SHA-256 `bd4e7c29a4188344fd1ab21c2431b726f638cf04e55b3901b1ce80b2f959ad11`). See the reproducibility guide for the exact verification procedure and boundaries.

**Licenses:** original code MIT (Quantum4242); original manuscript and documentation CC BY 4.0; Mathlib compatibility backports Apache-2.0 with preserved attribution. No personal identifying author information is included.
