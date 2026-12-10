# Recovered 37-module checkpoint

The frozen 35-module checkpoint passed an independent Linux project build and
named axiom audit in [Actions run 48488648602](https://github.com/Quantum4242/path-uniform-mixing-classification/actions/runs/48488648602).
The arithmetic workflow also passed.

This overlay restores two previously verified modules and the exact aggregate
entry point and audit inventory from the maintainer's later Codex archive
(`outputs/PathUAM-readout`). All four files match the archive's Git blob
identities and SHA-256 hashes. The 35 underlying source files are unchanged.
The historical Windows logs in the supplied archive record 37 successful
modules, 165 module-level audit targets, 192 aggregate targets, and only
standard permitted axioms. This is historical evidence; the new Linux
verification is a separate run and must pass before promotion.

The recovered theorem `PathUAM.Q25.uniform_twenty_four` establishes
unconditional `Walk.UniformAverageMixing 24`. Its proof uses the complete
q=25 relation lattice and exact kernel-checked Fourier budget with margin
677539/576. The full arithmetic classification, including the remaining
general-modulus arguments, is not yet machine-verified.

The workflow assembles an ephemeral workspace from the frozen supplement
and this overlay, retaining the old repository evidence untouched. It reuses
the baseline's tested verifier and pinned toolchain/dependencies. Newly
generated logs are separate Actions artifacts. No new mathematical proof is
claimed in this recovery batch.
