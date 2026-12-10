# Lean baseline cloud verification

This branch reproduces the frozen 2026-11-30 checkpoint at commit
`8a4655f9431466fe20f8055d4aced31b670e9676` before any new mathematical changes.

The historical Windows evidence and all 35 Lean modules remain unchanged.
The workflow verifies the 41 source/configuration hashes, uses Lean 4.36.0
and the committed Mathlib revision, and builds the project in a fresh local
kernel directory via the original verifier. The expected named audit inventory
is 156 module-level declarations and 183 aggregate declarations. Only
`propext`, `Classical.choice`, and `Quot.sound` are permitted. New logs are
uploaded separately from the historical archive.

This workflow is a reproduction attempt; a successful Linux run has not yet
been claimed. It does not prove the general arithmetic classification, nor
does it certify the later q=25 work absent from this checkpoint.

Future mathematical batches should be prepared and reviewed together, with
one CI run per coherent batch. Do not promote a failed build to verified
status or overwrite the original evidence.
