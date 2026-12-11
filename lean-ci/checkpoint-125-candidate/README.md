# PathUAM checkpoint-125 candidate overlay

This folder contains the ten base64 text chunks used by the `formalization/lean-baseline` workflow to reconstruct the checkpoint-125 candidate overlay.

The workflow concatenates the chunks, verifies the compressed archive SHA256, extracts the overlay, checks its internal SHA256 manifest, restores the 39 checkpoint-109 modules, and applies the 15 modules numbered 110--124. It regenerates the root imports and audit inventory from source, then runs a fresh Lean 4.36.0 build and named-axiom audit.

Candidate status only: nothing in this overlay is kernel-certified until the checkpoint-125 Actions run completes successfully.
