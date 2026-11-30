# Partial Lean formalization — 2026-11-30

This supplement records an intermediate machine-checked checkpoint for *Uniform Average Mixing on Path Graphs*. It does not certify the full arithmetic classification or all the auxiliary claims of the manuscript.

## Verified scope

- General path adjacency-matrix sine spectral decomposition and a sufficient spectral-moment criterion for uniform average mixing.
- Haar character integrals on the actual phase group, finite quadrature, and exact finite real-time probability laws.
- Selected cyclotomic, support-budget and short-relation lemmas; exact rational recurrences for the odd-modulus Fourier construction.
- Unconditional physical uniform average mixing for P₂, P₄ and P₆, via `PathUAM.Walk.uniform_two_sites` and `PathUAM.OddSpectrum.five_seven_uniform`. These instances are validation milestones, not claims of new existence results.

For odd moduli not divisible by 3, `PathUAM.OddSpectrum.uniform_of_trial_budget` proves a sufficient criterion conditional on the stated Fourier budget inequality. The general budget inequalities, the remaining short-relation classification, the necessity direction and the complete arithmetic classification have not yet been fully formalized. The computed budgets for q = 25 and 35 are not yet certified by Lean. The manuscript's stronger grid and support-size assertions are not certified by this checkpoint.

## Verification evidence

The supplied original Windows build logs report a clean **project** build using an existing pinned Mathlib cache, with Lean 4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`):

- 35/35 modules passed; 156 module-level audit targets passed.
- 183 named declarations audited through the aggregate entry point (including 27 additional targets).
- Only subsets of `propext`, `Classical.choice`, `Quot.sound` appear in the named axiom reports.
- Source SHA-256 hashes match all 35 module logs and the aggregate log.

See `audit/session/spectrum-clean.log`, `audit/aggregate.log` and the individual module logs. This supplement preserves the verified source files and selected original logs without editing them. It omits historical failed candidates, scratch files and unverified computation artifacts. No independent rebuild of Mathlib from source or Linux/remote CI validation is claimed. The hash and log checks are not a fresh Lean execution.

## Reproduction

Use the pinned `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`. In a compatible Windows environment with the pinned Mathlib cache, from this folder run:

```powershell
powershell -NoProfile -ExecutionPolicy Bypass -File .\verify.ps1 -Lean "C:\path\to\lean.exe" -MathlibRoot "C:\path\to\mathlib"
```

Substitute your actual paths. The original verifier creates a fresh project compilation directory and writes the audit logs. `PathUAM.lean` is the aggregate import and audit entry point. `SHA256SUMS` records the files supplied in this supplement, excluding itself.

The original problem and prior results are credited in the main manuscript, including Baptista–Coutinho–Marques and Kang; the cyclotomic methods build on Conway–Jones and Lenstra.

## 中文说明

本文件夹是截至 2026-11-30 的阶段性 Lean 形式化补充材料，不代表完整算术分类已经通过内核验证。归档记录显示：35 个模块干净构建通过，模块级审计 156 项，统一入口审计 183 项，仅使用允许的标准公理。已完成一般路径图谱分解、充分性谱矩归约、有限真实时间概率律，并验证了 P₂、P₄、P₆ 的实际均匀平均混合。一般模数的高阶关系及 Fourier 预算、必要性与最终双向分类仍待完整形式化。原论文保持不变。本次保留正式源码与成功验证日志，未包含历史失败候选及未认证数值计算。构建证据来自固定 Mathlib 缓存上的 Windows 验证，未声称已完成独立跨平台复现。
