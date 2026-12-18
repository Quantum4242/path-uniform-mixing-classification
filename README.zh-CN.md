# 开放量子自旋链上均匀平均混合的算术分类

**PathUAM · CP528 论文叙事修订版 · 2026 年 12 月 18 日**

[English](README.md) · [当前最新版论文](publication/PathUAM-CP528-main-zh.pdf) · [v1.0.1 发行快照](https://github.com/Quantum4242/path-uniform-mixing-classification/releases/tag/v1.0.1)

## 论文与复现资料

| 内容 | 文件 |
|---|---|
| 英文论文 | [PDF（5 页，含图）](publication/PathUAM-CP528-main-en.pdf) |
| 中文论文 | [PDF（7 页，含图）](publication/PathUAM-CP528-main-zh.pdf) |
| 完整数学补充证明 | [PDF（25 页）](publication/PathUAM-CP524-supplement.pdf) · [文本](publication/supplement.md) |
| 冻结 Lean 4 源码及复现脚本 | [源码 ZIP](https://github.com/Quantum4242/path-uniform-mixing-classification/releases/download/v1.0.1/PathUAM-CP514-source-release-candidate.zip) |
| 论文与代码完整联合包 | [下载 ZIP](publication/PathUAM-CP528-bilingual-research-release.zip?raw=true) |
| 图件源码 | [矢量图及绘图脚本](publication/figures) |
| 复现规范和完整性校验 | [说明](publication/REPRODUCIBILITY.md) · [SHA-256 清单](publication/SHA256SUMS) |

三张原创图件分别解释三格点精确读出、完整算术分类周期、正性证书裕量及网格存在性证明。CP528 修订中英文论文的科学叙事、原创贡献定位、证明衔接与物理解释，保留 CP527 精修矢量图件，并在 AI 协助声明中明确列入 OpenAI GPT-6.2；v1.0.1 发行快照及冻结证明、代码保持不变。

## 核心结果

对无权路径 $P_N$，其中 $N=q-1\ge 2$，存在一个适用于所有初始格点的读出时间概率律，实现精确均匀平均混合，当且仅当

$$15\nmid q,\qquad 21\nmid q,\qquad (6\nmid q\ \text{或}\ q=6).$$

对每个允许链长、任意实数起点与非零实代数步长（归一化时间），在指定单侧网格上可精确实现该平均，支持点数不超过 $\lfloor N^2/4\rfloor+1$。

本文新增贡献为任意允许链长下的统一正向证明及指定网格存在性定理。已有谱障碍归属 Kang，同期有限精确证书归属 Viren；不对重叠成果主张优先权。

## 实际验收边界

- 历史生产认证：1209/1209 模块、9957/9957 模块审计目标、9984/9984 聚合根审计目标通过（Lean 4.36.0，依赖固定）。
- 三个核心端点的独立命题比对及允许公理检查通过；完整增强独立内核复验、第三方全新项目源码重放未完成，从源码重建全部依赖未建立。
- 七轮内部论文审查完成。本文为 AI 协助研究，尚未经期刊同行评审；英文 PDF 为本地 PRL 风格排版，原生 REVTeX 版式未验收。

原始源码及历史认证证据全部冻结，源码 ZIP 与 CP514 字节完全一致。许可：原创代码 MIT（Quantum4242），原创论文与文档 CC BY 4.0，Mathlib 兼容性回移 Apache-2.0 并保留原署名。未增加个人身份信息。
