# CP516 论文重写与换对话交接（2026-12-16）

## 0. 第一优先级：冻结
CP514 source-release candidate SHA256 bd4e7c29a4188344fd1ab21c2431b726f638cf04e55b3901b1ce80b2f959ad11。生产固定 d83c8435a7839d1ba4b1c9518fbd1c88c9a72ce4；原始 1209/1209 模块、9957/9957 模块审计目标、9984/9984 根目标。CP359 projection 8552/8579。CP498 independent statement compare/standard axiom gate passed；增强 paranoid 独立内核重放和第三方全新源重放未完成。CP512、CP492、CP513、CP514 所有 Library 归档保护，不重新编译、不提交 CI、不扩题、不做代码化简。正式版本需论文与可独立复现的源码/证据包一起交付，不把增强独立认证未完成说成已完成。许可证 MIT / CC BY 4.0；原创代码署名 Quantum4242，三份第三方 Mathlib backports 保留 Apache-2.0；论文作者待用户确认。

## 1. 本轮实际成果（两份稿件已提交并逐字回读）
- [paper/cp516/main.tex](../paper/cp516/main.tex) — 19061 chars，约 2357 个空白分隔词/TeX 标记，PRL/REVTeX 4.2 风格独立英文主文。commit 7420f7c7095ee38536d3676455e61538f4b03ebf；blob 8357bbf5626b769f69df6e5affe47995ddf7be42。
- [paper/cp516/supplement.md](../paper/cp516/supplement.md) — 68528 chars，S1–S6 完整补充数学证明。commit ef3b29f5be4c84015a494d3fd1f1702b47353883；blob 9cc9a606da379b5758485228dec22b6350663bb0。
- 历史 paper/paper-en.tex、paper/detailed-proof.md 原样保护，实际回读 blob a1893e3c2421df7495e6a7af3b469972a1d076b0、e0a53881228e7020f1a091776d640c5d297451e4。补充稿三分支的数学正文原样保留，仅重排标题/总述/前后证明及证据边界，全部 38 行 Markdown 表格记录保留。没有把这一步误说成独立逐式复审。
- 主文静态检查：9 个参考条目，未发现缺失引用或标签，TeX 环境匹配、花括号计数平衡。没有编译 LaTeX 或 Lean；尚无新 PDF、未做排版检查。尚未执行七轮审查。手稿仍是工作稿，不能提交期刊或当作已经同行评审。
- 新稿由物理操作与精确定理开始：固定均匀路径 Hamiltonian，只随机化一次共用读出时刻；Kang 已知必要性 -> 相位正性 -> 三分支、有限例外 -> 相对内点和实际网格 -> 证据边界。旧稿中的 1/100 uniform Haar floor、conditional timing-noise 不在 CP514 独立匹配核心定理中，本稿不声称它们成立，原文保留不动。

## 2. Kang 原文访问已解决；同期 Viren 引用
通过 arXiv 版本页的 View PDF 入口回收 Kang v1 原文（16 页、2117 编号提取行；历史本轮已补齐全体编号行，公式抽取不等价于逐式校验）。https://arxiv.org/abs/2609.14463v1  / https://arxiv.org/pdf/2609.14463v1 。S13（PDF P8 提取 L1176–1204）强制余弦矩；S16 相反奇偶碰撞否定；S18（P9 L1354–1358）当且仅当 6|q 且 q>=12、15|q、21|q 的**并集**；S22/S23（P11–12）、S24（P12 L1724–1787）已知 prime/twice-prime/power-of-two 的正向及相对内点。q=3 直接 Haar；q=6 已知。S24 已含有限支撑，不可称我们首创有限时间律；我们的全尺度正向及任意指定代数网格才是区别。
Viren: https://arxiv.org/abs/2612.12347v2 ，v1 8 Dec、v2 10 Dec 2026；全文14页。Theorem 1.1 q=9 十七个有理采样时刻；Theorem 1.2 其余16个准确证书；Corollary1.3 N<=63 全分类；Conjecture1.5 任意 q 的无碰撞充要。准确承认全部有限案例的贡献，不能把数值搜索当全部成果；不主张重合有限情况的优先权；不称其已经正式同行评审。CP515 的 11 篇顶刊全文研读与 3 篇直接相关全文笔记仍在 handoff/CP515-literature-and-manuscript-plan.md，已补查 Kang。

## 3. 七轮稿件审查：0/7，严格按实际问题纠正
1. 文献、查新与原创贡献归属；核对主文和补充的 Kang S6/S9/S13/S16/S18/S21–24 以及 Viren 定理号、版本、期刊文献 DOI、无优先权夸张。
2. 模型/语义与三 Lean 端点；同一时间律、实 t0、非零实代数 δ、非负权重、q=N+1、支撑计数。
3. 谱约化与反向障碍：逐式核验镜面奇偶、D0、目标矩、碰撞。
4. 全尺度正向：完整三分支和 finite cases；关系格、短关系 inventory、严格正性、q=9/33/39、十三个偶模数及26个 parity groups；逐段校对所有系数和表，尤其检查旧数学文本是否准确对应已认证 Lean 声明，不改冻结代码。
5. 实际网格证明：稠密性、非负迭代、相对内点、非闭包、Carathéodory、支撑数量，不许额外推出最大时间。
6. 复现与证据：三项命题映射、许可公理、实际已通过与未完成独立验证、CP514/CP513 release candidate 与许可证；不编译。
7. 叙事、语言、图表与期刊格式、Math supplement TeX 排版；确保全文可读、完成审查对账，作者确认后再计划发布。只有用户同意再做 PDF 排版（与代码重编严格区分），不得启动 Lean 编译。
下轮 CP517 优先第一、第二轮审查（必须读取新稿；记录具体问题与修订），随后依次核验。不要重复 CP515 全文研读、CP516 英文草稿，不扩展研究问题，不写虚假优先权。稿件最新候选暂不公开正式 release，保留旧文本、源与证据。

## 4. 交接提示
新对话首先读取该记录、最新 LATEST.zh-CN.md、新主文和补充稿、CP515 文献整理及 CP514 对应表；使用 GitHub handoff/pathuam-latest。每轮实际审查、明确证据、保留七轮状态。仅提交有实质进展的论文文档，禁止触发 CI/重编；保护所有 1209 模块和证据。按主任务树、七轮审查、实际归档、剩余工作汇报，并给出继续指令。
