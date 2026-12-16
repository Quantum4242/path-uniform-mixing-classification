# CP522 第六轮独立复现与验收规范审查闭合

2026-12-16（北京时间）。本轮以 CP521 的实际归档为基线，仅静态审查，未运行打包脚本、Lean、独立内核、导出或 CI。1209 个原始生产模块及原始证据均保持冻结。

## 实际审查

- 恢复 CP514 公开候选包（3,128,447 bytes，SHA-256 bd4e7c29a4188344fd1ab21c2431b726f638cf04e55b3901b1ce80b2f959ad11）及 CP492 对象、CP512 复现、CP513 独立证据三个历史归档；四个整体哈希与既有记录相符。没有重新打包。
- CP514 ZIP 共 1255 文件、外层 1254 哈希项、内部项目 1223 哈希项全部匹配；准确覆盖清单，无重复、路径穿越、符号链接或 Lean 编译对象。CP512 外层 3665 项全部匹配。两份项目 1224 文件（含内部清单）逐字节相同，零差异。
- CP492/CP512/CP514 ledger 字节一致，SHA-256 0fbc1fddf13f66562b5afead6e4a57b5ea1ccd5f299a25c66cf085ba10c5a5a9；1214 个 ledger 源哈希全部匹配，原始投影 8552/8579、实际 9957/9984、1209/1209、根模块通过。CP492/CP512 共 1210 份 raw axiom 文件逐字节一致，静态重新读出 19941 项记录（模块 9957+根 9984，有重叠），实际目标完全匹配且没有超出三个允许公理的记录。不是新增定理数量或新内核 verdict。
- Lean 4.36.0 实际 commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9；Lake 九个固定依赖版本、11 项许可 Git blob 哈希一致。审查 setup、run_slices.py、certify.py、check_original.py、verify_candidate.py 的实际源码；Python 静态语法分析、shell 仅语法检查。没有运行上述脚本。
- 复现边界：setup 使用固定第三方依赖缓存，需要联网；项目源码重放不是全依赖源码重建。断点以 lineage、源哈希、版本、验证器及存档产物绑定；部分 slice 成功不等于完整结果。禁止旧 ledger/对象混入（run_slices 可对已有 complete ledger 短路），禁止 Python 优化关闭 assert；要求新解包、可信独立运行记录、最终 --require-complete 与 CP359 投影。
- 对照 Lean 官方 [Validating a Lean Proof](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) 对语义、编译、公理、对象重放、独立 comparator 的分层要求，明确不把任何前置关卡视为完整 paranoid verdict。
- 实际 CP513 日志再次确认 CP498 比较/允许公理阶段通过后进入首个 paranoid kernel，runner shutdown exit 143，无整体成功；CP493/500/501 未完整成功；CP510 轻模块普通 leanchecker 通过、重型模块超时。第三方完整重放及增强独立内核仍未完成。
- MIT 原创代码、CC BY 4.0 原创文稿与文档、Apache-2.0 三处兼容移植及 NOTICE 已核对。候选包针对私存引用、签名URL、凭据、runner 路径、已知姓名形式的静态筛查零命中，不保证绝对匿名。实际仓库 public，历史交接含私存引用；本轮只在最新索引遮蔽已有内部标识，不改历史 commit，不公开大型历史归档。发布前须进一步审核最终 PDF/TeX 和 Git 元数据，作者与投稿元数据待定；历史清理需要单独授权。

## 交付路线及剩余

当前英文主文 paper/cp522/main.tex、完整数学补充 paper/cp522/supplement.md、第六轮英文独立复现说明 paper/cp522/REPRODUCIBILITY.md。本轮修改仅围绕验收语义与交付，数学 S1–S5 保持不变。计划最终论文、数学补充与固定 CP514 源包、摘要证据、许可和不可变发布标识一并交付；暂无正式 release、DOI 或实际第三方重放结果。CP492、CP512、CP513 原样保留，不暴露私存链接。

原始生产 100%；七轮审查 6/7（85.7%，按已完成轮次计算）。第七轮 CP523：集中终稿叙事、全文一致性、公式引用与参考文献、排版输出及论文/代码包发布前核对；保留作者、授权和增强独立内核/第三方重放未完成的边界。冻结全部原始模块，不重编、不扩题、不化简。
