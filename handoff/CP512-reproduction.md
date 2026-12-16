# CP512 — 原始代码永久复现包

2026-12-16（北京时间）。用户要求最终发表时同时提交论文与可独立复现的完整代码包。本轮只交付原始冻结代码复现包，不启动化简、论文或新CI。

## 持久化产物（上传实际成功）
| 文件 | 字节数 | SHA-256 | Library ID |
|---|---:|---|---|
| PathUAM-CP512-reproduction.zip | 7421227 | 2a2eb3e94859fd617aa94ac1d1d26b713d1023d6cbfcc5a1f98ceaf122fbf2d1 | libfile_79657b38547881919f8e734fdb7d7848 |
| PathUAM-CP492-certified-objects.zip | 407026438 | 54bc34995fb070f185453f8d53264b9912ea46ba5552c55ccbf543702f89b74b | libfile_2ebad6a71e2481919039c99e8ebf3da9 |

源码包：https://chatgpt.com/library?file_id=libfile_79657b38547881919f8e734fdb7d7848&account_id=personal
已认证对象包：https://chatgpt.com/library?file_id=libfile_2ebad6a71e2481919039c99e8ebf3da9&account_id=personal

## 实际操作和结果
- CP433完整源码包SHA e7aecb3e7fca8b8ff61105c8205e8cd4ada5269345cda930293bb56c2f9c31ab；与CP492最终1223条清单逐项比较，仅PathEvenOriginCount.lean、PathEvenPatternCount.lean两处哈希不同，按CP492原字节恢复。最终1223个固定文件逐项核对通过，原1209 Lean模块、根模块、固定依赖和认证器不变。
- 保留CP505完整历史源码归档 SHA 7ad075eae0e1e2bf53fb3b943ea5f2606cd8f69038a191bcb30aa985f9575098。完整生产账本SHA 0fbc1fddf13f66562b5afead6e4a57b5ea1ccd5f299a25c66cf085ba10c5a5a9；根olean SHA a198b8a5e3781c75a9b66ab5803c24234c9d46b53991ea585374934c606247b9。
- 实际验证3627条稳定检查点文件哈希与根对象；唯一差异为归档最终audit/status.json，已核对其内容与已完成state、ledger全等。独立CP359检查器原始Git blob b6d7c93f910c103b8fd4e2cc2c37feae3a90a238，实际重新运行纯Python账本检查：1209模块、9957模块目标、9984根目标；原8552模块目标、8579根目标投影 passed。1210份原始raw audit逐名、公理审核通过。
- 实际从原CP492归档恢复1210个olean到独立目录，逐对象哈希均吻合。源码ZIP生成后独立解压并再次运行verify_release.py通过；脚本bash -n通过。没有执行Lean编译。
- production commit d83c8435a7839d1ba4b1c9518fbd1c88c9a72ce4 / tree 2a5dfc0bb988183b314cf7b483a2cf2301d06eca；run 49563352030/job 152608825984。Lean v4.36.0 commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9，Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842，固定lake-manifest。

## 复现入口
在源码包解压目录，Python 3.11+：`python3 verify_release.py`（离线证据核验）。
具备固定工具链与依赖时：`bash reproduce-fresh.sh setup`，再执行`bash reproduce-fresh.sh --lineage public-fresh-1 --seconds 360 --slices 1`，同lineage增量续跑；最后加`--require-complete`强制完整账本。切片不是墙钟硬时限。全新项目对象和认证结果由第三方自己产生，历史证据隔离，禁止用旧对象跳过全新构建。
可选恢复：`python3 verify_release.py --objects /path/to/PathUAM-CP492-certified-objects.zip --restore-to /path/to/new-fast-objects`。仅为原生产对象字节恢复，并非增强独立内核验证。

## 边界
本阶段新增的是可复现交付物和数据完整性证据，不是新的全新独立内核结果。CP511生产结项状态与全部冻结成果不变。CP498的Challenge/Solution匹配及许可公理门通过，增强paranoid未完成；CP493、CP500未完成；CP510重样本超时。CP506历史数学语义对账完成但非历史全量elaborated-type等价性证明。未实际在新机器完成源码整套重放，未启动CI、未重新编译、未修改定理，不把复现包制作视作增强验收通过。论文/化简继续暂缓，最终正式发表前需将论文、公开可得的固定版本源码包、复现说明与严谨的认证边界对齐；建议后续优先低成本固化CP498独立导出证据。
