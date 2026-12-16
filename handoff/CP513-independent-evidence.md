# CP513 独立认证实际证据永久补充归档
2026-12-16（北京时间）。仅恢复已存在证据，不重新编译、重新导出、重放Lean内核或派发新CI，不更改数学证明或扩大研究范围。

## 三件最终原始路线复现材料（均已实际持久化）
| 文件 | bytes | SHA256 | Library ID |
|---|---:|---|---|
| PathUAM-CP512-reproduction.zip | 7421227 | 2a2eb3e94859fd617aa94ac1d1d26b713d1023d6cbfcc5a1f98ceaf122fbf2d1 | libfile_79657b38547881919f8e734fdb7d7848 |
| PathUAM-CP492-certified-objects.zip | 407026438 | 54bc34995fb070f185453f8d53264b9912ea46ba5552c55ccbf543702f89b74b | libfile_2ebad6a71e2481919039c99e8ebf3da9 |
| PathUAM-CP513-independent-evidence.zip | 269708375 | 05d8fd7bcc9d41b5719d4f32a75ddf6ae15fd806e5255cc155634915cd793956 | libfile_0b4fcccc018881919f720642035347c6 |

CP513: https://chatgpt.com/library?file_id=libfile_0b4fcccc018881919f720642035347c6&account_id=personal

## CP513 实际恢复、校验和包装
1. CP498 Challenge artifact16899870513 原ZIP 20186185 bytes SHA a8cfb2880319ef79e4313b288bc834c1c0e4dc1f0b03b8c508655c98cab0cee3；内部 challenge.ndjson 124007508 bytes SHA 430e6655617d3c40073679edfce35114c580df6e5ff7583047738d7d8e639828。CP498 Solution artifact16898288748 原ZIP 249349974 bytes SHA 829b1e8b34181e885edbee2b265bd96764e80a96bfa5a6f11f3927c288e83185；内部 solution.ndjson 1605497260 bytes SHA 779e591fca694f59db952511234c76d36bf55853612e1548a1075a30559b1798。二者实际下载并流式校验外层和内层全部字节，元数据均Lean 4.36.0 commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9、lean4export/format 3.1.0。原ZIP连同原独立olean原样存入补充包。
2. 实际比较Challenge.lean与CP496Spec.lean五个独立定义的完整源码前缀字节一致，三项theorem头部文本完全一致，CP496Solution的真实证明桥调用冻结PathUAM原定理；两份Solution源码不含sorry或Challenge import。Challenge三处sorry是独立题面占位，不是生产证明。原bridge.log三项均仅propext/Classical.choice/Quot.sound。
3. CP498 compare真实日志：内层SHA通过，进入“Running Lean paranoid kernel on solution”，终止真实exit143。重新读取固定官方src/lake/Lake/CLI/Check.lean Git blob 8ec393aabb3d106da38db76c31b8f179fb6eac80（含原LICENSE），verifyMatch依次verifyCompare（compareAt/checkAxioms）及runKernels，因此同一输入已通过严格题面/依赖比较和公理门禁；未通过完整内核验收。实际成功的是Challenge job152663088738和Solution job152663088194，compare job152666896736仍failure。不可把日志中echo的EXIT 0命令当真实退出码。
4. 实际取得CP498/CP493/CP500/CP501/CP510共13个job终末记录，12份完整API解码日志；con-leche job152703078366日志仍404 BlobNotFound，保留错误收据，原因未知。生产CP492及历史CP505 job终末success亦保存。CP493 fresh cancelled，CP500六checker无完整success，CP501两retry failure；CP510普通轻模块成功、重样本超时。
5. 恢复六份原始小ZIP，实际逐份SHA及ZIP校验：CP495前期比较失败（artifact16897421339，SHA49733bd59a00fa4c1a164e326a45a6e315d155f42bb908c690c97bc78eb2c49c）；CP493 artifact16928833025；CP500 Lean4Lean16935449791、Lean default16937698555；CP510轻16952383257、重16954145517。各固定digest、job API记录、可获得原始日志全存包中。保留前期CP506源码语义对账原记录、CP509静态图分析报告及原脚本，未重跑静态全量扫描（原outParam显式根遗漏边界继续保留）。
6. 原CP498/500/501 workflow从各固定提交恢复并验证精确Git blob。CP513新增离线verify_evidence.py与双语README、原比较配置、原题面/证明桥便利副本；逐项校验、ZIP打包后独立解压再次执行通过。配套CP512/CP492原ZIP哈希也实际通过，未修改其任何字节。
7. 上传CP513 ZIP成功，Library返回269708375 bytes。零新CI、零重复编译、零内核新任务、零原证明修改。

## 发布边界和后续
CP511生产正式结项口径保持：1209模块及根模块、9957/9984审计目标、原8552/8579投影。增强独立全环境与完整paranoid仍未完成，不得冒称通过。CP506非历史全部elaborated-type数学等价；CP513实体复现包尚未经过第三方新机器全套执行。源码包可独立取得及执行既定固定版本复现入口，独立导出可直接复用进行官方比较器检查，但全量过程昂贵，禁止自动触发。
三件归档已永久保存于个人存储；尚非公开发表。正式发表前需做一次聚焦的公开发布核对（源码许可证、第三方可访问性、日志隐私、固定源码归档与论文定理对应及明确验收边界），再进入论文写作和既定七轮审查。无需继续重复归档、轮询旧CI或调高整体认证成本。化简保持冻结。
