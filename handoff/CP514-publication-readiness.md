# CP514 最终发布前集中核查与原创代码发布候选包

2026-12-16（北京时间）。原始生产代码阶段结项，CP514只做只读静态核查、授权确认及新建外层发布候选包，未修改原证明、未编译、未运行独立内核、未触发CI、未公开发表或提交论文。

## 1. 原始成果冻结和可复现候选包

实际回查三个历史ZIP SHA256全部与CP512/513冻结记录一致：
- CP512 source ZIP: 2a2eb3e94859fd617aa94ac1d1d26b713d1023d6cbfcc5a1f98ceaf122fbf2d1。
- CP492 objects ZIP: 54bc34995fb070f185453f8d53264b9912ea46ba5552c55ccbf543702f89b74b。
- CP513 independent evidence ZIP: 05d8fd7bcc9d41b5719d4f32a75ddf6ae15fd806e5255cc155634915cd793956。

新增外层候选包 PathUAM-CP514-source-release-candidate.zip，3128447 bytes，SHA256 bd4e7c29a4188344fd1ab21c2431b726f638cf04e55b3901b1ce80b2f959ad11，实际个人持久化成功。为避免在公开GitHub仓库写入新的个人存储ID，本公开交接只记录文件名及哈希，用户私有保存回执单独提供。候选包project/逐字节复用CP512最终原始源1223条固定清单，1209个模块和根、固定Lean4.36.0+Mathlib manifest、实际认证器及原账本检查器；外层添加MIT原代码授权、第三方许可及diff、cp498 specification/bridge、原生产账本及三主定理raw审计、THEOREM-MAP.md、双语README与verify_candidate.py。原生产ledger SHA 0fbc1fddf13f66562b5afead6e4a57b5ea1ccd5f299a25c66cf085ba10c5a5a9。实际ZIP独立解压运行离线检查，原8552/8579完整投影、1209模块、9957/9984目标、三主定理公理记录、许可Git blob全部通过；bash -n通过。无Lean运行。

实际仓库可见性为public，main仍是旧候选论文/算术验证说明，根/LICENSE、LICENSE.md、LICENSE.txt、LICENSE.rst、COPYING均未找到，只有LICENSE.code.proposed。生产commit d83c8435a7839d1ba4b1c9518fbd1c88c9a72ce4 的根PathUAM/PathClassification.lean等最终装配路径未找到，所以不能把该commit的普通checkout冒称为完整复现包。CP514候选包提供真正单独可用的装配源码，发布时需要独立公开不可变的发布资产、链接和同步main状态。当前未发布新包或改main。

## 2. 许可证实际对账及维护者确认

维护者本轮明确确认拥有原创材料授权权利并沿用MIT（原创代码）/CC BY 4.0（原创论文文档）分许可方案，版权署名Quantum4242，论文作者署名另行确认。候选包明确区分原创与第三方，已加MIT文本、CC BY 4.0 legalcode链接和授权范围说明。此决定不授权擅自发布论文或给第三方重新许可。

实际读取9个Lake依赖固定commit及Lean固定commit的LICENSE文本/ Git blob；8个Lake包为Apache-2.0（含mathlib），Cli为MIT；Lean为Apache-2.0，全部具体版本及原许可证已存候选包。三个项目内回移的Mathlib文件保留Yuyang Zhao版权Apache-2.0：PathLindemannAlgebraicPart.lean、PathLindemannAnalyticalPart.lean、PathLindemannBasic.lean。固定上游mathlib4 52aa05ef6593d24ba15f7b297b0d20ca83bafcc4 原文件及LICENSE实际读取，LICENSE Git blob 8dada3edaf50dbc082c9a125058f25def75e625a，三个源Git blob ea763a05b35911dac85c1184f69f84c0a985f7cc、00fb9ac717fa56ef5cd2b04652294e188a245d8c、3e8c4a9bd27626bfe4d90e9805132b4dcb9e13fd。上游根NOTICE查询404。实际逐行diff表明旧源码头所称仅包装调整不完全准确：AlgebraicPart还含两处兼容证明脚本调整，Basic有一处兼容lemma调用调整，AnalyticalPart仅包装/文档/审计命令。未发现三文件定理陈述更改。新外层NOTICE与完整diff准确补充，原源码完全冻结。原作者和经典定理不计入本研究原创贡献。候选包无第三方依赖安装或大型导出；完整二进制证据继续私存，公开分发前需另行审核随附依赖/导出的授权与通知。

## 3. 数学定理对应与范围

读取main历史英文paper/paper-en.tex（blob a1893e3c2421df7495e6a7af3b469972a1d076b0）thm:main、中文稿及detailed-proof，核对最终PathClassification.lean SHA 5dc0c1e7365bf9ed9b3d3ec3ff3fd997dc0f46a56e7cff19e96d2e2228dcb710、Walk、GridPathReadout、Admissible、supportBound，以及CP498独立三项Spec与桥：
- UAM q=N+1≥3 iff ¬15∣q ∧ ¬21∣q ∧ (¬6∣q ∨ q=6)：PathUAM.Classification.uniform_average_mixing_iff ↔ CP494Statement.classification。
- 任意允许q、t0≥0及正代数步长δ有限网格支持，奇q m²+1、偶q m(m+1)+1：PathUAM.Classification.grid_sufficient ↔ CP494Statement.manuscript_grid（Lean允许任意实t0与非零代数δ，更强域；物理非负时刻保留原论文条件）。
- 网格有界支撑存在的充要分类：PathUAM.Classification.grid_classification ↔ CP494Statement.grid_classification。
三声明均实际在CP492 module/root ledger与原公理输出中确认，仅propext/Classical.choice/Quot.sound。UniformAverageMixing定义是真实路径邻接矩阵exp(itA)的平均跃迁概率，对所有初末位置共用一个概率测度；网格索引非负整数且权重非负和为1、支持长度不超过B。不声称最大等待时间的定量界。
旧论文thm:floor（统一Haar下界1/100、条件于inventory）、cor:noise（已知独立时序噪声条件补偿、σ≤1/(25√N)）及历史定量附加结论不属于本次三项核心独立Spec，不能自动宣称完整形式化。论文重写中区分条件附加题与核心已认证结论，可保留有条件的独立论证或删出主文，不扩大形式化。Kang必要性和已知特殊正例等按原稿归属，正式文献原创性审核留论文阶段。

## 4. 隐私与验收边界

静态筛查CP512/CP513可读文本未发现常见凭证样式、签名URL或邮箱样式；历史运行日志含runner绝对路径。新候选包无原始运行日志、无项目已编译olean、无独立大型导出、无私有库ID；同样启发式扫描未命中上述凭据/签名URL/邮箱/runner路径/私有库ID（非绝对安全证明）。候选包保留真实定义、原认证账本与少量必要审计文本。原三件完整证据包保持冻结、私存。
增强独立内核验收未完成，第三方空环境整套源码复现未实际通过；CP498严格比较和三公理门成功后进入首个paranoid内核中断exit143，CP493/CP500/501终末未通过，CP510轻样本成功重样本超时。CP506非历史全部elaborated-type逐项等价。CP514只是发布候选与离线静态核对，不能把它作为新的Lean结果。

## 5. 进入论文阶段

CP514集中发布前核查完成，原代码阶段结束，候选源码包可随最终论文发布。后续不再重复归档或编译。论文阶段按用户既有要求实际研读至少10篇相关顶刊原文（确保题目、方法、贡献、准确引文；不是凑数量），重写PRL/PRX式稿件，明确核心三个已认证结论、在先工作及证据边界，按既定七轮审查。论文正式授权署名、公开不可变资产链接及同步旧main README/授权/citation应在最终发布阶段确认。未在CP514开始论文撰写、文献研读或公开发布。
