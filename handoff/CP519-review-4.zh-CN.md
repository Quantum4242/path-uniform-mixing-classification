# CP519 第4轮全尺度正向论文审查：S2闭合，S3/S4推进

2026-12-16（北京时间）；基于实际 handoff/pathuam-latest head 4cacdf4158635cb06df40d1ac9f2dc870c6ab860（compare 状态 identical）。读取 CP518 主文、完整 S1–S6、审查记录和 LATEST。冻结 CP514 源 ZIP 再核 SHA256 bd4e7c29a4188344fd1ab21c2431b726f638cf04e55b3901b1ce80b2f959ad11，吻合。此次只读原源码、证据及稿件，做小规模符号/有理数代数检查、已存在表格静态统计。未执行原 checker、未重新生成有限表、未编译 Lean/TeX、未扩题、不化简、不改认证材料。CP518旧稿保留。

## 1. S2：短关系与全尺度预算审查闭合（英文数学及关键生产端点）

逐式核查：
- 最小消失块的平方自由 reduced conductor、支持数界、原始系数不拆分，纯奇素数环需成反演对。混合 conductor 列表 35,55,65,85,77,91,385 来自两素数 p+r<=22、三素数 p+r+s<=24、四素数至少30根。无额外素因子/重数假定。原始有理版本 Conway–Jones/Lenstra 归属保持；本轮尝试重新检索 Lenstra PDF 文本，扫描版未抽出定理文本，不宣称再次全文研读，复用 CP517 的原文对账。
- Type I：单块倍数及 charge 排除，两个不同5环对恰为 +1/−1；有序对数 P(P−1)≤m²/25。混合大 conductor：中央化、可能额外5环归同一中央子群、CRT 可加矩阵核维数、u,v偶数支持底数、矩形恒等式排除孤立交点。核对表每行和允许 length/charge，唯一 II(77) 与 III(55)；其正 charge 计数1、5。 
- 35：中央/非中央组件长度≥5，双组件仅相反5环；单非中央两个活动轴必须是4零1 A，1列−A，剩余列零（其他列使支持>10），35选择乘(q/35−1)/2≤m。中央轴的 L 与 Q 公式逐个核查：不等轴仅(0,1)；恰1列−1，6个+2 charge（V）；同轴 A=0仅纯环，A=1的三个可行模式均不符合要求，A=2唯一VI负号取向。补写中央长度5纯环条件。 
- 385：支持19的下界加反演偶支持强制20、全部系数±1；11切片共同非零值，singleton强制共同实值±1，扣除原点至少五项消失关系，中央4+一对4或中央10两情形穷尽；前者缩到55，后者对整数轴和绝对权重排除。明确 b=1 在 a=1 的情况下由单元系数上界排除，避免“3+3k”推导跳步。
- 核对 frozen RelationCoverage.exhaustive 的实际量词：OddSupport.Relevant=weight≤10、even、charge 0或+2，经过 MixedBlock 分支（cover35、centered_branch）、pure_typeI 得 Covered。英文补充允许±2，对称拓展是数学写法；实际修正按正向 v=e_i+e_j，负 charge 不贡献。PartI.count_I…VI 及 full_cost/non35_cost/small_cost 覆盖同一 ambient q、过滤的有限关系球，非跨模数拼接。type I 计数含双符号，II–VI 正 charge 上界1,5,m,6,1。S2.4 长度减法因子、重复指标、最多两单位消去、各型系数常数及加总核查，无改变定理。
- q25: Q25.kernel 给两不交5坐标支持和2零坐标；scaled_mass=84166740；Q25Mixing.differences 与 exact_margin 直接读取。以分母12^4换算实际质量Z=2337965/576、T0=190919/36、两种差系数−4553832/12^4与−4582056/12^4。25个交叉对偏差49/36，另一41对零，ordinary零；E=1225/18，G−E=677539/576，与实际 exact_margin 完全一致。通用 PartI 正向及 GridPartI 仍走小模数预算≤392，独立专用证明已冻结，不新增认证。
- q35: Q35Lattice.kernel、axis_bounds、Q35Relations.relation_iff_mem/trial_sum，Q35Mixing.total_error_exact/exact_error。只读统计 shortAxes 的73条互异现成元组（含零），权重≤10；非零相关20条（6个 Q0 L10、6+6个 Q±2 L8、1+1个 Q±2 L10），13条 charge 0/+2。与 Central35Shapes.axis_counts 6,6,1 精确吻合。E=31239432/83521 而 G=5397327/4913，剩余60515127/83521。不把73个全关系与20个双向相关、13个实际取向混为一谈；先逐目标合计有符号贡献再取绝对值。没有重新执行5^5枚举/289目标全部系数求和。
- 核对 PartI.uniform_odd_non3 和 GridPartI.odd_grid_partI：m=2已知情形、m=17精确分支、其他按35整除/27门槛/小关系预算，原 q≥3 与 3∤q 范围一致。不声称所有内部 Lean 证明逐行重新验证。

## 2. S3：三分块模型、局部短关系及正性预算推进

- TriplePhaseModel.coordinate 与 Model：singleton 为 q/3 对应零基 2b，三块索引排列与相位对关系一致；模型三项频率和为零，实际群是模型群子群而非默认满空间。模型关系的长度与charge为3的倍数；无非零偶长度≤4。TripleCoverage.actual_small_even_zero、model_or_mixed 和 TripleMixedCoverage.balanced_model_iff/nonmodel_shape 直接对账。 
- TripleMomentModel.atom/circleAtom、factorZ/U/V/W、closed_step 与 Z/U/V/W_from_atoms；TripleActualMoments.actual_Z/U/V/W。基于已经存在的 base/factor 表进行有限双变量卷积与 b−2 符号幂代数检查，不重跑 atom 或证书：四个分子、V−U/V−W、b=4+x 和 b=16+x 的两个正系数多项式完全吻合。明确物理命题需要 balanced_model_iff 的连接，不能把独立模型直接当实际谱。
- S3.4 的混合子群3r、r=11,13,17,19，纯大素数因反演超预算；活动轴t=±1，d范围，最多一外三块。对 TripleShortTable.table_iff 的五个整数条件（R=5/6/8/9、三异常列计数、外块符号）做小规模整数检查，只出现原表5行，全部charge±2。TripleErrorBudget.ordinary_bound_of_counts 明示16、6b、5的三个计数前提，对 S3.5 各长度形状及 cancellation 上界、24917760/m³+2257920/m⁴ 作代数对账；三块实际 transport/count/finite rows 的深入逐式审查保留。读取 TripleQ9.uniform_partII 分派：q3,9,33,39与通用分支，q15/21排除。q9 的英文显式辅助相位律并不是冻结 Lean 的独立多项式预算路线，已明确。
- 关键证据边界修正：q39 冻结 TripleQ39Bound.ordinary_bound 给≤37618560/130321，cp341_slack=43992161/130321 ⇒ 剩余≥6373601/130321；英文历史较小误差34231680/130321和余量9760481/130321并非该 Lean 端点。q33 TripleQ33Envelope.ordinary_bound 给≤1278585/2048，relaxed_floor 和 TripleQ33Readout.numerator_pos 严格正下界7815681473/172470272；英文历史精确余量42831862673/172470272不是该实际证书。两个更宽界均足够；改主文优先报告冻结声明的保守值，补充历史精确数字有明确标签、未重验。不存在结论被削弱或代码错误；尚未逐项回溯所有 q33/q39 旧系数子表。
 
## 3. S4：偶数模数启动实际审查

- 核查 S4.2 物理奇偶拆分：ζ→−ζ（gcd(q+1,2q)=1)，E+O=E−O=0；Lean EvenParity.signed_relation 采用同一分圆多项式核而非显式 Galois automorphism，relation_split/haar_split 精确保证字符分解。EvenWeightedMoments.productDensity_character/cross_cosine_zero 支持两组实矩因子；EvenPhysicalTarget 的 sector/physical mark 接口；零模 parity bias、n单目标及n双目标、n(n−1)和差目标，N≥4n−1 或 4n+1 对齐。不是自由相位独立假设。
- 对 EvenBudget 的8个 Z,U,D,W 公式按共同分母4n^4逐项核对；EvenMomentIdentification.independent_mark 等连接实际独立矩；EvenCorrection.base_cost、base_slack 给 14500000 的严格剩余。用 n=2+x 对四个符号组合×两组偏置做符号代数复算，八个多项式系数与实际 signed_mm/mp/pm/pp 一致且全正。S4.3 生成函数每一个系数的展开及 S4.4–S4.7 全局关系、误差预算、26组有限扇区逐项映射仍待。S4.4以后正文保持不变。
 
## 4. 冻结证据对账清单

本轮选择以下43个模块检查原字节 SHA256、原 ledger 状态 passed/exit=0/rejected=[]、audited=expected。以下为实际文件名去掉 Path 前缀和连续 Z 的短名，数字是既有生产审计目标，并不意味着本轮重新验证每行证明。已选重点声明的实际内容如上逐式阅读。 
- S2（19模块/116目标）：Normalized385 4, Cyclic385 7, ConductorInventory 2, RelationCoverage 5, PartI 10, PurePrimeCoverage 4, CentralMixedCount 7, Noncentral35Count 7, TypeICount 5, Central35Shapes 10, OddSupport 14, ClassCosts 11, OddCostBounds 6, Q25 6, Q25Mixing 3, Q35Lattice 5, Q35Relations 2, Q35Mixing 6, GridPartI 2。
- S3（17模块/117目标）：TripleShortTable 7, TriplePhaseModel 9, TripleMomentModel 24, TripleCoverage 6, TripleMixedSplit 7, TripleMixedCoverage 8, TripleErrorBudget 8, TripleActualMoments 7, TripleFinalBudget 12, TripleCountCodes 5, TripleQ9 5, TripleQ39 1, TripleQ39Bound 1, TripleQ39SlackReadout 1, TripleQ33Envelope 4, TripleQ33Readout 4, GridPartII 8。
- S4（7模块/81目标）：EvenParity 10, EvenWeightedMoments 12, EvenPhysicalTarget 30, EvenBudget 11, EvenMomentIdentification 9, EvenCorrection 7, EvenDispatch 2。
合计43模块314个历史目标，本轮不新增证明、不是新CI认证。CP518稿38行Markdown数学表格均逐字保留；主文9项bibitem均无缺失引用/标签。S4.4起至S6前原样保留。

## 5. 继续路线
七轮完成3/7；第4轮：S2数学关系分类/预算及q25/35关键证据审查完成，S3三块模型/表及关键界已审，物理运输与计数/例外子表剩余，S4谱与独立矩基础预算推进，关系列表/全局误差/26扇区还未审完；第5轮实际网格证明、第6轮复现与许可、第7轮终稿均待。下一轮 CP520 优先 S3 实际计数注入和 q33/q39 证书关键子表、全面进入 S4.4–S4.7，定位26有限组已有证明与稿件对应，继而闭合第4轮。全部生产事实不变1209/1209、9957/9957、9984/9984。CP498 independent statement/axiom gates passed，但 paranoid kernel exit143；增强独立 kernel 与第三方干净源码全重放未完成。无新PDF、无正式发布；原始1209模块和实际认证不变。
