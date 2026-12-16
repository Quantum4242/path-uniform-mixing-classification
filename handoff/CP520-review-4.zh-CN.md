# CP520 第4轮全尺度正向论文审查闭合

2026-12-16（北京时间）。基于 CP519 实际归档 ee357f162dfb8f43abc73016531936065747009b；读取 LATEST、CP519审查、主文及完整补充证明。CP514冻结ZIP的 SHA256 bd4e7c29a4188344fd1ab21c2431b726f638cf04e55b3901b1ce80b2f959ad11 吻合。本轮对冻结 project/PathUAM 的1209个原始模块逐文件字节哈希与生产 certification-ledger.json 对账：模块数1209，1209个status passed、exit=0、audited=expected、rejected=[]，1209个source_sha256一致。只读证明端点、历史表格和少量符号/整数加总；未执行 Lean、原 checker、RREF 枚举、系数递归或 TeX，未启动新认证，不扩题、不化简。不是1209个内核证明逐行复验。

## 1. S3：实际关系计数及 q33/q39 证书闭合

- TripleMixedCoverage.nonmodel_shape 由 nonmodel_data 与 TripleArrayTransport.physical_shapes_of_budget 取得实际正向 charge=2 的几何形状；balanced_model_iff 是实际谱零频率与三块模型在相关平衡范围内的等价。注意 Lean 相关集合只取charge 0或+2，英文表同时列负向后按符号取向。
- TripleCountCodes.inventory_counts：extra_codes 给每个真实向量一个可拟合的代码，由 fits_unique 保证同一 code 不可能对应两个不同真实向量；card_codes 注入界。EightCode=10+6=16，SimpleCode=5b+b=6b（外部三块保守计入全 b 个），DoubleCode=5。ordinary_bound 实际调用上述三个已证计数，不留外部假设。TripleTargetCounts.target_counts 用 withinCode 与 singleCode 的实际谱差模式、within_lt_single、moment_gaps 和 actual_U/V/W 排除重叠，每类≤3b；uniform_general 依 b≥16 与无额外11/13关系小尺度分支。CP519已检查的模型矩、局部短关系表、预算多项式保留；在S3.4补写实际编码与计数，S3.5保留原误差上界。
- q33：TripleQ33Envelope.Code33=PairCode⊕Fin 5，10+5=15。extra_cover、residual_table、rep_values、lookup_correct 分别把实际关系、全部目标残差、5个残差列表与精确 scaledList 连起来；A–E的系数依次28224、−116928、14112、14112、7056，其他不viable。subset_envelope 对每目标以 max(正部总和,负部绝对值总和) 界定任意实际子集；envelope_total=20457360，2倍除16^4=1278585/2048。relaxed_floor 使用同一 A_c,B_c,G，TripleQ33Readout.difference_identity、ordinary_floor、numerator_pos、uniform_thirty_two 连接至真实相位群，正下界7815681473/172470272。历史更紧精确值另标，未重算所有残差。
- q39：6个vec的 extra_cover 由13素因子几何运输；Base/CostHelpers/Rows0..5 的 cp309Weighted、cp309_diff、cp309_plus、cp309_scaled_abs、cp309_sum 连起原有子表（差目标均0，普通目标只有28224、122976、14112三类可行绝对系数，6个端点和均3134880）。vector_cost=6269760/19^4；ordinary_bound ≤6倍=37618560/130321；cp341_difference_bound 由 target_counts 限制实际差修正；cp341_slack =43992161/130321；最终 uniform_thirty_eight 真正使用这些证据，余量≥6373601/130321。原账本中名字包含 TripleQ33/TripleQ39 或 PathQ33 的43模块137目标全部字节哈希/生产状态匹配（3个Q33、40个Q39）；没有新认证137目标，亦不声称逐行重验所有私有行证书。主文仍优先陈述保守冻结界。

## 2. S4：全尺度关系分类与预算闭合

- S4.3：CP519已逐项核对 Z,U,D,W 的共同分母4n^4及两偏置八个 signedSlack 多项式。本轮核对标记生成函数：乘 exp(bt/2)、X^jT2^l 取 t^(2j)u^l、乘(2j)!l!(2/n)^j、B0−1有限展开。实际 EvenFiniteInteger.iScaledRead 及 EvenPolynomialRead.trialP_exact 采用等价 Fourier 移位/绝对值 histogram 递推，非将历史生成函数直接当已认证实现。EvenCostGrouping.groupedP、scaled_fullCost_polynomial 核查双符号、h_k(h_l−δ_kl) 的有序异指标、单/双移位与整体2倍因子；EvenEnvelopeBridge.bound_0_0..bound_1_6 / fullCost_le_of_pattern 给14个带n≥35条件的真实上界。
- S4.4.1：投影模q保留支撑和绝对权、root lift的符号；0、q/2反演固定点缺席；中心0对称、中心q/2反对称。长度≤4无非零关系：两最小块≥10根，单纯环奇支撑，混合≥10。无5、7素因子时同理排除长度≤10。
- 纯环：少于5个其他交点不能覆盖逆环，同素数逆配对；5单位、5双、10单位、7单位计数2n/5、2n/5、2(n/5)(n/5−1)、2n/7（含双符号）。不同素数混合：五个非35/385导数的反对称支撑下界最小26,30,38,30,34；对称候选(u,v)与CP519表一致，至多一个非零矩形交元被加法矩形恒等式排除，精确符号选择→2个L7、12个L10、4个L8、2个L9。
- 35：非中心逆对最小10根×2，4零1异常行、单异常列，70模板/逆对≤2n；中心对称不等轴(0,1)得到12、12、4（L8、L9、L10）及等轴A=±1/±2得到2、2、6、6（L5、五双、L8、八单位一双），合计44；反对称由L≥7(|a1|+|a2|)限制唯一非零行轴与一非零列，24个混双。可能伴随纯5环只给≤4n/5个L10；覆盖可能重复，不用错误的模板互斥假设。385：最小19强制20根，11切片共同非零值，反对称需纯虚奇阶根不可能，对称归±1，4+4+4或10切片；后一阵列补明a=1时b=1违反单位系数上界，消除跳步。
- 实际 PathEvenGlobalCover.relation_cover / nonpure_cover 排除385并给10种初始覆盖；EvenActualFamilies.block35_family_cover 拆35；EvenActualInventory.actual_inventory 在真实 sector 选择19个类再并入7类绝对形状，真实计数已证。EvenGlobalBudget.corrected_of_inventory 用 actual pattern/count，corrected_of_no_short_relation 用真实无短关系，对应实际 Haar 正交、质量1、精确目标矩、逐点严格正性。
- S4.5：读取 EvenEnvelope.scaledCost/multiplicity、EvenEnvelopeBridge 的具体 regroup 与14个 bound；按原表七类乘法符号展开，b=0 Berr=54997404/n+1410504180/n²+81997425540/n³+225627613260/n⁴，b=1=311625396/n+3876752772/n²+85909752996/n³+266990756340/n⁴，与主文补充旧值完全一致。n=35分别4187416224/875与122193103488/8575，均小于14500000；分子各阶系数正，所以n≥35递减。新增7行实际成本多项式表与14个不等式桥接说明。不是仅检查有限n。严格正性的独立预算、计数、实际谱运输、目标矩、修正符号都对齐。

## 3. S4：26/26有限扇区具体认证端点

q集合20,28,40,50,56,70,80,98,100,110,112,130,140。逐个读取两偏置 PathEvenFiniteGapQ{q}B{b} 正性文件、Base/Coeff/Cover/Pos，以及各 PathEvenFinitePilot/Cases1/Cases2/Cases3 及其具体子模块的 complete_list，核对每一 positive_gap 的 n、N=q−1、target_checked、relation_eq、sectorBias 真值，valid 由 coverage 与 checked_coefficients 给出，positive_integer 传递给 finiteGap_of_table。所有26组各端点及所检模块生产状态通过；5个 PathGridFiniteEvenCases 分组文件均确实传两侧 complete_list 与 positive_gap，13个 q_grid 全部由实际 dispatch 调用。EvenDispatch.even_grid_ge_four 按 m≥70、13个 finite exception 或无5/7关系分派；小m已知正例不混入26个扇区。

静态读取已存在 literalList 及 relRow 定义：26组各自无重复、含零、长度≤10；合计非零1032，与历史文稿吻合。未重新搜索任何谱关系。对q≤56的10组只读取已冻结lookup的数值、求小量目标和；q≥70的16组直接读取 PosBlocks 的 cp330/cp331/cp334_mass_checked 与已有整数 block table，再加总已认证常数（非重新展开、生成或计算递归系数）。fastGap = −N*u−mass−2*error, denominator=4n^4；保守旧稿 L_abs = G−|E0|−2 Σ|M−H|，实际 L_signed=−NU−H0−2Σ|M−H| = L_abs+|E0|−E0。26个旧分数全部精确吻合既有数据，加总26个 signedGap均正，8个偏置1组（40,50,70,80,100,110,130,140）实际 signedGap 严格更大，并非旧稿错误。Lean 的生产声明是严格正性，不声称本轮的26个数值等式被重新内核认证。新增逐组表：

| q | n0,n1 | 非零关系0,1 | 实际 signedGap b=0 | 实际 signedGap b=1 |
|---:|---:|---:|---:|---:|
| 20 | 5,4 | 4,0 | 752081112/125 | 30605133975/1024 |
| 28 | 7,6 | 2,0 | 4974457406/343 | 133492232099/5184 |
| 40 | 10,9 | 12,4 | 22777155583/2000 | 41305762312/6561 |
| 50 | 12,12 | 12,12 | 55156219957/3456 | 332041274407/82944 |
| 56 | 14,13 | 4,2 | 89452933839/5488 | 516127998194/28561 |
| 70 | 17,17 | 72,52 | 827409267032/83521 | 597570178334/83521 |
| 80 | 20,19 | 40,24 | 8652465777/640 | 1435703851847/130321 |
| 98 | 24,24 | 6,6 | 60257790181/3456 | 6700525612253/442368 |
| 100 | 25,24 | 60,40 | 1080680395096/78125 | 15709875066823/1327104 |
| 110 | 27,27 | 72,60 | 2708915506934/177147 | 5476373000743/531441 |
| 112 | 28,27 | 8,6 | 687151899013/43904 | 8869353993959/531441 |
| 130 | 32,32 | 86,84 | 3980234001653/262144 | 44480958884087/4194304 |
| 140 | 35,34 | 192,172 | 589959734214/42875 | 53636652569299/5345344 |

最小历史保守余量为q50,b1的317250915367/82944（约3.82×10^6），全部>0。历史 RREF 30,094,218 free vectors 的统计是原记录，不是本轮重跑结果。原补充38行Markdown数学表格均保留；S5/S6未重写，主文仅更新审查状态及有限证据边界。

## 4. 进度及冻结界线

七轮完成4/7（第4轮正向数学正文与关键生产证据链完成；不是全部私有证明重新逐行内核验证）。第5轮转为实际时间网格、密度、相对内部、Carathéodory 支持界及最终统一分类根声明对账；第6轮独立复现包/依赖/许可/实际验收边界审查；第7轮PRL/PRX 英文终稿、引文、排版及投递前核查。CP498 independent statement/allowed-axiom gates passed，paranoid kernel interrupted exit143；增强全独立内核和第三方干净重放未完成。生产1209/1209模块、9957/9957模块目标、9984/9984聚合目标保持不变，零新增认证、零修改原始证据、零重编。此次没有新PDF或正式发布。

下一轮CP521：集中完成第5轮实际时间网格审查，逐式核对 S5/S6、任意实起点/非零代数步长/单侧非负索引、support bound 和冻结根声明；持续冻结1209模块及认证、不重编、不扩题、不化简。
