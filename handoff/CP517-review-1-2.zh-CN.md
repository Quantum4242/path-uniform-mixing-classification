# CP517 论文审查第1–2轮：文献贡献归属与数学语义对账

2026-12-16（北京时间）。基于 handoff/pathuam-latest 的 CP516 head 6954776c2fb7f5fac0e41226e7e54a2da96f0ec1。实际读取 CP516 handoff、LATEST、英文主文（blob 8357bbf5626b769f69df6e5affe47995ddf7be42）、S1–S6 完整补充证明（blob 9cc9a606da379b5758485228dec22b6350663bb0）、CP515 全文研读记录、CP514/CP511 结项与对应表。CP516 草稿原样保留，新候选见 paper/cp517/main.tex 和 paper/cp517/supplement.md。仅文稿修改；不做新的数学研究、Lean 编译、CI、化简或正式公开 release。

## 1. 第1轮：文献、查新、原创贡献归属（审查完成，有限查新边界保留）

实际针对原文重新查证，而非重复CP515的11篇全文阅读：
- Kang [arXiv v1](https://arxiv.org/abs/2609.14463v1), [PDF](https://arxiv.org/pdf/2609.14463v1), 2026-09-13。PDF p.7 Proposition S6 引 Godsil Lemma 4.3；p.8 Proposition S9 给目标充分性；p.9 Theorem S13 是所有真实时间概率的强制相干，Corollary S16是碰撞障碍；p.10 Theorem S18 是三个禁止家族的并集且恰好是碰撞模数；pp.12–13 Lemma S21及Propositions S22–S23、Theorem S24是prime/twice-odd-prime/power-of-two正向。S24已经使用相对内点、Haar与斜坡分布混合、Carathéodory，证明有限原子和绝对连续时间律。其一般原子界 |R|²+1。q=3 单时刻与均匀时间律已知，q=6属于twice prime。主文中q=12例子直接出自其Fig.1及正文；Kang还引用此前P11对偶证书（其Ref.8，arXiv:2607.25490）。本轮该更早原文访问失败，仅按Kang的明确文献归属说明，不作为证明前提或声称读过。
- Viren [arXiv v2](https://arxiv.org/abs/2612.12347v2), [PDF](https://arxiv.org/pdf/2612.12347v2)，v1 12-08，v2 12-10。Theorem 1.1 q=9为17个有理时间m_j/100及严格正权重；Theorem 1.2为q=20,25,27,28,33,35,39,40,44,49,50,51,52,55,56,57十六额外长度，已有精确的floor(N²/4)+1支持计数；Cor.1.3将Kang与这些精确证书合起来分类N<=63；Prop.1.4证明q9时一维phase ramp不能照搬；Props.3.5–3.7分别是有限严格正权重证书、真正凸包、光滑紧支撑时间密度。Conj.1.5明确任意q的碰撞充要性。两个预印本均不声称同行评审完成。
- 本轮对“uniform average mixing paths classification”“uniform average mixing algebraic grid”等公开检索，未发现有别于已核对文献的明确任意规模完全分类或任意指定网格定理；检索并非穷尽，也不是公开优先权证明，禁止写“first”或对重合情况主张优先权。
- DOI元数据核对：Christandl et al. PRL 92 187902 (10.1103/PhysRevLett.92.187902) 与Godsil et al. PRL 109 050502 (10.1103/PhysRevLett.109.050502) APS页面；Godsil JCTA 120 1649–1662 (10.1016/j.jcta.2013.05.006) Elsevier；Baptista et al. QIP 23 272 (10.1007/s11128-024-04480-0) arXiv:2308.16378及INSPIRE书目/DBLP；Conway–Jones Acta Arith. 30 229–240 (10.4064/aa-30-3-229-240) IMPAN。Baptista/Godsil版本PDF本轮直开受限，已存在CP515全文记录并由元数据/摘要和Kang精确引用交叉核对，不冒称重新全文阅读。Godsil标准路径平均、Baptista任意时间律与P3/P4均归原作者。
- Conway–Jones Theorem 5及Lenstra Theorem 2.6（原文纸页259）的结论是固定系数不可再分非空真子和的有理系数关系，平方自由 reduced exponent 和 support >=2+sum(p−2)；不是把权重和误称支持基数。作者书目将 Lenstra 原文页码列为249–268，CP516误写249–267，已改并加卷册编辑信息。参见 https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1979d/art.pdf 和 https://www.ae-info.org/attach/User/Lenstra_Hendrik/Publications/List%20of%20publications.pdf 。Rockafellar 6.3/17.1亦由Kang S24原文和凸分析引文核对，均非原创数学工具。

### 实际修改及最终定位

1. 旧稿已经把Kang反向归属正确，但“our contribution ... together with ... support bound”易误读为凸几何方法或二次支撑数本身首次出现。现明确已知方法和Viren同一支撑界，真正新增定位为全部允许模数的相关谱相位组上的全尺度正性闭合与每个指定代数步长网格的存在定理；已知正例中的网格结论是统一延伸，不主张每一有限情况的优先权。
2. 明确Viren的光滑紧支撑密度、相位斜坡失效及精确有限证书，不把区间认证降格为数值拟合；补充稿列出全部17个重合模数。
3. 强化Kang相干/碰撞归属、S24有限支撑、S5凸几何归属，标出q12原例及P11早期结果。修正Lenstra页码与文献详情，补充稿中不被路径证明使用的强正则图参考项改为明确引用Kang所载早期P11书目（仅书目归属）。
4. PRL/PRX叙事继续维持“固定均匀链—单次随机读出—谱约化—正性构造—实际网格”。不声称最速混合、普适任意图、实验实现或解决新问题。

## 2. 第2轮：模型和数学语义（核心三声明对账完成）

实际只读恢复CP514候选源码ZIP，SHA256 bd4e7c29a4188344fd1ab21c2431b726f638cf04e55b3901b1ce80b2f959ad11，和冻结记录完全一致。直接读取其THEOREM-MAP、PathWalk.lean (7db865506232afcac7223bb0ad278c54740b52ea59440b4e1fe0144e48cda867)、PathGridPathReadout.lean (afea152cdf60d6c6e01a1880e88b9ef4f2cb8a6f3755bf75d6adfa939c95a434)、PathClassification.lean (5dc0c1e7365bf9ed9b3d3ec3ff3fd997dc0f46a56e7cff19e96d2e2228dcb710)、PathOddClassification.lean中的Admissible、CP496Spec、CP496Solution、Challenge、bridge.log、comparator.json及实际生产ledger和原三定理raw。没有运行ZIP中的程序或编译。

| 论文语义 | 冻结定义或声明 | 本轮结论 |
|---|---|---|
| 固定均匀无权路径邻接、单激发动力学 | Walk.adjacency=(SimpleGraph.pathGraph N).adjMatrix ℂ；Walk.evolution=NormedSpace.exp ((t I) • adjacency N) | 一致；明确XY链开边界、归一化时间t=gτ/ℏ及代数步长针对t |
| 实际转移概率、所有起终点 | Walk.mixing=Complex.normSq; UniformAverageMixing: ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ∀ i j : Fin N, integral...=1/N | 相同单一概率律，量词顺序一致；实数时间，非一般量子态或Hamiltonian |
| q=N+1≥3、三个算术否定 | Admissible q=((¬15∣q) ∧ (¬21∣q) ∧ ((¬6∣q) ∨ q=6)); uniform_average_mixing_iff | 完全同型的命题内容；q=6特例保留；N≥2 |
| 有限网格概率 | UniformGridMixing N B t0 δ: ∃ k : ℕ, j : Fin k → ℕ, w : Fin k → ℝ≥0, k≤B ∧ Σw=1 ∧ ∀ x y, Σ...=1/N | 明确非负整数指标、非负实权重、同一列表和所有站点、归一化；允许零权与重复索引 |
| 二次支持预算 | supportBound q=if q%2=1 then (q/2)^2+1 else (q/2−1)*(q/2)+1 | m=floor((q−1)/2)得到奇m²+1、偶m(m+1)+1，均=floor(N²/4)+1；长度上界非最大时间 |
| 全域网格存在性 | PathUAM.Classification.grid_sufficient {q} (hq : 3≤q) (h : Admissible q) (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ≠0) | 主文保持原完整域，不加强任何假设；独立CP494Statement.manuscript_grid精确为物理特化t0≥0, δ>0，不能称与全域存在性逐字同一；桥使用原生产声明及ne_of_gt |
| 全域网格充要性 | grid_classification {q} (hq : 3≤q) (t0 δ : ℝ) (hδ : IsAlgebraic ℤ δ) (hd : δ≠0) : UniformGridMixing... ↔ Admissible q | CP494Statement.grid_classification题面包含同一完整域；网格推出Borel概率，故必要性成立；正文明确该量词 |
| 独立分类规格 | CP494Statement.classification；CP496Spec与Challenge共有5个definition；CP496Solution导入Spec与原PathClassification | 不把Challenge中三个规格占位视为原证明；实际bridge.log三项均只有propext/Classical.choice/Quot.sound |

立即修复的非数学扩展：使用物理无量纲时间定义避免“秒的任意代数步长”歧义；负步长仍保留数学域；说明M(-t)=M(t)与折返实时间律不改变平均；无穷Cesàro不是R上的均匀概率；明确有限支持代表长度、零权/重复、真实网格逆向、无最大等待时间或权重控制精度保证；保留q9相位混合的7/8与1/8系数（此前补充稿省略，主文已有）。

确认源中的生产ledger SHA256 0fbc1fddf13f66562b5afead6e4a57b5ea1ccd5f299a25c66cf085ba10c5a5a9；complete=true, sources_unchanged=true, module_count=1209, module_target_count=9957, root_target_count=9984, aggregate exit=0/status=passed；PathClassification三项accepted_targets完整且其原raw只有三标准公理。CP498的compareAt/checkAxioms门通过，但进入首个paranoid kernel后exit143，整个独立比较作业并非成功；全第三方干净源重放未完成。CP517没有追加任何认证，不宣称全部英语证明与Lean逐行等价。

## 3. 七轮状态及稿件验证

| 轮次 | 状态 | 核心任务 |
|---|---|---|
| 1 文献贡献定位 | 完成本轮 | 直接原文归属及修订，有限查新/早期P11仅书目限制保留 |
| 2 模型及核心命题语义 | 完成本轮 | 冻结实际规格、定义、量词、单位、支持界 |
| 3 谱约化与反向障碍 | 待 | 逐式核查镜像、投影、强制相干、碰撞及必要性Lean端点 |
| 4 全尺度正向与精确有限组 | 待 | S2–S4全部关系、常数、预算、有限案例和证明与源码映射，不运行Lean |
| 5 真实网格数学证明 | 待 | 稠密性、相对内点、实际非闭凸包、Carathéodory、与Lean实际证明映射 |
| 6 复现证据及许可 | 待 | CP514/CP513真实材料、边界、发布方案，不编译 |
| 7 期刊叙事与排版、审查总对账 | 待 | 优化英文和数学补充排版、图表、引用、最终发布准备；署名和PDF排版待确认 |

新主文静态校验9个bibitem，无缺失cite或ref，TeX environments配对，括号平衡；未实际LaTeX编译、没有新PDF。完整补充稿38行表格与CP516逐行相同，S2/S4逐字保持，仅S3 q9澄清以及引言、S1、S5、S6、书目与语义归属调整。全文已获取并进行语义阅读；证据明确仅覆盖本轮文献/核心题面审查，非全部逐式证明审查。

下轮CP518：逐式完成第三轮谱约化与反向障碍审核，优先查PathSpectrum、PathNecessity及相关归约实际冻结声明；之后进入最重的第四轮三分支正向与有限26组系数审查。不改源、不重编、不扩题。原1209模块及CP512/CP492/CP513/CP514保持冻结，代码化简暂缓。正式交付待全部七轮闭合；独立完整内核与第三方新环境未完成必须写入最后论文及代码包。
