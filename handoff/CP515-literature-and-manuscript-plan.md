# CP515 论文阶段：全文研读、原创定位、重写路线
日期：2026-12-16（北京时间）。本记录仅是论文准备，不是最终论文、重复认证或新的证明研究。

## 0. 冻结与范围
CP514 固定原始发布候选包 SHA256 bd4e7c29a4188344fd1ab21c2431b726f638cf04e55b3901b1ce80b2f959ad11。CP511 生产固定 commit d83c8435a7839d1ba4b1c9518fbd1c88c9a72ce4；1209/1209 模块、9957/9957 模块审计目标、9984/9984 根目标。三件历史持久归档不动。无需重编、CI、化简、反复回收或扩题。本轮只读公开资料和既存 CODE/论文的对应表。旧英文稿实际 blob a1893e3c2421df7495e6a7af3b469972a1d076b0（main，27 Nov 2026 candidate）；CP514 THEOREM-MAP 是新稿形式化边界。旧稿原样保留。论文署名未确认，不使用代码版权名擅自代替作者署名。

## 1. 阅读口径、可复查来源
11 篇相关已发表顶刊论文（9 PRL、1 PRX、1 Science）的作者开放稿全文 PDF 均实际获取，按 PDF 页与抽取行连续回收并核查正文、方法、证明组织、结论及随稿附录结构，不以标题/摘要计数。下表页数和覆盖是开放稿的 PDF，不是出版社排版页数；包含随稿 supplement/end matter。对全部编号抽取行的检查无缺号；PDF 公式、跨栏和字形抽取并非完美（尤其 Perets 2008），本轮为叙事和证明组织研读，不是逐式独立验证这些外部论文或复算其图表。出版社文献标识用于核实已发表状态；部分 publisher PDF 不可访问，使用对应 arXiv 开放稿，不宣称逐字同于版面最终版。未复制外部论文全文入仓库。

| # | 文献/期刊及 DOI | 实际开放全文 | PDF 页 / 抽取行 |
|---|---|---|---|
| 1 | Godsil, Kirkland, Severini, Smith, Number-Theoretic Nature of Communication in Quantum Spin Systems, PRL 109, 050502 (2012), [DOI](https://doi.org/10.1103/PhysRevLett.109.050502) | [1201.4822v2](https://arxiv.org/pdf/1201.4822v2) | 6 / 0–689 |
| 2 | Christandl et al., Perfect State Transfer in Quantum Spin Networks, PRL 92, 187902 (2004), [DOI](https://doi.org/10.1103/PhysRevLett.92.187902) | [quant-ph/0309131v2](https://arxiv.org/pdf/quant-ph/0309131v2) | 4 / 0–532 |
| 3 | Bose, Quantum Communication through an Unmodulated Spin Chain, PRL 91, 207901 (2003), [DOI](https://doi.org/10.1103/PhysRevLett.91.207901) | [quant-ph/0212041v2](https://arxiv.org/pdf/quant-ph/0212041v2) | 4 / 0–565 |
| 4 | Chakraborty, Luh, Roland, How Fast Do Quantum Walks Mix?, PRL 124, 050501 (2020), [DOI](https://doi.org/10.1103/PhysRevLett.124.050501) | [2001.06305](https://arxiv.org/pdf/2001.06305) | 17 / 0–1902 |
| 5 | Singh, Kessler, Barkai, Transition in Splitting Probabilities of Quantum Walks, PRL 137, 090405 (2026), [DOI](https://doi.org/10.1103/gvzq-n573) | [2601.16111](https://arxiv.org/pdf/2601.16111) | 23 / 0–2802 |
| 6 | Kollár, Kiss, Novotný, Jex, Asymptotic Dynamics of Coined Quantum Walks on Percolation Graphs, PRL 108, 230505 (2012), [DOI](https://doi.org/10.1103/PhysRevLett.108.230505) | [1204.6149v2](https://arxiv.org/pdf/1204.6149v2) | 5 / 0–524 |
| 7 | Childs, Universal Computation by Quantum Walk, PRL 102, 180501 (2009), [DOI](https://doi.org/10.1103/PhysRevLett.102.180501) | [0806.1972](https://arxiv.org/pdf/0806.1972) | 9 / 0–1159 |
| 8 | Perets et al., Realization of Quantum Walks with Negligible Decoherence in Waveguide Lattices, PRL 100, 170506 (2008), [DOI](https://doi.org/10.1103/PhysRevLett.100.170506) | [0707.0741v4](https://arxiv.org/pdf/0707.0741v4) | 4 / 0–884 |
| 9 | Fang, Lu, Tong, Mixing Time of Open Quantum Systems via Hypocoercivity, PRL 134, 140405 (2025), [DOI](https://doi.org/10.1103/PhysRevLett.134.140405) | [2404.11503](https://arxiv.org/pdf/2404.11503) | 16 / 0–1553 |
| 10 | Peruzzo et al., Quantum Walks of Correlated Photons, Science 329, 1500–1503 (2010), [DOI](https://doi.org/10.1126/science.1193515) | [1006.4764](https://arxiv.org/pdf/1006.4764)（open manuscript title ends in Particles） | 8 / 0–847 |
| 11 | Faccin et al., Degree Distribution in Quantum Walks on Complex Networks, PRX 3, 041007 (2013), [DOI](https://doi.org/10.1103/PhysRevX.3.041007) | [1305.6078v2](https://arxiv.org/pdf/1305.6078v2) | 8 / 0–792 |

104 页（开放稿总页数）。另有三个直接相关全文共 56 页（不混入上述 11 篇顶刊计数）：
- C. Godsil, Average Mixing of Continuous Quantum Walks, JCTA 120, 1649–1662 (2013), [DOI](https://doi.org/10.1016/j.jcta.2013.05.006); [1103.2578v3](https://arxiv.org/pdf/1103.2578v3), 21 页，行 0–1489。
- P. Baptista, G. Coutinho, V. Marques, Unexpected Averages of Mixing Matrices, QIP 23, 272 (2024), [DOI](https://doi.org/10.1007/s11128-024-04480-0); [2308.16378v1](https://arxiv.org/pdf/2308.16378v1), 21 页，行 0–1335。
- S. Viren, Uniform Average Mixing on Paths: Computer-Assisted Certificates and Classification up to 63 Vertices, [2612.12347v2](https://arxiv.org/pdf/2612.12347), v1 8 Dec, v2 10 Dec 2026，14 页，行 0–825。未同行评审预印本；本轮关键新进展。
- M. Kang, [2609.14463v1](https://arxiv.org/abs/2609.14463)（13 Sep 2026）：摘要/元数据实际查阅，PDF、版本 PDF、HTML、academ.us 均不可访问。旧稿引用 S2–S4、S18；Viren 全文明确归属 K1–K3。不可把本轮二手确认冒充 Kang 全文重读；CP516 必须尽力取回原文或由用户提供，精确核对命题编号、引文及条件。即便暂时不可访问也保留 Kang 的首要归属，不删引用。未将 Kang 计为全文。

## 2. 逐篇阅读笔记（原创总结；供写作，不是复制正文）
1. **Number-Theoretic Nature... (最高优先)**。首段从无动态控制自旋链的通信问题切入，早期单页给出链长完整 iff；先用单激发子空间化为路径邻接矩阵，再将镜面反射化为谱投影符号，证明正向使用分圆实域次数与 Kronecker，反向给出特定本征值关系导致相位不相容；附录展开三角恒等式、保真度上界及内部顶点问题。图 1 是有限阈值等待时间数值而非定理。**借鉴**：一个完整分类放在正文极前面；以反射奇偶、整数关系和控制参数为机制，用关键正反证明串连；把长关系清单和特殊计算放在必读补充证明。**区别**：PGST 是任意精度的端点传输，非 UAM 的所有源/目标共享一次随机时间精确分布。
2. **Perfect State Transfer**。物理输入/输出协议→守恒量将 2^N 维自旋空间缩为 N 维单激发态→正弦谱；均匀链仅短链有 PST，随后笛卡尔积超立方与工程化 J_n ∝ sqrt(n(N−n)) 的虚拟自旋旋转得到任意长链的 PST。正文同时展示不可行/可行和控制差异。**借鉴**：明确我们固定等耦合，改变读出法而不改变 Hamiltonian；不声称加权链、超立方或任意量子态完全混合。
3. **Bose**。用单一传播振幅控制平均通道保真度和可共享纠缠，FFT/DCT 数值范围、Bessel/Airy 渐近及有限等待窗分别说明。图 2/3 给保真与时间而不把扫描最值称为数学最早时间。**借鉴**：先说物理操作和一个可观测量，再导出公式；我们只有有限支撑存在与支撑点数上界，无最大时间/采样效率结论。其 Heisenberg 链谱不同于我们的 XY 邻接模型。
4. **How Fast...**。随机网络的有限均匀时间窗 Cesàro 近似→所有谱隙倒数和→短距谱隙尾界与长距刚性分区控制→结合本征态离域得到随图密度变化的混合时间上界，补充材料给出推导与 RMT 引理。独立标记随机图高概率、近似量、上界。**借鉴**：把关键估计分成“谱结构→误差控制→物理结论”；明确 UAM 不等于这种接近自身极限的混合时间问题。不能由我们的结果推出速度提升。
5. **Transition in Splitting Probabilities...**。从经典赌徒破产问题到周期监测双端点；镜像偶奇组合把两靶问题映射为两个单靶检测，干涉项导致非经典邻近性、特殊采样周期暗态及大 N 谱重组。正文图示生存算符谱弧变化；End Matter 给生成函数与特殊点，Supplement 证明归纳映射、准能量简并、留数公式及经典对照。**借鉴**：早画清读出协议和镜面对称；把代数碰撞与物理读出限制联系起来；但其反复投影改变动力学，和我们仅终端一次测量绝不相同，不外推其临界采样周期。
6. **Kollár et al.**。随机缺边的离散 coined walk，以混合酉通道及单位模特征算子求 attractor space；拆 shift 条件与 coin 块方程，得到有限线和环的拓扑依赖态、周期/准周期态，估计位置混合时间。**借鉴**：随机化操作不自动意味着均匀，必须精确陈述模型与必要约束；用分支骨架组织多类证明。不是我们固定 Hamiltonian 的任意时间分布。
7. **Childs**。最大度 3 无权图上的连续量子行走模拟通用电路，按散射理论、门元件、动量滤波/分离、串接误差、束缚态、有限化的顺序构造；相位与群速度条件分开，给出成功概率/重复机制。**借鉴**：从小引理逐层交付模块化证明而非堆叠算术细节；仅将 CTQW 作为一般背景，不暗示路径 UAM 有通用计算或量子优势。
8. **Perets et al.**。光波导耦合方程的纵向传播长度对应 CTQW 演化，实验分别对比弹道传播、空间无序局域、反射边界干涉；实测输出强度与理论分布并置。区分空间无序的相干局域和时间无序的退相干。**借鉴**：固定均匀耦合的路径及读出位置可作为物理直观；不声称本项目实验可行性已证明，特别不能把不受控噪声当作用户选择的概率律。原 PDF 的字符抽取较坏，仅用可靠物理内容，不从乱码提取公式细节。
9. **Fang, Lu, Tong**。Lindblad 生成元分解为 Hamiltonian 与耗散，投影到耗散核，利用 H 将核非平凡分量推向耗散方向；四项条件与修正 Lyapunov 范数得收敛率，附录展开算符界、Schrödinger 图像转移、Ising/Heisenberg/退相干量子行走例。**借鉴**：在正文列出足以检查的机制及假设，证明附录给严格常数；充分条件不要写成充要。本文无 Lindblad 演化，没有热化或全密度矩阵结论。
10. **Peruzzo et al. (Science)**。单光子波导模式传播矩阵→双粒子对称振幅→可区分/不可区分初态相关矩阵并排→违反经典相关界；appendix 写器件、误差和多光子 Hilbert 空间维数。**借鉴**：图表现“输入–物理操作–观察量”的直接对照；仅做原创示意图，不复制他人图，更不虚构实验/多粒子成果。
11. **Faccin et al. (PRX)**。固定同一网络后比较非对称规范化经典 Laplacian 和对称规范化量子 Laplacian，相似变换关联经典稳态与零能量态；时间平均去掉异能量干涉并写出经典部分 + quantum correction，再用能量/谱隙控制差异，均匀叠加初态下联系 Rényi 熵；数值实例另列九种网络，区分理论界与拟合。**借鉴**：PRX 长文风格可在正文完整放入物理模型、谱约化、算术机制、正性、时间网格五层；图显示定理边界而非证据替代。其正规化 Laplacian/低能初态不同于邻接矩阵的全部局域起点。

### 直接先前工作的核心
- **Godsil JCTA**：谱幂等元的 Schur 平方之和给标准无限时间均匀窗平均；Sec.4 Lemma 4.3 显式路径邻接平均 (2J+I+reversal)/(2(N+1))；另列 Laplacian 路径、循环及 association schemes。我们的 D0 属已知谱基线（N=2 特例不应误称标准平均永不均匀）。
- **Baptista et al. QIP**：Def.2–3 明确任意采样分布平均；Prop.5/13 用余弦/特征函数写平均；Cor.10 给 P3，Sec.4.2–4.3（以当前开放稿实际小节标题为准）用独立对称离散时间叠加与特征函数乘积构造 P4；结尾明确询问每条路径是否都可实现 UAM。该问题、任意分布框架、特征函数方法均应引用，不写成我方发明。其一般图/Cartesian product/平均量子态讨论不纳入新研究。
- **Kang**：据原摘要、旧稿及 Viren K1–K3，正向 prime/twice prime/powers of two；反向 15|q, 21|q, 6|q且q≥12；谱相干目标及碰撞；需要当前原全文逐措辞确认。
- **Viren v2 Conjecture 1.5**：所有 q≥3 当且仅当没有相反奇偶目标的 Bohr 频率碰撞。Theorems 1.1–1.2 严格给 q=9 与 16 个额外模数（20,25,27,28,33,35,39,40,44,49,50,51,52,55,56,57）；Cor.1.3 给 N≤63。Prop.1.4 在 q=9 的 theta1=theta2+theta4 解释单参数 phase ramp 不通用。Prop.3.5 以 R+1 个实际有理时刻的非奇异线性系统、全部正权重完成有限存在性；Prop.3.6 强调真实 convex hull 而非仅闭包；Prop.3.7 通过 bump 平滑后的可逆线性系统修正权重构造光滑紧支撑密度。Sec.6 P8 的三个区间算术实现、Sec.8 复现入口/校验和，严格区分发现时间的搜索过程和证书验证。该文的有限证书不是任意 q 正性构造；也不声称最优时间或最小支撑。必须引用，不能沿用 11 月27日查新结论。PathUAM 的任意 q iff 加上既有碰撞分类在数学内容上回答 Conj.1.5；正式以“与该猜想一致并给出任意规模分类”为定位，准确引用，未核实公开优先权时间线前不写 first/priority。两项工作存在有限案例重合，不称 q=9 或其他有限 moduli 首次证出；新增全尺度统一证明及任意指定代数网格定理与这些有限结果不同。Viren 的光滑密度不自动证明我方已认证 noise/Haar-floor 附加结论。

## 3. 原创贡献与证据对账
**核心表述**（建议英文主标题：Arithmetic Classification of Uniform Average Mixing in Quantum Spin Chains；更保守的备选 Complete Arithmetic Classification of Uniform Average Mixing on Paths；最终标题待稿件审查）：不改变均匀 XY 链的单激发传播，只随机化一次读出时刻，并且任何初始局域态共用同一条概率律。对 q=N+1≥3，UAM iff 15∤q, 21∤q, 且 (6∤q 或 q=6)。这是一条链长的完全算术分类；新增难点是其余全部允许 moduli 的正向存在性，不是再次发现必要条件。
- 已知：标准平均谱表达（Godsil）；推广时间分布（Baptista et al.）；强制相干和碰撞/正负已知子类（Kang）；同期有限精确证书（Viren）。
- 本工作：三类正性构造及关系清单的全尺度闭合、有限例外精确证书（严格说明计算在证明中的角色）、由 full-support positive law 到实际网格精确有限概率律。相对内点而非仅近似/闭凸包是关键。
- 旧稿当前不是成稿。核心映射见 CP514 THEOREM-MAP：
  1. PathUAM.Classification.uniform_average_mixing_iff ↔ CP494Statement.classification。
  2. PathUAM.Classification.grid_sufficient ↔ CP494Statement.manuscript_grid。
  3. PathUAM.Classification.grid_classification ↔ CP494Statement.grid_classification。
  原 Lean grid 域允许实 t0、非零实代数 delta；正文物理解释使用 t0≥0、delta>0。奇 q m=(q−1)/2 支撑≤m²+1；偶 q m=q/2−1 支撑≤m(m+1)+1。非负权重，和为一；零权重与重复格点可删除。不能把数目上界说成最大格点或等待时间。
- 三声明生产账本和 CP498 独立规格匹配/许可公理检查通过；CP498 完整 paranoid 内核过程未完成，第三方干净环境完整重放未完成；仅三标准公理 propext, Classical.choice, Quot.sound。CP512/492/513/514 已持久保存，可提供源码复现包和实际证据，不说独立增强验收完成，不说同行评审通过。明确 AI 辅助，本轮不改变源或证书。
- 老稿的 1/100 全局 Haar floor 和条件 timing-noise compensation 不属于 3 项独立规格和 3 个核心最终声明；决策：先从投稿核心正文移除，保留旧稿历史，若另作附录则显式列出条件和未覆盖的独立规格，不重编、不增加证明目标。无速度、实验、最优化、其他 graph family、新物理定理。

## 4. PRL/PRX 重写蓝图
PRL 风格优先参照 Godsil et al. (2012) 和 Chakraborty et al. (2020)；PRX 风格参照 Faccin et al. (2013)。建议先写一篇具有 Letter 的主线、附完整可读数学证明和精确证书的长稿；长证明不可删，随后依实际篇幅和编辑要求选择投 PRL Letter + 完整 supplement 或 PRX/专业刊长文。不承诺 PRL/PRX 适配或接收。精简叙事不是代码化简。
1. Abstract：两句背景与严格问题；给 iff；指出构造何以解决碰撞一致性不保证正性的缺口；规定网格精确有限支撑；诚实标示形式化。
2. Introduction：从无动态控制的固定均匀链与读出时间随机化到经典 UAM 历史；区分瞬时、Cesàro、PGST、开放系统和周期监测。对 Kang 与 Viren 直接列先前适用区间以及尚缺全尺度正性及任意网格，不把有限进展轻视成数值。
3. Model & main results：N≥2，A(P_N)，M_xy(t)=|[exp(itA)]_xy|²；一则判别定理，一则网格定理/等价；给 q=6 特例，物理与实域版本区别。Figure 1 可选择统一链、共享读出律、三个算术障碍/允许类，非数据拟合。
4. Spectral reduction and obstruction：正弦本征矢、谱投影/镜像、D0 与余弦目标（同奇偶 −1/N、异奇偶 0）；碰撞造成一频率两个不可兼容目标。注明归属并给可审查论证，勿把 Kang 结论说成新贡献。
5. Constructive sufficiency (全篇核心)：相位闭包 H，关系格 Lambda，Haar 正交；基准非负 Fourier 多项式、修正常数和误差预算、严格正性不等式；三个分支：奇 q 且3∤q、奇 q 且3|q但5,7∤q、偶 q 且3∤q（q=6 已知），明确小 q 和 13 个有限偶模数。正文必须写每个模型何以成立、控制短关系的长度≤10/根绝对权重≤20以及关键余量；补充证明保留每个最小支撑关系的完整论证与精确有限表，不能把关键证据隐藏在程序链接。Figure 2 可画证明依赖和正性机制，数学例子仅复用既有结果。
6. Exact finite grid readout：固定代数非零 delta；代数频率与 pi 超越性阻止额外消失字符，证明正向 grid 稠密；full-support mean 的 supporting hyperplane argument 导出相对内点；利用 ri(conv(grid))=ri(conv(phase image))，从而真实凸组合，非仅任意近似；Carathéodory 支撑数奇/偶，明确不提供最大采样时间。
7. Discussion & code availability：三项 theorem-map、生产 Lean 4.36.0 与固定 Mathlib、原1209模块及标准公理、独立题面匹配/增强内核未完成/第三方全新复验未完成。最终 source candidate ZIP 及 release hash 留给发布阶段，代码 MIT Quantum4242、原创文稿 CC BY 4.0、3 条 backport Apache-2.0保留。公开仓库 main 当前旧稿，本轮不公开发布候选资产。正式作者署名另行确认。
8. 完整 supplement：谱约化详细证明，奇偶关系轴分类/非中心与中心/混合 conductor 各情形、生成函数、精确错误余量、有限例外独立计数、网格桥，形式化声明对照和复现说明；统一索引、引理及编号。需可读数学证明与程序证据互为支持；不新做计算。

## 5. 七轮独立审阅（尚未启动，正式稿成形后执行）
1. 文献、查新、原创贡献及同期工作定位（Kang 原文引用核对必须完成/注明access限制）。
2. 模型与语义：量词共享同一律、N=q−1、时间域、词汇、单位、主要定理与 Lean 的完整对应。
3. 谱和必要性：谱投影、余弦系数、奇偶目标、频率等式、反向条件；正确引用既有定理而非偷换假设。
4. 正向完整性：所有 3 类和例外无漏项；短分圆关系完整 inventory、误差上界、严格正性；正文/补充证明依赖均可闭合。审查数学文本而不改冻结源码。
5. 精确有限网格论证：稠密性与相对内点、Carathéodory 数量、概率权重、代数步长、非负时间；不混淆闭包/近似/有限构造。
6. 形式化与复现：逐条三声明/evidence、CP514 摘要与包、许可证、独立验证边界、数据/代码声明，不在本轮或审查阶段触发任何重编。
7. 期刊叙事、引用、图表、语言与发布一致性：输出英语主文与完整补充证明；七轮问题清单和修复对账；最终 release 与论文作者确认后才公开发布。

CP515 执行状态：上述阅读/原创定位/重写方案完成；未撰写新正式 TeX，未执行七轮审阅。下一步 CP516 按此方案开始正式重写，优先补查 Kang 原全文、正确吸收 Viren，冻结全部 code/证据，保持七轮审核计划。