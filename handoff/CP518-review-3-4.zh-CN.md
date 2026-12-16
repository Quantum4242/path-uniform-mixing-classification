# CP518 论文审查第3轮闭合、第4轮推进

2026-12-16（北京时间）。父提交 CP517 ea7c6f63d90a3015c6000eb7eb4d41ade94a0c68。读取 CP517 主文、S1–S6 完整补充稿、CP517 审查记录、LATEST；继续复用 CP514 冻结候选 ZIP（SHA256 bd4e7c29a4188344fd1ab21c2431b726f638cf04e55b3901b1ce80b2f959ad11）。本轮只读已认证源码、账本和原文，新增论文文本和本审查记录。没有运行 Lean、TeX、旧认证程序或有限组认证；不改变源代码、工作流、原证据、正式发布包，也不新增定理。

## 第3轮：谱约化、强制相干及反向障碍（完成）

### 逐式语义核查

1. 对实际 `PathZSpectrum.lean` 全文，确认 Fin N 的 r.val+1 对应论文 r，边界正弦零、邻接递推、严格余弦单调、wave_norm=q/2、sine_square=q/2·I、传播子指数与矩阵记号一致。英文补充使用有限几何和、对称矩阵正交性；Lean 使用范数三角递推与转置交换关系，二者结论同型但证明步骤不必逐字相同。
2. 明确 D0 的 (2+δ_xy+δ_{x,q−y})/(2q) 由四倍正弦平方乘积恒等式得到；signed_projector_sum 对应镜像奇偶 (-1)^(r−1)，targetGram 对角=1，同奇偶非对角=−1/N，异奇偶=0；代入 q D0/N−(I+R)/(2N)=J/N。未误用无限时间概率或未归一化时间律。
3. 对实际 PathNecessityLinear/Fiber/Cosine/Folded/Physical：有界余弦可积、实际相干与目标均具交换和同时反射对称性。令差数组 D，利用 a=|r−s|、b=min(r+s,2q−r−s)，0≤a<b≤q；cos(aπx/q)−cos(bπx/q)=2sin(rπx/q)sin(sπx/q)。乘 q² 后精确对应 folded_expansion，S1.1 补上 x,y=0,q 扩展理由。C 是 q+1 个互异节点上的 Chebyshev 多项式基，故可逆；形成 L=Σ D(e_a−e_b)(e_a−e_b)^T。L_ab 只收集对应纤维，交换/反射穷尽该纤维，故 L_ab=−|fiber|D_rs。非空纤维推出全部差值为零。该推理不用非折叠投影积线性无关的错误假设，不要求时间律对称或有限。
4. 对实际 PathNecessityCollision/OddCollision/Physical：六倍数 q=6h≥12 取 h+k 奇，k=1 或 2；两对 (k,2h+k),(2h−k,3h)，同频差不等奇偶；q=6不覆盖。15倍奇系数 q=15k：冻结代码用 (5k,9k),(2k,7k)，差4k/5k；21倍奇系数 q=21k：用 (3k,7k),(6k,9k)，差4k/3k；五/七根和及 cosine_third 恒等式逐式写入 S1.2。偶系数分支归入六倍数。和 Kang 的碰撞见证指标不同，不是新障碍；只声称这些 moduli→碰撞→不可 UAM。Kang 本身还证明碰撞模数逆向充要性，已重新核对原文 S13、S16、S18：https://arxiv.org/pdf/2609.14463v1（PDF pp.9–11）。不能将“无碰撞”直接视为正性。
5. 最终 `PathClassification.uniform_average_mixing_iff` 的反向确实调用 `Necessity.necessary_arithmetic hq`；grid_classification 通过 grid_implies_uniform 调用同一必要性，而正向调用 grid_sufficient。这与CP517的三核心定理语义对账连续一致。

### 实际冻结记录

下表为 CP514 源 ZIP 原字节对照 certification-ledger.json 的原有 module source SHA256；全部相等；均原 status=passed、exit=0、rejected=[]。数字是已存在的生产审计条目，绝非本轮编译结果。

| 源模块 | 既有已接受/预期 | 关键声明 |
|---|---:|---|
| PathZSpectrum | 10/10 | adjacency_sine, wave_norm, sine_square, evolution_entry, projector_sum, signed_projector_sum, diagonal_ensemble, mixing_expansion, target_uniform, uniform_of_gap_moments |
| PathNecessityLinear | 6/6 | integrable_coherence, coherence_symm/diag/reflected, integrated_expansion, uniform_linear_constraints |
| PathNecessityFiber | 6/6 | gap_order, gap_low_symm, gap_high_symm, gap_fiber_ordered, gap_fiber, gap_fiber_constant |
| PathNecessityCosine | 5/5 | node_injective, cosine_node_coefficients, cosine_tensor_coefficients, incidence_offdiag, laplacian_edge_recovery |
| PathNecessityFolded | 4/4 | edge_value_expansion, folded_expansion, folded_edge_recovery, folded_uniqueness |
| PathNecessityPhysical | 7/7 | edge_value_wave, grid_wave_endpoint, target_gram_symm/reflected, uniform_forces_coherence, collision_excludes_uniform, necessary_arithmetic |
| PathNecessityCollision | 5/5 | collision_excludes_forced, sign_pair_even/odd, cosine_third, collision_six |
| PathNecessityOddCollision | 4/4 | cosine_fifth, cosine_seventh, collision_15_odd, collision_21_odd |
| 小计 | **47/47** | 第3轮谱及反向链 |
| PathClassification | 3/3 | grid_sufficient, grid_classification, uniform_average_mixing_iff（CP517已核，本轮复用） |

第三轮未发现需要修改冻结定义或 theorem endpoint 的语义错误。此前英文补充仅压缩引用强制相干，现改为可独立阅读的逐式证明，明确之处与实际代码对齐。原文归属不变。

## 第4轮：全尺度正向审查（进行中）

已完成共同修正代数 S1.3 与 S2.2、S2.3.1 的短支持排除、S2.4 的条件性公式和预算检查：
- Haar 正交性使用非零实际频率及不同 ± 类；明确同一余弦平方的 1/2 来自 2v 非零；修正分子质量 T、矩 T y_v、点态下界 T−Z_H−2Σ|T y_v−M_v|。PathCorrection.correction_spec 明示这些前提，不能把抽象线性泛函声明当作 Haar 已自动满足。
- 对 FreeMoments.coeff_eq_ways/mass_count/difference_mass/ordinary_zero 及 FreeBudget 的 count0–5、Z_formula、Y_formula、independent_budget 的实际声明与证明阅读。通过最后一个圆的占据数递推 C(m+1,k)=Σ binom(k,a)^2 C(m,k−a) 对 k=0…5 独立做小规模符号代数复算，完全匹配补充稿。复算 Z,Y 和 G=T0−Z 各系数，确定 3000<Z<4210 及 G≥696，0<τ<1。该步骤不运行库中 checkers，不处理新模数或重新认证。
- S2.3.1 中短支持排除实际上不需要 even length 条件：L1≤4 ⇒ 根支持≤8；至少5项一个块，无法存在两块，混合块至少10项，单纯奇素数循环在零原点对称数组中不可能。补充稿澄清后 S2.3.4 中 central length≥5 的引用无隐藏奇偶假设。尚未完成所有复合 conductor 关系的穷尽性。
- 对 RelationCorrection.coeff_relation_sum/trial_relation_sum/uniform_of_error：注意 hS 是 length≤10 内关系集合的精确充要性前提，实际误差 M_v−M*_v 采用 Fhat(v−c) 与原稿 Fhat(c−v) 因系数反演对称而相同；含 E0 的绝对预算与 Lean 声明一致。检查 F 的最高 Laurent 长度8、乘目标长度≤10、根绝对权重≤20。系数 58464=840·36+49·576，28224=49·576；在 S2.3 关系清单成立的前提下核对 S2.4 各项常数相加、m≥27/87 的界 3132416/19683<160 和 17153920/707281<25、q25 上界392、q35 G=5397327/4913。未重新枚举 q35 的20关系、289目标或 finite checkers，E 的具体分数及类型计数保留待核。
- 改写该 S2 密度局部正性下界为 f≥(G−E)/(Z+G)≥543/9812>1/50（条件 E≤849/2；G≥696，Z<4210），使推导更直接。它不是新的全分类全域 Haar-floor 定理。
- 对四个相关模块 PathCorrection (6/6)、PathZZZZZZZFreeMoments (7/7)、PathZZZZZZZZFreeBudget (8/8)、PathZZZZZZZZZRelationCorrection (5/5) 的实际历史账本，总计26/26，hash全部吻合，原 status passed/exit0。核查的是通用代数接口，不代表逐项重验分支或全部 26 组有限扇区。

## 待续任务和边界

| 审查轮 | 状态 |
|---|---|
| 1 文献贡献定位 | CP517完成；有限查新，原文与优先权边界保留 |
| 2 模型和核心定理语义 | CP517完成 |
| 3 谱约化、反向障碍 | CP518完成（上述实际对账） |
| 4 全尺度正向与有限组 | CP518已推进，S2.3.2–3.5及S2.4类型计数/有限表、S3三分块、S4偶数分支、共26组精确有限扇区映射仍待核 |
| 5 真实网格数学 | 待 |
| 6 复现材料与许可 | 待 |
| 7 英文叙事与最终排版、全轮对账 | 待 |

生产事实不变：1209/1209、9957/9957、9984/9984，CP359投影8552/8579；CP498 independent statement/axiom gates通过，但 paranoid kernel exit143，完整增强独立认证及第三方干净源重放未完成。没有新的内核认证、CI、PDF或正式发布。新稿维持CP517全部38行数学表格，S3–S5原样保留。CP517稿件不覆盖；正式署名/排版/最终代码包交付仍待。下一轮 CP519 聚焦 S2 短关系分类穷尽性、各类型实际计数及 q25/q35 既有证据，随后 S3 三分块与 S4 偶数预算。严格冻结全部源模块和实际证据。
