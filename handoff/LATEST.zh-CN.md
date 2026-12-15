# PathUAM 最新交接入口 — CP441
日期：2026-12-15。此文件是实际状态快照，不是认证结论。下一轮开始先重新查询所有在途 run/artifact，再做任何提交。

## 交接顺序（每次对话均执行）
1. 读取本文件、对应 checkpoint 日志和机器可读 runs.json；按 run ID / job ID / commit SHA 对账。完成的历史任务可能有尚未回收成果；先回收后开发，禁止按旧叙述猜测。
2. 原始认证主线优先检查；仍运行则不重启、不取消、不改源码。完成或失败后读取真实日志，确认最新持久化模块精确数量及错误原因。中途 runner 日志可能不可读；不能用 artifact 体积推算数量。
3. 优化分支先核查已有送审任务，消除实际报错后继续。禁止重复送审相同候选；分开记录独立精确计算、候选证明、已认证定理与最终完整账本。
4. 轮末更新本入口和 runs.json，并新增 CPxxx.md；有实质进展归档源码 commit、完整 run ID、artifact ID / digest、验证结果、未完成义务及下一步。无新结果也要记录查询状态，避免新对话重复检查已回收工作。
5. 归档使用独立 handoff/pathuam-latest 分支，提交消息加 [skip ci]；不要为了写日志触发生产验证。只追加日志，不覆盖旧日志。每轮报告归档提交链接。分支更新要核查当前 head，避免覆盖他人工作。

## 冻结主线
- 原始声明 8552，原根目标 8579；最终源码 1209 模块、9957 模块目标、9984 根目标。Lean 4.36.0 commit 611c117b。
- CP417 原始最终分类前置核验成功：49354211306，head f20f5d9654491446ad9dbdcb5b1ec89520eac33f。不是全新完整认证。
- CP430 生产分支 formalization/final-fresh-cp402，head b93346320ace596210d83d828cf9fb41a071fbae，run 49463944926，verify job 152267676958。679模块恢复成功，切片1–7均通过并保存，切片8执行中；44切片、单 worker、360秒调度窗、3600秒模块超时。不要手动 rerun 旧任务。
- 最新保存 slice7 artifact 16846708304，sha256 a15e55f3eedb2a371f423897df5be5935e2a5f8ae8862bbe326405baf7b5f5a5，原始 lineage 49367255841-1。CP439 实际恢复 slice6 = 734/1209（较679新增55，60.71%）；slice7 精确数量待 CP440 RESTORED 日志，禁止推算。
- 之前 CP425 run 49440846881 持久化679/1209，最终失败是未完成全量账本，不是 Lean 数学失败。3-worker 路线有 runner 中断历史；不要无证据重启并行。保持当前认证链、固定 verifier SHA256 13c14fc28f1cffa26c6bc7c1fa36765fb3f2fa4923e4ebd7def0e92b654f75b9。
- 独立 CP359 账本与七轮论文审查均未结项；最终发布待定。禁止 sorry/admit/自设公理/native_decide。允许公理 propext、Classical.choice、Quot.sound。

## 优化线路（与生产隔离）
- CP432 DAG 静态分析成功，679基线剩余530，447就绪，8层；artifact 16844658526。理论调度模拟不是实测。
- CP433 统一源码导出成功，artifact 16845725191，run 49466506915，447730 Lean 行 / 30523648 bytes，CI原型220行。无项目缓存。保留该包，禁止重复历史补丁重放；artifact 可能过期，发布前需永久归档。
- CP434 安全恢复通过，run 49466945367，artifact 16844599715，slice2 精确692模块。剩517，435就绪；四路理论负载109/109/108/109。尚未部署跨 runner 合并。
- CP435 原型通过，run 49468144711，artifact 16845571578，sum_partition / checked_on_used 标准公理；29组词法模板涉及318模块。26个Coeff模块282895行；102个LocalRows模块58434行。勿将词法重复当证明等价。
- CP436 独立精确计算367/367，26扇区，36偏置模式，817共享状态，最高四次多项式；原10384私有递归证明、367 key proofs、16470 transfer proofs、4108 interval_cases、94203 decide +kernel。run 49468683248 / artifact 16845298733。sparse_sum 通过；eval_step 和 ranked_sound 失败，未认证；CP437已修复候选。
- CP437 run 49469067519 / job 152284583520，head 77f1199a6fe3021dff75c7f4587a08477fd9b75d。实际成功，七项定理全部通过：eval_step、ranked_sound、sparse_sum、step_exact、zero_move、nonzero_move、move_to_zero；仅标准公理，无 sorryAx。artifact 16845572434 / sha256 8fe43ddb014aa78b7185919dc9a4e871995a5a8d39845105e27397982e2f2065。CP437 RESTORED 728。此前失败已闭合，禁止重复开发。
- CP438 新候选：optimization/cp438-symbolic-equivalence，commit 0a21bfd4c7c9328fcac8b8ce25f8af8fe672b170，verification/optimization/CP438Polynomial.lean。定义无维数符号多项式递归，统一 moveRank 转移；候选 read_eval 通过对 word 归纳连接原 iScaledRead。未编译，[skip ci]，依赖 CP437Bridge.step_exact。CP437 已通过；CP439 已提交独立审核，不改候选 Lean 源码。还需证明剪枝、有限支持/模式与直方图桥接、证书检查器正确性及实际编译性能，不可提前声称压缩率。

- CP439 实际送审 commit 8cc3d42117584606a4bf0682e41210075cd55a08，branch optimization/cp438-symbolic-equivalence，run 49470067656，实际失败，原因是 CP437Bridge.lean 导入 PathUAM.PathEvenFiniteInteger 时 LEAN_PATH 根目录优先导致 .olean 查找错误；尚未进入三个新定理认证。仅为 import 重新编译 CP437Bridge.olean（上次未持久化该 olean），再编译 CP438Polynomial.lean；不重跑其他已认证模块。恢复生产 slice6 以同时核实精确模块数量。配套算术 CI run 49470067598 不算 Lean 认证。三项新目标 transfer_compressed、eval_count、read_eval 未实际送入 Lean；artifact 16846207378 / sha256 23897362d1a860a50c353a767d3ab572882c7b862ec17311cc84e1fad294c244。实际恢复734模块。CP440 修复环境，不改数学候选。
 
- CP440 修复提交 4b8155c465abe024f2b0fbd90fbd2c2bcfd291df，branch optimization/cp438-symbolic-equivalence，run 49471243755，当前 in_progress。只修改 .github/workflows/cp439-symbolic.yml：fresh-certification/build 优先，新增独立 prototype-build，CP437Bridge.olean 和 CP438Polynomial.olean 输出至该目录，纳入 artifact；恢复 slice7 并核实精确数量。配套算术 CI 49471243762 不算 Lean 认证。未改数学源码，未重复生产认证。
 
- CP441 对账：CP440 run 49471243755/job 152291891268 恢复步骤通过，Lean/Mathlib setup 仍运行；尝试读取真实日志返回 BlobNotFound (05:29:42Z)。两次状态查询均未见新结果，不重复提交。生产 run 49463944926 第8切片仍运行，最新持久化仍 slice7，精确下限734/1209。未修复未观察到的错误。
- CP441 静态证明规划（未提交 Lean 候选、非认证）：有效非零模式 p 的约束为全部正数、长度 r≤n、最大值≤K。证明 compressedHist n r (count p) 与补 n-r 个零后的 iCounts 一致。剪枝可直接复用原 read_outside / scaledRead_exact / scaledRead_cast，仅需实际合法直方图求值为零；不必先证明所有非法状态的多项式恒为零。递归检查器应对 n=r 的零坐标转移使用零乘数保护，对正坐标只遍历正重数支撑集；保留 b=true 且 d=false 的偏置分支。候选证书使用按 word 长度严格递减的 DAG，逐项检查转移、权重和局部等式，不能信任 Python 生成值。这个设计尚未形式化，须等 read_eval 真实结果再实施。

## 下一轮 CP442
读取三份交接文件，回收 CP440 run 49471243755/job 152291891268 实际结果、CP440 RESTORED 精确数量及生产最新持久化成果。若 read_eval 通过，冻结并推进有效直方图桥接与剪枝，按 CP441 设计避免过强的非法状态义务；若失败仅修实际错误。若仍运行不重复送审。保留8552冻结声明、独立账本及七轮论文审查，轮末更新三个交接文件。[skip ci]。
