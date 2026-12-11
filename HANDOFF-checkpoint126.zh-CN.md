# PathUAM checkpoint-126 handoff（命名空间审计修正版）

**归档分支：** `formalization/archive-checkpoint126-fixed`  
**冻结源提交：** `b14266cae00be1864db2416bfee60313c2ce9d8a`（`formalization/lean-baseline`）  
**验证工作流：** [Actions #48788466903](https://github.com/Quantum4242/path-uniform-mixing-classification/actions/runs/48788466903)

## 1. 归档组成

本分支冻结 checkpoint-126 候选的修正版源码与工作流。源码仍按原有分层保存，没有重复上传已归档的证明文件：

- checkpoint-75：冻结基线，75 个已认证模块；
- checkpoint-109：39 个候选模块，保存在 `formalization/archive-checkpoint109` 的 ZIP 归档中，由验证工作流恢复；
- checkpoint-126：16 个新增候选模块，保存在本分支的分片 overlay 中。

组装后的候选规模为 **125 个 Lean 模块、848 个模块级审计目标、875 个聚合审计目标**。相对 checkpoint-75，新增 50 个模块和 416 个审计目标。

## 2. 本轮修复

原组装脚本将 `#print axioms` 后的短名称跨模块全局比较，错误地把不同命名空间中的同名定理视为重复。例如：

- `PathUAM.PureAxisCases.fold_multiple`
- `PathUAM.CentralPureTransport.fold_multiple`

它们是两个不同的 Lean 声明。修复后的工作流在组装前读取每个源文件唯一的 `PathUAM.*` 命名空间，并将所有新增审计目标转成完整名称，再生成模块级清单和聚合审计入口。

本修复只改变审计目标的命名与组装，不改变任何定理陈述或证明主体。checkpoint-75 的 75 个模块、432 条模块级审计记录及 459 条聚合审计记录保持冻结。

## 3. 当前验证状态

- 冻结基线校验：通过。
- checkpoint-109 归档检出：通过。
- checkpoint-126 overlay 解码与校验：通过。
- 命名空间限定步骤：通过。
- 125 / 848 / 875 候选清单组装：通过。
- 独立精确算术工作流：通过。
- 全新 Lean 4.36.0 编译及逐项命名公理审计：**正在运行**。以链接中的 Actions 最终结果为准。

候选源码不能提前计入内核认证。只有 125 个模块及聚合入口全部通过编译和命名公理审计，才可将本批计为完成。审计允许的标准公理为 `propext`、`Classical.choice`、`Quot.sound`；审计器拒绝被审计声明依赖 `sorryAx`。

## 4. 进度口径（归档时）

| 指标 | 已认证 | 候选总量 | 完成比例 |
|---|---:|---:|---:|
| Lean 模块 | 75 | 125 | 60.0% |
| 模块级审计目标 | 432 | 848 | 50.9% |
| 聚合审计目标 | 459 | 875 | 52.5% |

新增的 50 个模块已进入全量编译审计，但尚未计入已认证数。

## 5. 恢复与继续工作

1. 首先查询 Actions #48788466903 的最终状态，不要为了查看进度重复触发 CI。
2. 若通过，确认 125 个模块与聚合入口共 126 份编译/审计输出全部成功，然后更新本文件中的进度与最终结果。
3. 若失败，先读取工作流 artifact 中的 `checkpoint126-build.log`、`audit/status.json` 和各模块日志；汇总所有独立失败后一次性修复，再提交成熟批次。
4. 继续限定在原论文 PathUAM 证明范围内，不重做已完成论证。
5. 严格禁止 `sorry`、`admit`、自设公理和 `native_decide`；使用 Lean 4.36.0；区分独立精确计算、Lean 编译和内核公理审计。

本分支是研究交接归档，不代表论文已通过同行评审，也不代表全量 Lean 认证已经完成。
