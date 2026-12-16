[中文](README.md) · [English](README.en.md)

# 连珠 35 手必胜上界的 Lean 4 证明

[Peixu Yan](https://github.com/imxiaoker) · [v1.0.0](https://github.com/imxiaoker/renju-15x15-proof/releases/tag/v1.0.0) · [引用信息](CITATION.cff)

**在 15 × 15 空盘上，黑一落在 H8，双方不交换、不停着，黑方有固定策略，能在第 35 手或之前合法成五。** 手数从黑一算起，包含白方的应手与最后一着。黑方至多落 18 子。

黑方恰五立即胜。同手若未成恰五，长连、四四和三三均为禁手。判断活三时，延伸手必须合法且不能同时成五，假三的排除需要递归检查。白方可下任一空点，五连和长连都胜。证明没有引入竞赛开局中的交换或指定着法，也没有确定最少必胜手数。

| 文档 | 内容 |
| --- | --- |
| [棋谱来源与编码](data/PROVENANCE.md) | 上游版本、数据许可、记录格式和逐边核对 |
| [Lean 验证记录](records/validation.md) | 逐组用时、公理依赖、内核重放与测试输出 |
| [独立复核报告](verification/README.md) | 原始 62 卷的复验、第二套 C++ 检查器和终局计数 |

## 形式化命题

[Upper.lean](Upper.lean) 给出同一结论的三种表述。

| 定理 | 数学含义 |
| --- | --- |
| `upper35` | `Renju.BW 35 .black 0 0`。黑方选择一手，白方每种合法应手都要覆盖，双方每落一子，剩余手数减一。 |
| `renju35` | `Renju.Game.WinWithin 35 .black 0 0`。直接按棋盘坐标、连续线段和递归禁手表述。 |
| `strategy35` | 存在只看当前黑白棋子集合的同一个黑方策略。白方即使利用全部历史，合法对局也将在不超过 35 的奇数手结束于黑方恰五。 |

```lean
import Upper
open Renju.Game

example : WinWithin 35 .black 0 0 := renju35

example :
    ∃ σ : Policy, σ 0 0 = (7,7) ∧ ∀ τ : Reply, Permitted τ →
      ∃ t, t ≤ 35 ∧ t % 2 = 1 ∧ EndsInFive σ τ [] .black 0 0 t :=
  strategy35
```

`Point` 是 `Fin 15 × Fin 15`。从左上角 A15 开始，行列都从零计数，H8 对应 `(7,7)`，索引为 112。两个自然数的二进制位分别表示黑白棋子集合。空盘写作 `0 0`。

[策略定理](Upper/Strategy.lean) 按实际落子数定义 `EndsInFive`，证明了合法白方策略存在。在双方策略、历史、行棋方和局面都给定时，`unique_length` 保证终局手数唯一。黑方策略的存在性用到经典选择，从每个可胜局面选取能以最小剩余手数取胜的一着。具体可重放的着法保存在棋谱中。

## 复现

需要 [Lean 4.36.0](lean-toolchain)、Lake 和 Python 3.10 或更高版本。除 Lean 工具链和 Python 标准库外无需其他依赖。安装工具链后，可在新解压的项目根目录离线运行。

```sh
python tools/build.py -j 4
```

脚本先核对源码和数据，再分批构建 35 组证书，最后构建 `Upper`，运行依赖审计、内核重放和回归测试。每批的输出和退出码写入 `build-logs/`。内存较小时可用 `-j 1`。Windows 下调度器会根据可用提交额度限制并发。加 `--cases-only` 可在分组计算完成后停止。

重新执行同一命令会复用已有的 `.lake` 缓存。完整重算应从未构建的解压目录开始。`book%` 在展开 Lean 源码时读取棋谱。若修改棋谱，需重建摘要和对应模块并从干净目录编译。[源码清单](records/proof.sha256) 固定了本版 57 个证明及配置文件。

已有完整构建时，可分别复查各项输出。

```sh
python tools/source_audit.py
python tools/audit_books.py
python tools/generate_cases.py --check
lake env lean tests/Use.lean
lake env lean Audit.lean
lake env leanchecker --fresh -v Upper
python tools/regress.py
```

## 证明如何覆盖白方的全部选择

1. [棋盘模型](Upper/Model.lean) 量化全部 225 个交叉点。剩余手数为零时，必胜命题为假。轮到白方时还要求存在空点，防止无棋可下被误算为黑胜。
2. [线段](Upper/Geometry.lean)、[恰五](Upper/Exact.lean)和[禁手](Upper/FoulSpec.lean)的定义与位运算裁判逐项对应。三和四按实际黑子集合去重。每次假设延伸一手都会减少尚无黑子的格数，保证递归终止。`foul_iff` 和 `bw_iff` 分别证明禁手判定及整个博弈语义的等价性。
3. [检查器](Renju/Check.lean) 在每个节点读取黑着，逐个处理显式白应，其余空点走默认后继。一个集合可表示一枚位置待定的白子。[终局引理](Upper/Finish.lean) 保证无论这枚白子和当前白应如何落下，黑方仍有可用的成五点。
4. [可靠性证明](Upper/Sound.lean) 对轮数归纳。`visit_sound` 给出 `2*n+1` 手的上界，`check_sound` 将白二之后的剩余预算定为 33 手。计算不依赖棋谱中的预存距离。[缓存等价定理](Cases/Backend.lean) 证明加速版与直接检查返回相同结果。9 组直接计算，26 组采用加速版。
5. [开局归约](Upper/Entry.lean) 拼接黑一、白二和后续策略。`fullBoard` 在 [Upper.lean](Upper.lean) 中由内核计算，核实全部 224 个白二点。35 组棋谱映射到实际方向后逐一检查，不需要假设对称变换保持禁手判定。黑三确定后，共覆盖 224 × 222 = 49,728 种白二、白四组合。

## 证明依赖

[Audit.lean](Audit.lean) 检查编译后定理的依赖、原生计算命题的类型和入口，并将嵌入的 34,133,897 字节与磁盘上的棋谱逐字节对照。通用证明和开局覆盖只依赖 Lean 常规公理 `propext`、`Classical.choice`、`Quot.sound` 的子集。三个总定理还各自依赖同一组 35 个 `native_decide` 结果，因此需信任 Lean 编译器和原生运行环境。

`leanchecker --fresh` 从空环境重放声明，把原生结果作为公理接受。要重新计算这 35 项，需从源码和证书重新构建。Python 转换器、日志和文件摘要不作为逻辑前提。

## 来源与相关工作

策略取自 [pphy96826-coder 发布的 H8 证明谱 v80](https://github.com/pphy96826-coder/Renju/blob/f19fe9375dfe5fbef5b61722b6fccf0f656913cc/README.md#L7-L9)。该项目已经给出相同规则的 35 手计算上界。这里将其网页策略重新编码，形式化棋规、证书检查器的可靠性和策略定理。棋谱按 [CC BY 4.0](data/CC-BY-4.0.txt) 提供。上游用于搜索的生成区域和 18 个固定黑着不属于本定理的前提。

[Wágner 与 Virág（2001）](https://doi.org/10.3233/ICG-2001-24104)报告了连珠先手胜。作者此前发布的[自由五子棋论文数据包 v2.1](https://zenodo.org/records/25181359)收录了 15 × 15 自由五子棋 33 手上界的证书、检查器和 Lean 形式化。自由五子棋允许黑方长连获胜且没有禁手，本项目则对连珠的恰五与禁手规则给出单独的证明。

截至 2026 年 12 月 16 日，在检索到的 GitHub、Zenodo、arXiv、OpenAlex、Crossref 和 DataCite 公开记录中，尚未发现更早以 Lean 形式化上述有禁手连珠 35 手上界的工作。检索范围不包括未公开或未被索引的成果。文件和构建时间仅记录本地验证，不能据此确定首次公开日期。

检索使用 `Renju`、`restricted Gomoku`、`35 plies`、`forbidden moves`、`Lean` 和 `formal verification` 等词，并以“连珠”“五子棋”“禁手”交叉核对。OpenAlex 用 `renju` 检索题名与摘要，返回 53 条。Zenodo 的 `renju` 关键词检索返回 34 条。两项数量均含同名及非棋类结果。GitHub 上的[七子棋形式化](https://github.com/huaxiin/huaxin_math_lab)涉及一般连珠博弈，棋盘与获胜条件均不同。
