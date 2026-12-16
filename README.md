[中文](README.md) [English](README.en.md)

# 连珠35手必胜上界的Lean 4证明

[Peixu Yan](https://github.com/imxiaoker) [正式版v1.1.0](https://github.com/imxiaoker/renju-15x15-proof/releases/tag/v1.1.0) [引用信息](CITATION.cff)

AI智能体参与了本Lean形式化证明代码的编写。

**在15×15空盘上，黑一落在H8，双方不交换、不停着。黑方有一套固定策略，无论白方如何合法应对，都能在第35手或之前恰五获胜。** 双方每落一子计一手，黑方至多落18子。35手是否最优仍未确定。

黑方恰五立即胜。若未成恰五，长连、四四和三三均为禁手。活三须能合法延伸为活四，且延伸手不能同时成五。延伸手的合法性按同一规则递归判定。白方可下在任一空点，五连或长连均胜。

| 文档 | 内容 |
| --- | --- |
| [棋谱来源与编码](data/PROVENANCE.md) | 上游版本、数据许可、记录格式和逐边核对 |
| [Lean验证记录](records/validation.md) | 逐组用时、公理依赖、内核重放与测试输出 |
| [独立复核报告](verification/README.md) | 原始62卷的复验、第二套C++检查器和终局计数 |

## 形式化命题

[Upper.lean](Upper.lean)给出同一结论的三种表述。

| 定理 | 数学含义 |
| --- | --- |
| `upper35` | `Renju.BW 35 .black 0 0`。黑方选择一手，须覆盖白方所有合法应手。每落一子，剩余手数减一。 |
| `renju35` | `Renju.Game.WinWithin 35 .black 0 0`。直接按棋盘坐标、连续线段和递归禁手表述。 |
| `strategy35` | 存在一套只看当前棋盘的黑方策略。即使白方根据全部历史应对，黑方也能在某个奇数手恰五获胜，最迟不超过第35手。 |

```lean
import Upper
open Renju.Game

example : WinWithin 35 .black 0 0 := renju35

example :
    ∃ σ : Policy, σ 0 0 = (7,7) ∧ ∀ τ : Reply, Permitted τ →
      ∃ t, t ≤ 35 ∧ t % 2 = 1 ∧ EndsInFive σ τ [] .black 0 0 t :=
  strategy35
```

`Point`是`Fin 15 × Fin 15`。从左上角A15开始，行列都从零计数，H8对应`(7,7)`，索引为112。两个自然数的二进制位分别表示黑白棋子集合。空盘写作`0 0`。

[策略证明](Upper/Strategy.lean)按实际落子数定义`EndsInFive`，并证明合法白方策略存在。给定双方策略、历史、行棋方和局面，`unique_length`保证终局手数唯一。证明用经典选择在各可胜局面选取所需手数上界最小的着法。复盘时可直接读取棋谱中的着法。

## 复现

安装[Lean 4.36.0](lean-toolchain)（含Lake）和Python 3.10或更高版本后，在新解压的项目根目录运行以下命令。构建可离线完成，Python脚本只用标准库。

```sh
python tools/build.py -j 4
```

脚本先核对源码和棋谱，分批构建35组证书，再构建总定理并执行依赖审计、内核重放及回归测试。日志与退出码保存在`build-logs/`。内存较小时可用`-j 1`。Windows下脚本会根据可用提交额度限制并发。`--cases-only`可单独构建证书模块。

重复运行会复用`.lake`缓存。`book%`在编译时读取棋谱，修改棋谱后须更新摘要和对应的案例模块，再从干净目录构建。

<details>
<summary>完整构建后的分项复查命令</summary>

```sh
python tools/source_audit.py
python tools/audit_books.py
python tools/generate_cases.py --check
lake env lean tests/Use.lean
lake env lean Audit.lean
lake env leanchecker --fresh -v Upper
python tools/regress.py
```

</details>

## 证明如何覆盖白方的全部选择

1. [棋盘模型](Upper/Model.lean)涵盖225个交叉点。剩余手数为零时，必胜命题为假。轮到白方时，棋盘上须有空点。
2. [线段](Upper/Geometry.lean)、[恰五](Upper/Exact.lean)和[禁手](Upper/FoulSpec.lean)的定义与位运算裁判逐项对应。三和四按实际黑子集合去重。每次假设延伸一手都会减少尚无黑子的格数，保证递归终止。`foul_iff`和`bw_iff`分别证明禁手判定及整个博弈语义的等价性。
3. [检查器](Renju/Check.lean)在每个节点读取黑着，逐个处理显式白应，其余空点走默认后继。一个集合可表示一枚位置待定的白子。[终局引理](Upper/Finish.lean)保证无论这枚白子和当前白应如何落下，黑方仍有可用的成五点。
4. [可靠性证明](Upper/Sound.lean)对轮数归纳。`visit_sound`给出`2*n+1`手的上界，`check_sound`将白二之后的剩余手数定为33。检查器沿分支逐轮扣减手数。[缓存等价定理](Cases/Backend.lean)证明直接检查和加速检查的结果一致。9组直接计算，26组采用加速版。
5. [开局归约](Upper/Entry.lean)将黑一、白二与后续策略拼接起来。Lean内核在[Upper.lean](Upper.lean)中计算`fullBoard`，核实全部224个白二落点。检查器将35组棋谱映射到实际棋盘，按各个方向逐一验着。每个白二对应一手黑三，此后白四有222个落点，共计224×222=49,728种组合。

## 证明依赖

三个总定理除Lean常规公理外，还依赖同一组35个`native_decide`结果。这些计算需要信任Lean编译器和原生运行环境。`leanchecker --fresh`重放声明时将这些结果作为公理接受。要重算全部证书，请从干净目录构建。公理清单和[审计程序](Audit.lean)的输出见[验证记录](records/validation.md)。

## 来源与相关工作

[pphy96826-coder的H8证明谱v80](https://github.com/pphy96826-coder/Renju/blob/f19fe9375dfe5fbef5b61722b6fccf0f656913cc/README.md#L7-L9)给出了同一规则下的35手计算上界。本项目将网页策略重新编码，在Lean中形式化连珠规则，证明证书检查器的可靠性和黑方必胜策略的存在性。棋谱采用[CC BY 4.0](data/CC-BY-4.0.txt)许可。

[Wágner与Virág（2001）](https://doi.org/10.3233/ICG-2001-24104)报告了连珠先手胜。作者此前的[15×15自由五子棋Lean证明](https://zenodo.org/records/25181359)给出33手上界，所用规则允许黑方长连获胜且没有禁手。
