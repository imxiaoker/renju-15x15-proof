[中文](validation.md) · [English](validation.en.md) · [项目说明](../README.md)

# 连珠 35 手上界验证记录

2026-12-16，[Upper.lean](../Upper.lean) 中的三个定理均通过 Lean 编译。`upper35` 以剩余手数递归表述上界，`renju35` 使用棋盘坐标和禁手规则，`strategy35` 给出同一黑方策略对任意合法白方策略的获胜保证。

棋盘为 15 × 15，黑一固定 H8，黑方有禁手，双方不交换、不停着。35 手计入双方落子，包含首手和终局一手。证明未确定最短必胜手数，也未涉及其他开局协议。

## 环境与结果

运行环境为 Windows x64、Lean 4.36.0（提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`）、Lake 5.0.0-src+611c117 和 Python 3.12.10。时间均为 UTC+8。

| 检查项目 | 结果 | 记录 |
| --- | --- | --- |
| 棋谱重新编码与逐边比对 | 35 份文件与重建结果逐字节一致，涉及 1,143,863 个可达非零编号 | [source-comparison.txt](source-comparison.txt) |
| 通用证明无缓存构建 | 61 项 Lake 任务全部完成 | [clean-core.txt](clean-core.txt) |
| 策略证书计算 | 35 组全部通过，按实际方向检验了 224 个白二点和 49,728 种白二、白四组合 | [cases.csv](cases.csv) |
| 最终模块构建 | Lake 报告完成 212 项任务，完整复查命令退出码为 0 | [reproduction.txt](reproduction.txt) |
| 声明及公理依赖 | 核查了 525 条项目定理、35 个原生计算声明及 34,133,897 字节的嵌入棋谱 | [audit.txt](audit.txt) |
| 内核重放 | `lake env leanchecker --fresh -v Upper` 退出码为 0 | [replay.txt](replay.txt) |
| 规则与异常输入 | 16,008 组定向及随机规则对照、18 项边界及棋谱变异测试全部通过 | [regression.txt](regression.txt) |
| 定理引用 | [tests/Use.lean](../tests/Use.lean) 导入 `Upper`，用 `#check` 检查三个定理的类型，验证两个引用示例，并用 `#print axioms` 列出六个通用结果的公理依赖 | [use.txt](use.txt) |

[proof.sha256](proof.sha256) 记录了 57 个文件的摘要，涵盖证明源码、审计程序和构建配置。棋谱摘要及转换步骤见 [SHA256SUMS](../data/SHA256SUMS) 和[数据来源](../data/PROVENANCE.md)。比对记录中的 `<upstream>` 指固定提交对应的上游仓库根目录，例如 `../upstream-renju`。

## 构建与计时

**证书计算**　主项目从 20:58:02 至 21:44:01 完成全部 35 组计算，首尾相距 45 分 59 秒。首批部分任务因内存压力中止，随后按剩余可提交内存调节并发量，分批重算，所有中止项均已通过。[cases.csv](cases.csv) 仅列最终成功的构建。`setup_local` 和 `olean_local` 分别取自对应配置文件与编译产物的最后写入时间，两者之差近似表示单组耗时。Lake 报告的时间可能包含等待同批其他任务的时间。

**通用证明**　另在不带编译缓存的副本中执行以下命令，仅重建通用部分。35 组证书计算均在主项目内完成。

```sh
lake build Renju:shared Cases.Backend:dynlib Upper.Entry Upper.Strategy
```

**最终复查**　21:44:04 至 21:46:35，以下命令复用已完成的 35 组计算，构建总定理并运行依赖审计、内核重放和回归测试。此时段不含从零计算棋谱的时间。[audit.txt](audit.txt) 与 [replay.txt](replay.txt) 摘自这次运行的[完整输出](reproduction.txt)。

```sh
python tools/build.py -j 4 --group 4 --logs logs/release
```

## 公理依赖与重放范围

[Audit.lean](../Audit.lean) 检查编译后的声明，并通过 `#print axioms` 列出三个最终定理的公理依赖。三者依赖集合相同，均为 `propext`、`Classical.choice`、`Quot.sound` 和 35 条 `native_decide` 计算结果，每份棋谱一条。包括白二覆盖定理在内的 16 个关键结果只依赖前三项常规公理的子集。

`leanchecker --fresh` 从空环境重放声明，将这些原生计算结果作为公理接受，重放期间不重新求值。因此证书计算仍需信任 Lean 编译器和原生运行环境。回归测试、数据转换程序和运行日志均不参与逻辑推导。
