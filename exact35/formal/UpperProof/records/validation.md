[中文](validation.md) [English](validation.en.md) [项目说明](../README.md)

# 连珠35手上界验证记录

2026年12月16日，Lean验证了[Upper.lean](../Upper.lean)中的`upper35`、`renju35`和`strategy35`。H8开局的规则和定理陈述见[项目说明](../README.md)。

## 环境与结果

运行环境为Windows x64、Lean 4.36.0（提交`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`）、Lake 5.0.0-src+611c117和Python 3.12.10。时间均为UTC+8。

| 检查项目 | 结果 | 记录 |
| --- | --- | --- |
| 棋谱重新编码与逐边比对 | 35份文件与重建结果逐字节一致，涉及1,143,863个可达非零编号 | [source-comparison.txt](source-comparison.txt) |
| 通用证明无缓存构建 | 61项Lake任务全部完成 | [clean-core.txt](clean-core.txt) |
| 策略证书计算 | 35组全部通过，按实际方向检验了224个白二点和49,728种白二、白四组合 | [cases.csv](cases.csv) |
| 最终模块构建 | Lake报告完成212项任务，完整复查命令退出码为0 | [reproduction.txt](reproduction.txt) |
| 声明及公理依赖 | 核查了525条项目定理、35个原生计算声明及34,133,897字节的嵌入棋谱 | [audit.txt](audit.txt) |
| 内核重放 | `lake env leanchecker --fresh -v Upper`退出码为0 | [replay.txt](replay.txt) |
| 规则与异常输入 | 16,008组定向及随机规则对照、18项边界及棋谱变异测试全部通过 | [regression.txt](regression.txt) |
| 定理引用 | [tests/Use.lean](../tests/Use.lean)导入`Upper`，用`#check`检查三个定理的类型，验证两个引用示例，并用`#print axioms`列出六个通用结果的公理依赖 | [use.txt](use.txt) |

[proof.sha256](proof.sha256)记录57个证明、审计和配置文件的摘要。棋谱摘要及转换步骤见[校验清单](../data/SHA256SUMS)和[数据来源](../data/PROVENANCE.md)。

## 构建与计时

**证书计算**　35组计算从20:58:02到21:44:01，共45分59秒。首批部分任务因内存不足中止，调低并发后分批重算通过。[cases.csv](cases.csv)只列每组最终成功的构建。`setup_local`和`olean_local`分别记录配置文件和编译产物的最后写入时间，差值为单组耗时的近似值。Lake计时可能包含等待同批任务的时间。

**通用证明**　在无编译缓存的副本中单独构建通用模块。

```sh
lake build Renju:shared Cases.Backend:dynlib Upper.Entry Upper.Strategy
```

**最终复查**　21:44:04至21:46:35，复用已完成的35组计算，构建总定理并执行依赖审计、内核重放及回归测试，共2分31秒。[audit.txt](audit.txt)和[replay.txt](replay.txt)摘自[完整输出](reproduction.txt)。

```sh
python tools/build.py -j 4 --group 4 --logs logs/release
```

## 公理依赖与重放范围

[Audit.lean](../Audit.lean)用`#print axioms`列出三个总定理的依赖。三者共用`propext`、`Classical.choice`、`Quot.sound`和35个`native_decide`结果，每份棋谱对应一个结果。包括白二覆盖定理在内的16个关键结果只依赖前三项常规公理的子集。

`leanchecker --fresh`从空环境重放声明，将这35个原生计算结果作为公理接受，不重新求值。这些计算需要信任Lean编译器和原生运行环境。
