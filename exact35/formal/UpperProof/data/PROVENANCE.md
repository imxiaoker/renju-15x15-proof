[中文](PROVENANCE.md) [English](PROVENANCE.en.md) [项目说明](../README.md)

# H8证明谱v80的来源与编码

## 原始策略与许可

本项目使用[pphy96826-coder发布的H8证明谱v80](https://github.com/pphy96826-coder/Renju)，固定版本为[f19fe9375dfe5fbef5b61722b6fccf0f656913cc](https://github.com/pphy96826-coder/Renju/tree/f19fe9375dfe5fbef5b61722b6fccf0f656913cc)。棋谱数据沿用[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)许可，详见[许可全文](CC-BY-4.0.txt)及[上游署名与授权](https://github.com/pphy96826-coder/Renju/blob/f19fe9375dfe5fbef5b61722b6fccf0f656913cc/README.md)。

上游[策略编译器](https://github.com/pphy96826-coder/Renju/blob/f19fe9375dfe5fbef5b61722b6fccf0f656913cc/viewer/README.md)将62卷原始证书编译为网页策略。打包与逐边比对直接读取网页的JSON开局表和压缩策略文件。打包时按白二代表点提取可达子图，重排记录、重编地址并去掉原手数标注。原始62卷的重放见[独立复核报告](../verification/README.md)。

| 上游输入 | SHA-256 |
| --- | --- |
| [docs/index.html](https://github.com/pphy96826-coder/Renju/blob/f19fe9375dfe5fbef5b61722b6fccf0f656913cc/docs/index.html) | `0e2b0735f3e105faad7864e5977238630791d373d7a0bf861f3267c3d1c550bd` |
| [docs/strategy.h8](https://github.com/pphy96826-coder/Renju/blob/f19fe9375dfe5fbef5b61722b6fccf0f656913cc/docs/strategy.h8) | `3a0a52e8db9bac70dc1073d5ccc5c5bb8696743edba8b2802e1f8ed25aa709b7` |
| `strategy.h8`解压后共26,080,359字节 | `21f0c8b18f43e6bc501d577aded789bfed6b76fa2b10842db0ae056f8e1b6081` |

## 棋谱与落点覆盖

黑一固定在H8。白二、黑三、白四分别指全局第2、3、4手。[index.csv](index.csv)按35个白二代表点列出黑三应着、文件大小、记录数及摘要。35份棋谱共34,133,897字节，计2,072,698条记录，其中35条是各文件新增的黑三根节点。单个文件内的分支可共享后继，同一上游记录也可出现在多个文件中。

上游策略共1,148,137项。编号0表示黑方下一手可立即取胜。从各代表点对应的白四分支可抵达1,143,863个不同的非零编号，其余4,273项未使用。

[orientations.csv](orientations.csv)列出224个白二落点各自的代表点、方向码和黑三应着。方向码最低三位从低到高依次控制行列互换、左右镜像和上下镜像。若有多个方向可将代表点映射到同一白二，取最小方向码。该方向确定黑三并沿用至终局。14类各有4个方向，21类各有8个方向。黑三后有222个空点，共覆盖224×222=49,728种白二、白四组合。

[SHA256SUMS](SHA256SUMS)收录35份二进制文件、索引和许可文本的摘要。清单本身的SHA-256为`d8aeba32e4a2f25aa2b75565e3f68541ae47129d02f3b3706b6263bddf577fab`。

## 二进制格式

棋盘从左上角逐行编号，A15为0，H8为112，O1为224。文件的第0字节填零，黑三根节点从字节偏移1开始。所有地址均为相对于文件开头的三字节无符号小端整数。

| 记录字段 | 字节数 | 含义 |
| --- | ---: | --- |
| 黑着 | 1 | 黑棋落点编号 |
| 例外数`n` | 1 | 单独列出的白应数量 |
| 默认地址 | 3 | 未列出的合法白应共用的后继 |
| 例外表 | `4 × n` | 每项含一个字节的白应编号和三个字节的后继地址 |

根节点的例外表从偏移6开始，列出全部222个白四落点，其后第一条记录从偏移894开始。非零地址指向黑着记录。默认地址为0时，检查器须确认在每个剩余的合法白应之后，黑方均能立即成五。

## 复核方法

在项目根目录运行以下命令，核对棋谱、检查Lean案例文件并估算工作量。脚本只用Python 3.10或更高版本的标准库。

```sh
python tools/audit_books.py
python tools/generate_cases.py --check
python tools/estimate_cases.py
```

[forecast.csv](forecast.csv)按各类所有方向的预计访问次数之和降序排列。估算时将显式白应均视为可下，忽略后续白应对先前白子候选点的排除，预计共访问483,450,352次。

与上游比对时，将固定版本检出到相邻目录`../upstream-renju`。

```sh
git clone https://github.com/pphy96826-coder/Renju.git ../upstream-renju
git -C ../upstream-renju checkout --detach f19fe9375dfe5fbef5b61722b6fccf0f656913cc
python tools/pack_books.py ../upstream-renju --check
python tools/audit_books.py --source ../upstream-renju
```

`pack_books.py`按上游编号排列可达记录，逐字节核对重建文件。`audit_books.py`独立解析记录边界和地址，从每份棋谱的222个白四分支逐边核对黑着、白应与后继。[比对记录](../records/source-comparison.txt)中的`<upstream>`指上游仓库根目录。

更新棋谱或Lean案例时，分别去掉`pack_books.py`或`generate_cases.py`命令中的`--check`，重新生成文件后从干净目录构建。

## 棋谱如何进入Lean

[`book%`](../Renju/Embed.lean)在展开源码时将棋谱嵌入字符串字面量，解码后与原文件逐字节核对。[检查器](../Renju/Check.lean)按记录地址和棋盘方向读取着法，逐步检验策略。证书计算及公理依赖见[验证记录](../records/validation.md)。
