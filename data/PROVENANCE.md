[中文](PROVENANCE.md) · [English](PROVENANCE.en.md) · [项目说明](../README.md)

# H8 证明谱 v80 的来源与编码

## 原始策略与许可

[pphy96826-coder / Renju](https://github.com/pphy96826-coder/Renju) 发布的「H8 证明谱 v80」是本项目的策略来源。所用版本为 [f19fe9375dfe5fbef5b61722b6fccf0f656913cc](https://github.com/pphy96826-coder/Renju/tree/f19fe9375dfe5fbef5b61722b6fccf0f656913cc)。本目录的数据沿用 [知识共享署名 4.0 国际许可协议（CC BY 4.0）](https://creativecommons.org/licenses/by/4.0/)，详见[许可全文](CC-BY-4.0.txt)和[原项目署名与授权](https://github.com/pphy96826-coder/Renju/blob/f19fe9375dfe5fbef5b61722b6fccf0f656913cc/README.md)。

上游的[策略编译器](https://github.com/pphy96826-coder/Renju/blob/f19fe9375dfe5fbef5b61722b6fccf0f656913cc/viewer/README.md)将 62 卷原始证书编译为网页策略。本项目从网页提取 JSON 开局表，解压策略文件，按白二落点选取可达子图，重排记录并重新编码地址，省去原有的手数标注。打包和逐边比对均从已发布的网页策略开始，期间不执行网页脚本或上游程序，也不重放 62 卷原始证书。

| 上游输入 | SHA-256 |
| --- | --- |
| [docs/index.html](https://github.com/pphy96826-coder/Renju/blob/f19fe9375dfe5fbef5b61722b6fccf0f656913cc/docs/index.html) | `0e2b0735f3e105faad7864e5977238630791d373d7a0bf861f3267c3d1c550bd` |
| [docs/strategy.h8](https://github.com/pphy96826-coder/Renju/blob/f19fe9375dfe5fbef5b61722b6fccf0f656913cc/docs/strategy.h8) | `3a0a52e8db9bac70dc1073d5ccc5c5bb8696743edba8b2802e1f8ed25aa709b7` |
| `strategy.h8` 解压后共 26,080,359 字节 | `21f0c8b18f43e6bc501d577aded789bfed6b76fa2b10842db0ae056f8e1b6081` |

## 棋谱与落点覆盖

黑一固定在 H8。白二、黑三、白四分别指全局第 2、3、4 手。[index.csv](index.csv) 按 35 个白二代表点列出黑三应着、文件大小、记录数及摘要。35 份棋谱共 34,133,897 字节，计 2,072,698 条记录，其中 35 条是各文件新增的黑三根节点。单个文件内的分支可共享后继，同一上游记录也可出现在多个文件中。

上游策略共 1,148,137 项。编号 0 表示黑方下一手可立即取胜。从各代表点对应的白四分支可抵达 1,143,863 个不同的非零编号，其余 4,273 项未使用。

[orientations.csv](orientations.csv) 记录 224 个实际白二落点各自的代表点、方向码和黑三应着。方向码的最低三位从低到高依次控制行列互换、左右镜像、上下镜像。若多个方向把代表点映射到同一白二，选取最小方向码。该方向同时确定黑三，并沿用至终局。14 类各有 4 个方向，21 类各有 8 个方向。黑三后尚有 222 个空点，合计覆盖 224 × 222 = 49,728 种白二和白四组合。检查器按各方向在实际棋盘上验证着法，无需假定对称变换保持禁手判定。

[SHA256SUMS](SHA256SUMS) 收录 35 份二进制文件、索引和许可文本的摘要。清单本身的 SHA-256 为 `d8aeba32e4a2f25aa2b75565e3f68541ae47129d02f3b3706b6263bddf577fab`。

## 二进制格式

棋盘从左上角逐行编号，A15 为 0，H8 为 112，O1 为 224。文件的第 0 字节填零，黑三根节点从字节偏移 1 开始。所有地址均为相对于文件开头的三字节无符号小端整数。

| 记录字段 | 字节数 | 含义 |
| --- | ---: | --- |
| 黑着 | 1 | 黑棋落点编号 |
| 例外数 `n` | 1 | 单独列出的白应数量 |
| 默认地址 | 3 | 未列出的合法白应共用的后继 |
| 例外表 | `4 × n` | 每项含一个字节的白应编号和三个字节的后继地址 |

根节点的例外表从偏移 6 开始，列出全部 222 个白四落点，其后第一条记录从偏移 894 开始。非零地址指向黑着记录。默认地址为 0 时，检查器须确认在每个剩余的合法白应之后，黑方均能立即成五。

## 复核方法

在项目根目录运行以下命令。Python 3.10 及以上版本的标准库即可完成本地棋谱、Lean 案例文件和工作量估计的复核，无需上游仓库。

```sh
python tools/audit_books.py
python tools/generate_cases.py --check
python tools/estimate_cases.py
```

[forecast.csv](forecast.csv) 按各类所有方向的估计访问总数降序排列。估计将各条显式白应视为可下，并忽略后续白应可能排除先前白子候选点的影响。全盘估计有 483,450,352 次访问，约为 A15 四个方向总数的 93.68 倍。

如需与上游比对，可将指定版本检出至相邻目录 `../upstream-renju`。

```sh
git clone https://github.com/pphy96826-coder/Renju.git ../upstream-renju
git -C ../upstream-renju checkout --detach f19fe9375dfe5fbef5b61722b6fccf0f656913cc
python tools/pack_books.py ../upstream-renju --check
python tools/audit_books.py --source ../upstream-renju
```

`pack_books.py` 按上游编号排列可达记录，逐字节比对重新生成的文件。`audit_books.py` 独立解析文件，核对记录边界和地址，再从每份棋谱的 222 个白四分支出发，逐项比对黑着、白应和后继。两项检查均已通过。[比对记录](../records/source-comparison.txt)中的 `<upstream>` 指固定提交对应的上游仓库根目录，即上例的 `../upstream-renju`。

要更新棋谱或 Lean 案例文件，分别运行 `pack_books.py` 或 `generate_cases.py` 并去掉 `--check`。修改输入后应在无旧缓存的目录重新编译相应案例。

## 数据与证明

[`book%`](../Renju/Embed.lean) 在 Lean 展开时把棋谱编码为字符串字面量，再将解码结果与原文件逐字节核对。[检查器](../Renju/Check.lean) 仍将字节、地址和方向视为待验证的输入。原策略对黑方另设的固定着和生成范围不属于上界定理的规则。

上界的逻辑依据是检查器的可靠性证明及各份证书的计算结果。数据转换程序、文件摘要、原手数标注和访问数估计均不参与推导。证书计算使用 `native_decide`，需信任 Lean 编译器和原生运行环境。详见[验证记录](../records/validation.md)。
