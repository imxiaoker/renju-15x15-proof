[English](README.en.md)　[完整证明](exact35/README.md)　[核验记录](exact35/RESULTS.md)　[复验方法](exact35/REPRODUCE.md)　[引用](CITATION.cff)

# 15×15有禁手五子棋的最短保证胜手数

黑1落在H8时，黑方恰需35手才能保证取胜。双方每落一子计一手，第35手是黑方的第18子。

黑方有一套只看盘面的策略，无论白方怎样合法应对，都能在35手内走出恰五。白方以H9应对H8，也有一套防守能让黑方在前34手内无法获胜。两套策略对弈，黑方恰在第35手获胜。

[主定理](exact35/formal/Exact.lean)为`Renju.Lower.sharp35`。对任意自然数d，

```lean
Guaranteed d ↔ 35 ≤ d
```

`Guaranteed d`表示黑方可以先选定一套策略，保证对每种合法白应都能在d手内取胜。

完整证明工程有[中文注释版](https://github.com/imxiaoker/renju-15x15-proof/releases/download/v2.0.1/renju-15x15-proof-v2.0.1-zh.zip)和[英文注释版](https://github.com/imxiaoker/renju-15x15-proof/releases/download/v2.0.1/renju-15x15-proof-v2.0.1.zip)。两版的证明代码和数据相同，校验值见[v2.0.1](https://github.com/imxiaoker/renju-15x15-proof/releases/tag/v2.0.1)。

## 白2走H9

从黑3到黑33，黑方还可落16子。只要白方能守住这16次黑着，黑方就无法保证在第34手或之前取胜，因为第34手轮到白方。

[开局定理](exact35/formal/AfterH9.lean)还给出了白2落在H9、G8、I8或H7时的精确手数。从黑3起，黑方还需要33手才能保证取胜。这里没有把黑1和白2再算一次。

## 棋规

首着之后，双方轮流在空点落子，不交换、不停着。黑方恰五立即胜。若未成恰五，长连、四四和三三为禁手。判活三时，须有一个延伸点能形成活四，在该点落子既不当即成五，也不犯任何禁手。延伸着本身按同一规则递归判禁。白方五连或长连均胜。详见[坐标定义](exact35/formal/UpperProof/Upper/Model.lean)、[位集定义](exact35/formal/UpperProof/Upper/Spec.lean)和[禁手判定](exact35/formal/UpperProof/Upper/FoulSpec.lean)。

## 证明

| 要核对的结论 | Lean文件 |
|---|---|
| 黑方能应付全部224种白2，在35手内取胜 | [Upper.lean](exact35/formal/UpperProof/Upper.lean) |
| 白方固定走H9后，能守住接下来的16次黑着 | [Solutions.lean](exact35/formal/Proofs/Solutions.lean) |
| 同一套白方策略可以对付所有黑方盘面策略 | [FixedH9.lean](exact35/formal/Lower/FixedH9.lean) |
| 最短手数及两套策略对弈的结果 | [Exact.lean](exact35/formal/Exact.lean) |

[核验记录](exact35/RESULTS.md)列出局面覆盖、计算依赖和原始数据。[复验方法](exact35/REPRODUCE.md)说明如何从258个分卷重建证明。主定理用到`native_decide`，须信任Lean编译器和原生运行环境。

## 来源

[Peixu Yan](https://github.com/imxiaoker)完成Lean形式化。[Haoyu Pan](https://github.com/pphy96826-coder/Renju)提供H8进攻谱v80和[H9防守证书](https://github.com/pphy96826-coder/Renju/releases/tag/h9-b33-v1)。本工程将棋谱重编码，对称归并后分段核验。棋谱数据采用[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。上游检查器采用[GPL-3.0-only](https://github.com/pphy96826-coder/Renju/blob/35d8663935fb2906284708faebc438ab7c295869/LICENSE)，完整目录见[原始工程](https://github.com/pphy96826-coder/Renju/tree/35d8663935fb2906284708faebc438ab7c295869/lower)。

[上界工程v1.1.0](https://github.com/imxiaoker/renju-15x15-proof/releases/tag/v1.1.0)的证明代码和数据保存在`exact35\formal\UpperProof`。该版仍将最短手数列为未决问题。[防守谱原说明](exact35/upstream/PROOF.md)记载的是当时的C++核验。这两份文档都早于本次Lean下界证明。
