[English](RESULTS.en.md)　[项目说明](README.md)　[复验方法](REPRODUCE.md)

# 核验记录

空盘定理于北京时间2026年12月20日22:52通过内核重放。核验环境为Windows x64和Lean 4.36.0。

[Exact.lean](formal/Exact.lean)和[AfterH9.lean](formal/AfterH9.lean)给出两种起算方式。前者证明空盘起算恰需35手，后者证明白2走H9、G8、I8、H7中任一点后恰需再走33手。两者都固定黑1走H8。

## 白方怎样守到黑33

H8和H9都在H列。黑3有223个空点，其中13个在H列，其余210个两两镜像，因此只需选118个代表。每个代表按表选定白4后，黑5仍有221个落点。

| 计数对象 | 数量 |
|---|---:|
| 全盘黑3和黑5的组合 | 223×221 = 49,283 |
| 只取黑3的镜像代表 | 118×221 = 26,078 |
| 白6走完后，合并同盘面和对称盘面 | 17,664 |
| 未覆盖的代表前缀 | 0 |

例如，`H8 H9 I9 G7 I7 G9`和`H8 H9 I7 G9 I9 G7`落子顺序不同，六手后两方的棋子位置分别相同。两局都还要防住黑7到黑33的14次黑着，可以共用后续证明。

[对称性证明](formal/Lower/SymmetryCoverage.lean)允许整盘旋转和镜像。每次复用都要比对双方完整的棋子集合。[分段证明](formal/Lower/Parts.lean)还要求每个引用都指向已核验的局面，且剩余黑着数严格减少。[合并定理](formal/Proofs/Solutions.lean)据此推出白方在H9后能守住16次黑着。

## 原生计算

[公理清单](records/Exact.log)按名称去重。下界定理`lower35`和白方策略定理`through34`依赖同一组17,306个计算结果。

| 核验内容 | 原生计算公理数 |
|---|---:|
| 白4、白6及开局条件 | 1 |
| 5,310个完整子树，分批检查 | 469 |
| 其余12,354个入口的分段检查 | 16,657 |
| 89组各查一次依赖和一次入口 | 178 |
| 全部代表前缀的覆盖 | 1 |

上界`renju35`另用35个计算结果。Lean核对了两组依赖没有交集。`sharp35`和`optimalPair`各依赖17,341个结果。[开局推论](records/AfterH9.log)没有增加公理。

其余公理为`propext`、`Classical.choice`和`Quot.sound`。`leanchecker --fresh`重放声明时接受`native_decide`生成的计算公理。重算这些结果须用原始证书重新构建，并信任Lean编译器和原生运行环境。

## 证书与数据

- 上界取自[Peixu Yan的v1.1.0](https://github.com/imxiaoker/renju-15x15-proof/releases/tag/v1.1.0)。
- 下界取自[pphy96826-coder的h9-b33-v1](https://github.com/pphy96826-coder/Renju/releases/tag/h9-b33-v1)，对应[提交35d8663](https://github.com/pphy96826-coder/Renju/tree/35d8663935fb2906284708faebc438ab7c295869/lower)。

258卷共8,201,847,564字节，SHA-256全部匹配。[下界清单](formal/data/manifest.json)的SHA-256为`8666c72648cd5b2915e1143a21fb95bd67354cd388869c224982a6b882974549`。

[C++重放](records/local-replay.json)共访问75,106,161,192个结点。118个代表分支的计数、223种黑3对应的白4、26,078个代表前缀的白6都与发布记录相符。[Lean核验](records/Exact.json)复用了重复子树，保留46,672,368,453个证书结点。两项统计均按结点出现次数计，同一盘面可以出现多次。
