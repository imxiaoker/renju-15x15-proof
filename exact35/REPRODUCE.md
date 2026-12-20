[English](REPRODUCE.en.md)　[项目说明](README.md)　[核验记录](RESULTS.md)

# 离线复验

在Windows x64下安装Lean 4.36.0、Lake、Python 3.12和支持C++17的64位G++。从解压后的证明工程根目录打开PowerShell。以下命令用Python标准库，保留默认的断言检查。

## 核对分卷

将[h9-b33-v1](https://github.com/pphy96826-coder/Renju/releases/tag/h9-b33-v1)的258个XZ分卷按原名放进`cache`。脚本逐块解压，无需事先展开约111GB的原始数据。

```powershell
python -B formal\tools\rebuild.py --inspect
```

此命令核对上游文件、上界源码和已有分卷的摘要。即使缺卷也会正常结束。分卷齐全时，输出中应有`Checked 258 of 258`。每卷及解压内容的摘要见[清单](formal/data/manifest.json)。

## 构建证明

```powershell
python -B formal\tools\rebuild.py --build-cache G:\Renju35-build --workers 8 --cpp
```

首次运行时，缓存路径填一个空目录。缓存和源码可以分盘存放。原核验中压缩分段约占14.39GB，分支及合并模块约占18.71GB。运行期间缓存盘还须留出12GB可用空间。

- `--workers 8`让下界分段最多同时运行8个编译任务。这个数不控制上界构建或最后的合并。
- `--cpp`另行重放上游C++证书。省略它仍会运行Lean检查，生成切分索引仍需G++。
- 已构建过同一版本上界时，可加`--upper D:\renju35-lean`，把路径换成已有上界工程的根目录。脚本会核对Lean源码、版本和棋谱的摘要。

程序先检查5,310个完整子树，再处理其余12,354个入口。切分处的字节247表示引用另一段证明。Lean核对剩余黑着数、双方棋子位置和依赖关系。[解码器](formal/Lower/Packed.lean)在Lean中还原压缩分段。

## 检查结果

完整构建先检查[空盘定理](formal/Exact.lean)，再检查[白2后的手数](formal/AfterH9.lean)。两项都要通过内核重放。日志保存在`run\Segmented`。随包的[Exact记录](records/Exact.json)和[AfterH9记录](records/AfterH9.log)可供比对。

```powershell
python -B formal\tools\progress.py
```

进度按各模块的编译记录统计。中断后在同一源码目录用原缓存重跑构建命令即可。换缓存时，建议同时换用新解压的源码目录。

`Combine.lean`、`Pending.lean`和`status.py`只涉及早期样本。全量核验以`rebuild.py`完成的`Exact`和`AfterH9`为准。
