# 哥德巴赫问题的有限证书与筛法实验

[English](docs/english.md) · [6296 的手算例子](docs/6296.md) · [复核指南](docs/verification.md) · [Lean 总定理](proofs/FiniteGoldbach.lean)

本仓库用 Lean 4 和 Python 检查三个问题。给定一个偶数，粗筛后还能保证多少组素数对？把一个加数限制在靠近三分之一的位置，需要多宽的区间？只看分组计数，哪些信息足以排除零配对？

**范围止于 10,000,000。** 这里的有限结论不依赖 GRH。一般判据仍需要对每个目标证明计数为正。哥德巴赫猜想和筛法的奇偶性障碍仍未解决。

> 如果你使用了本仓库的研究成果、证明、代码或数据，请注明作者 [itskashira](https://github.com/itskashira)，并附上[原仓库链接](https://github.com/itskashira/goldbach-sieve-certificates)作为出处。可直接使用[引用信息](CITATION.cff)。

本项目的原创代码、Lean 证明、证书数据和文档采用 [MIT 许可证](LICENSE)，允许使用、修改、再发布和商用。所有副本或实质性部分须保留版权声明（含作者和原仓库网址）及许可声明。随附完整的 `LICENSE` 文件即可保留这些声明。

## 已检查的结论

下表中 $N$ 均为偶数，两端都是素数。计数 $p<q$ 时，交换次序不重复计，$p=q$ 不计入。

| 范围 | 结论 | Lean 入口 |
|---|---|---|
| $4\le N\le 10^7$ | 存在 $p+q=N$。从 8 起可以取 $p<q$ | [upToTenMillion](proofs/FiniteGoldbach.lean) 与 [one_ten](proofs/CTen.lean) |
| $10^6\le N\le 10^7$ | 每个 $N$ 至少有 **2,774 对** $p<q$ | [representations](proofs/CubeProof.lean) |
| $4\le N\le 10^6$ | 除 16、44 外，较小端可落在下面的窗口内。最小统一宽度为 **1,260** | [central 与 optimal 的源码片段](checks/RangeEnd.lean) · [完整证书](proofs/RangeProof.lean) |
| $N=6296$ | 七对候选中，九个计数只能保证零对。增加一个交集的奇偶位可保证一对，给出该交集的精确值可保证三对 | [tradeoffs、sharp 与 actual](proofs/Example6296.lean) |

窗口的精确定义为

$$
\left\lfloor N/3\right\rfloor < p \le
\min\left(\left\lfloor N/2\right\rfloor,\left\lfloor N/3\right\rfloor+1260\right).
$$

在 $N=896128$ 处，最早能用的分解是 $299969+596159$，恰需宽度 1,260。16 和 44 未满足窗口限制，仍分别有 $5+11$ 和 $13+31$。

## 用 Python 复核

在仓库根目录执行以下命令。快速检查只需要 Python 3.10 或更高版本的标准库。请启用断言，避免使用 Python 的优化模式。

```sh
python verify.py
```

这会列出 6296 的四对实际素数和几种重排，独立解码百万范围的证书，用埃氏筛查找最小窗口，并比对千万范围的 Lean 分段文件。

要再计算千万范围的余量，在虚拟环境中安装两个数值依赖，运行完整检查。程序还会在临时目录中重建 14 个 Lean 文件和一张 JSON 表，逐字节比对仓库中的版本。

```sh
python -m pip install -r requirements.txt
python verify.py --full
```

## 用 Lean 重新检查

安装 elan 后，在仓库根目录执行以下命令。工具链由 [lean-toolchain](lean-toolchain) 指定为 Lean 4.36.0，Mathlib 的版本锁定在 [lake-manifest.json](lake-manifest.json)。

```sh
lake exe cache get
lake env python check_lean.py example
lake env python check_lean.py all
```

第一条命令需要网络和足够的磁盘空间。完整检查会串行编译各组证书，使用大整数进行内核计算。内存紧张时可单独运行小例子。分组命令、数据的生成方法和核对值见[复核指南](docs/verification.md)。

## 为什么要同时保留三类结果

- [乘积分解判据](proofs/ProductTable.lean)给出从粗筛计数到素数表示的一条通用推理。它的严格正性前提是继续推广所需的关键。
- [标签重排](proofs/LabelExact.lean)和[带符号的权重估计](proofs/LabelBound.lean)区分了仅凭汇总信息能保证的数量和实际数量。6296 的例子展示了两者之间的差距。
- [多项式恒等式的限制](proofs/PolynomialSign.lean)说明，一种试图通过有理平方恒等式控制因子奇偶性的构造受到首项系数的限制。适用条件见[复核指南](docs/verification.md#polynomial)。

仓库由 AI 辅助整理，提供可重算的源码和证书。这里没有主张数值范围纪录、结论首创性或经过同行评审。
