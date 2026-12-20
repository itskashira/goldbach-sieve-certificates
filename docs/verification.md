# 复核指南

[返回首页](../README.md) · [English overview](english.md) · [6296 的手算例子](6296.md)

仓库提供两种复核方法。Python 从整数数据重算结果，并检查生成文件是否一致。Lean 用内核检查数学推导和嵌入证明的有限计算。两者可以分别运行。

## 1. 选择复核范围

以下命令都在仓库根目录执行。Python 需要 3.10 或以上版本，并启用断言。若系统将 Python 3 命名为 `python3`，请相应替换命令中的 `python`。

| 需要检查的内容 | 命令 | 依赖 |
|---|---|---|
| 6296 的七对候选和重排 | `python checks/check_6296.py` | 标准库 |
| 百万范围的所有偏移和最小窗口 | `python checks/verify_range.py` | 标准库 |
| 上面两项及分段 Lean 源码的一致性 | `python verify.py` | 标准库 |
| 加上千万范围的计数、分段和重新生成 | `python verify.py --full` | NumPy、gmpy2 |

建议在新的虚拟环境中运行完整复核。先执行 `python -m venv .venv`，再按当前终端选择激活命令。

| 终端 | 激活命令 |
|---|---|
| Bash 或 Zsh | `source .venv/bin/activate` |
| Windows PowerShell | `.\.venv\Scripts\Activate.ps1` |
| Windows 命令提示符 | `.venv\Scripts\activate.bat` |

```sh
python -m pip install -r requirements.txt
python verify.py --full
```

完整复核使用临时目录重建文件。成功时最后一行应为

```text
PASS: numerical checks and byte-for-byte regeneration of 14 Lean files and the JSON partition.
```

## 2. Lean 内核检查

用 elan 管理 Lean，在项目根目录运行 `lake exe cache get` 拉取依赖和 Mathlib 编译缓存。需要 Git、网络和足够的本地磁盘空间。仓库锁定了 Lean 4.36.0 和 [Mathlib 提交 fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。首次复核使用本机已有、提交号与锁文件一致的依赖缓存。仓库不分发这些缓存。

| 命令 | 范围 | 模块数 |
|---|---|---:|
| `lake env python check_lean.py example` | 6296 | 1 |
| `lake env python check_lean.py lemmas` | 标签引理和多项式恒等式 | 3 |
| `lake env python check_lean.py range` | 百万范围及最小窗口 | 1 |
| `lake env python check_lean.py sieve` | 千万范围、乘积判据及表示数下界 | 28 |
| `lake env python check_lean.py all` | 以上全部 | 33 |

默认 `lake build` 只构建小例子。完整检查请用最后一条命令。`check_lean.py` 逐个读取本地模块的依赖，在 `.lake` 下为这次运行新建临时目录，串行调用 Lean。数值包仅供 Python 完整复核使用。

内核的大整数计算开销较高。检查器使用 `-j 1 -M 10800 -s 65536 -D Elab.async=false`，其中 `-M` 给出 Lean 的内存限额，单位为 MB。低内存设备可以先跑 `example` 和 `lemmas`。运行中暂时没有新输出时，可以根据最后打印的模块名判断当前进度。

源码用 `#print axioms` 报告主要定理依赖的公理。检查器检查 Lean 的退出状态、未完成证明的警告和报告中出现的公理名，允许 `propext`、`Classical.choice` 和 `Quot.sound`。大规模有限判断使用 `decide +kernel`。仓库没有为一般哥德巴赫猜想引入公理。

## 3. 从粗筛到素数表示

给定偶数 $N\ge6$ 和整数 $z\ge0$，令 $U_z$ 为通过筛选的奇数集合。保留 $x\ge3$，要求没有真因子 $d$ 满足 $2\le d\le z$。例如当 $z=5$ 时，3 和 5 自身都保留。

固定 $x+y=N$，记以下四种计数。

| 记号 | 计数规则 |
|---|---|
| $R$ | 两端都为素数的有序对数 |
| $S$ | 两端都在 $U_z$ 中的有序对数 |
| $C$ | $S$ 中左端 $x$ 为合数的有序对数，每个左端只计一次 |
| $T$ | $S$ 中左端的分解 $x=ab$ 总数，其中 $a,b\in U_z$ 且 $z<a\le b$ |

每个通过筛选的合数都能分解成这样的 $ab$。交换 $x,y$ 会把左端为合数的集合映到右端为合数的集合，于是

$$
G=S-2T \ \le\ D=S-2C \ \le\ R.
$$

[ProductTable](../proofs/ProductTable.lean) 中 `surplus` 对应 $G$，`uniqueSurplus` 和 [CTen](../proofs/CTen.lean) 中的 `margin` 都对应 $D$。当 $N<(z+1)^3$ 时，每个通过筛选的合数左端恰有两个素因子，按重数计。这时 $T=C$。对任意 $z$，只要 $G>0$，`Coarse.ProductTable.forced` 就给出素数表示。想把这个结论推广到所有偶数，仍需给出满足严格正性的筛选方法。

**固定筛限。** 对 $6\le N\le10^7$ 的全部偶数，保证 $D>0$ 的最小统一筛限是 61。取 $N=9997544$，$z=60$ 时 $D=-2296$，$z=61$ 时 $D=1582$。余量的单调性排除了更小的筛限。见 `Coarse.minimum` 和 `Coarse.boundary`。

**立方根筛限。** 令 $z=\lfloor\sqrt[3]{N}\rfloor$。下表是 [check_cube.py](../checks/check_cube.py) 直接复核的三个位置。

| $N$ | $z$ | $S$ | $T=C$ | $D$ |
|---:|---:|---:|---:|---:|
| 992 | 9 | 70 | 25 | 20 |
| 1,002,172 | 100 | 19,246 | 6,849 | 5,548 |
| 10,000,000 | 215 | 190,388 | 68,526 | 53,336 |

在 $8\le N\le10^7$ 的偶数中，$D\ge2$。除 992 以外还有 $D(\log N)^2>N$，其中 $\log$ 是自然对数。992 是此余量不等式的例外，仍有素数表示。在 $10^6\le N\le10^7$ 内，$D$ 的最小值为 5,548。由于交换两端只可能留下一个相等素数对不动，严格无序对数为 $\lfloor R/2\rfloor$，从而至少有 2,774 对。见 [CubeProof](../proofs/CubeProof.lean)。

### 一次大整数乘法如何检查多个目标

用下标 $i$ 表示奇数 $2i+1$，记 $v_i$ 为通过筛选的指示量，$b_i$ 为通过筛选的合数指示量。$N=2(i+j+1)$ 对应系数下标 $i+j$。将向量 $v-2b$ 与 $v$ 卷积，所得系数正好是 $D$。

程序把数组编码成以 $2^{24}$ 为底的整数，给每个系数加 $2^{23}$ 的偏移。每项贡献的绝对值至多是 1，每个系数最多有五百万项。Lean 还验证了扣除分段下界后所有数位仍在允许的范围内，因而可以一次读取多个数位的最高位来检查下界。关键步骤见 [BitCore](../proofs/BitCore.lean) 和 [CubeLogic](../proofs/CubeLogic.lean)。

## 4. 证书的生成与复算

优先使用 `python verify.py --full`。直接调用下列生成命令会改写工作区中的对应文件。

- `python checks/make_range.py` 把 [MillionCore](../checks/MillionCore.lean)、[RangeCore](../checks/RangeCore.lean)、偏移数据与 [RangeEnd](../checks/RangeEnd.lean) 合成 [RangeProof](../proofs/RangeProof.lean)。三个片段共同组成源码。100 至 1,000,000 的 499,951 个偶数按每批 128 个分成 3,906 批，再分为 123 段。每个 10 位偏移给出两个相邻奇数候选，末批的填充不会扩展定理范围。4 至 98 由单独的有限判断覆盖。
- `python checks/verify_range.py` 直接解码仓库中的偏移，核对阶乘最大公约数和素性。随后用埃氏筛逐个寻找窗口内第一个可行位置，独立检查 16、44 和宽度 1,260。
- `python checks/make_cube.py --generate` 构造 [cube-data.json](../checks/cube-data.json) 中的 47 组、146 段下界。`python checks/cube_emit.py --write` 生成 12 个 `CubeRun` 文件和 [CubeCover](../proofs/CubeCover.lean)。去掉这两条命令各自的选项可以只检查现有文件。
- `python checks/check_cube.py` 枚举粗筛后的乘积，检查无重复分解并重算全部 4,999,997 个偶数的余量。它会核对分组中省略的筛限是否引入任何新的整除条件。`python checks/check_coarse.py` 则通过更深的整除筛定位合数，在固定筛限重算余量。

### 核对值

以下 SHA-256 摘要可帮助定位环境或文件差别。两个向量均按 $N$ 递增排列，以小端有符号 32 位整数连续写入。

| 对象 | SHA-256 |
|---|---|
| `proofs/RangeProof.lean` | `5b521b1bb57bc5cd7c6f8f90e5f7ed4588527cd0d2c9356dbd091d062e61a56d` |
| `checks/cube-data.json` | `5db93c00ee3c044da0f1322f34502cb9ed12df8ffe42b1f09230cb0b775dcb6d` |
| 固定筛限 61 的 $D$，从 2 到 $10^7$ 的偶数下标，含起始填充值 | `603dde1ac24a11b2c212577b0e6b70262d7b5aa06a788e148bba27c3a96c39c1` |
| 立方根筛限的 $D$，从 8 到 $10^7$ 的偶数下标 | `7cfe44f19d5be76912cd6161e4c5569889a4339824b2ee333ac4e8ae384cc532` |

## 5. 其余引理的范围

[LabelExact](../proofs/LabelExact.lean) 讨论有限集合 $Z$ 及其子集 $A$。如果只知道实际标签集合在 $Z$ 中有 $s$ 个位置，允许保留总数而任意重排，那么落入 $A$ 的个数能取遍从 $\max(0,s+|A|-|Z|)$ 至 $\min(s,|A|)$ 的整数。[LabelBound](../proofs/LabelBound.lean) 给出由带符号的统计量组合推出下界的条件，并对负权部分计入已知容量的代价。多个统计量共同约束标签的实例见 [6296](6296.md)。

### Polynomial

取正次数的一元多项式 $p_i\in\mathbb Q[t]$，$A,B\in\mathbb Q[t]$，$n,c\in\mathbb Q$。若有恒等式

$$
 B^2\prod_{i=1}^k p_i(n-p_i)=cA^2,
$$

则首项系数满足

$$
 c\,\operatorname{lc}(A)^2=(-1)^k
 \left(\operatorname{lc}(B)\prod_{i=1}^k\operatorname{lc}(p_i)\right)^2.
$$

这里 $p_i(n-p_i)$ 表示多项式 $p_i$ 与 $n-p_i$ 相乘。若 $c>0$ 且 $A$ 非零，就排除了奇数 $k$。见 [PolynomialSign](../proofs/PolynomialSign.lean)。此限制仅适用于上述恒等式。
