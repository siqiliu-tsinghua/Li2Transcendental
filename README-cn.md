[English](README.md) · **简体中文**

# 二重对数值与 Catalan 常数的超越性和代数独立性

当 $`z`$ 是代数数时，二重对数 $`\operatorname{Li}_2(z)`$ 在什么条件下是超越数？多个二重对数值与 $`\pi`$、素数的对数、Catalan 常数之间，什么时候会出现多项式关系？

受 OpenAI 于 2026 年 12 月提出的[算术张量几何理论][atg]及其关于[周期之间代数关系的研究][periods]启发，Li2Transcendental 项目用 Lean 4 证明了二重对数在复代数点取超越值的充要条件，并给出了有理参数族的代数独立性判据。证明以 [OpenAI 的 Lean 库][oai]为基础，将二重对数值表示为周期，再研究哪些变换能保持这些周期之间的多项式关系。

## 主要结论

用 $`L`$ 表示[二重对数](Li2Project/Analysis/Series.lean)，用 $`G`$ 表示 [Catalan 常数](Li2Project/Statements.lean)。它们的级数表示为

```math
\begin{gathered}
L(z)=\operatorname{Li}_2(z)=\sum_{n=1}^{\infty}\frac{z^n}{n^2}\quad (\lvert z\rvert\le 1),\\[4pt]
G=\sum_{m=0}^{\infty}\frac{(-1)^m}{(2m+1)^2}.
\end{gathered}
```

在割线 $`[1,\infty)`$ 之外，二重对数由[二重积分](Li2Project/Analysis/Basic.lean)定义。在割线端点取 $`L(1)=\pi^2/6`$。对于实数 $`x\gt 1`$，结论对[下侧和上侧边界值](Li2Project/Analysis/Branch.lean)分别成立。它们在 Lean 中分别记为 `li2` 和 `upper`。

代数独立性均以代数数域 $`\overline{\mathbb Q}`$ 为基域。无限族代数独立意味着任意有限子族都代数独立。

| 结论 | Lean 证明 |
| --- | --- |
| 设 $`z`$ 为代数数。$`L(z)`$ 超越当且仅当 $`z\ne 0`$。 | [`t1_iff`](Li2Project/Dilog/Single.lean) · [`li2_algebraic_iff`](Li2Project/Dilog/Single.lean) · [`upper_algebraic_iff`](Li2Project/Dilog/Single.lean) |
| 设 $`z`$ 为代数数。$`\pi`$ 与 $`L(z)`$ 代数独立当且仅当 $`z\notin\lbrace 0,1,-1\rbrace`$。 | [`t2_iff`](Li2Project/Dilog/Algebraic.lean) · [`pi_li2_algebraic_iff`](Li2Project/Dilog/Algebraic.lean) · [`pi_upper_algebraic_iff`](Li2Project/Dilog/Algebraic.lean) |
| $`\pi`$、素数的实对数 $`\log p`$（$`p`$ 遍历所有素数）及 $`L(1/p)`$（$`p`$ 遍历所有奇素数）联合代数独立。再加入 $`G`$，整个数族仍然代数独立。 | [`t3`](Li2Project/Dilog/Family.lean) · [`joint_independent`](Li2Project/Dilog/Joint.lean) |
| $`\pi`$ 与 $`G`$ 代数独立。特别地，$`G`$ 是超越数。 | [Dirichlet 证明](Li2Project/Catalan/Dirichlet.lean) · [对称路径证明](Li2Project/Catalan/Symmetric.lean) |

**为什么 $`L(1/p)`$ 只取奇素数？** 由第二项结论，$`\pi`$ 与 $`L(1/2)`$ 代数独立。但第三项已经包含 $`\log 2`$，再加入 $`L(1/2)`$ 就会出现下面这条[多项式关系](Li2Project/Analysis/Special.lean)。

```math
L(1/2)=\frac{\pi^2}{12}-\frac{(\log 2)^2}{2}.
```

### 有理参数族的判据

对 $`q\in\mathbb Q`$，记 $`v_p(q)`$ 为其素因数分解中 $`p`$ 的指数，约定 $`v_p(0)=0`$。给 $`q`$ 配上一个[向量](Li2Project/Arithmetic/Symbol.lean)，其坐标由有序素数对 $`(r,p)`$ 标记。

```math
s(q)_{r,p}=v_r(q)v_p(1-q)-v_p(q)v_r(1-q).
```

对任意有理数族 $`(q_j)_{j\in J}`$，所有 $`L(q_j)`$ 与 $`\pi`$、$`G`$ 及全体素数的对数[联合代数独立](Li2Project/Dilog/Rank.lean)，当且仅当向量族 $`s(q_j)`$ 在 $`\mathbb Q`$ 上线性无关。设 $`F`$ 为在 $`\overline{\mathbb Q}`$ 上由 $`\pi`$、$`G`$ 和全体素数的对数生成的域。添加这些二重对数值后，相对于 $`F`$ 的超越次数等于向量族的秩。

```math
\operatorname{trdeg}_{F} F\bigl(L(q_j)\mid j\in J\bigr)
=\dim_{\mathbb Q}\operatorname{span}_{\mathbb Q}\{s(q_j)\mid j\in J\}.
```

对于[单个有理参数](Li2Project/Dilog/SymbolZero.lean)，$`L(q)`$ 属于 $`F`$ 当且仅当 $`q\in\lbrace 0,1,-1,1/2,2\rbrace`$。在其余有理点上，$`L(q)`$ 在 $`F`$ 上超越。

## Catalan 常数的前人工作与本项目的证明

Catalan 常数 $`G`$ 的超越性及其与 $`\pi`$ 的代数独立性，均已有前人证明。[OpenAI][irrational] 证明了 $`G`$ 是无理数。[Dave Goel][goel] 在关于本原 Dirichlet 特征的 $`L`$ 值的预印本中，给出了这两个更强的结论，见其定理 1.1。

[twinheterodox][paths] 在其预印本第 3 节所列的假设下，给出了从 $`-1`$ 到 $`i`$ 的路径证明。[Li Xiang][xiang] 在 [FourRows-Lean][fourrows] 中形式化了一个更大的代数独立族，其中包含 $`\pi`$ 和 $`G=\beta(2)`$。

本项目用 Lean 给出了 $`\pi`$ 与 $`G`$ 代数独立的两种证明。

**Dirichlet 特征法。** [短证明](Li2Project/Catalan/Dirichlet.lean)先将定义 $`G`$ 的实级数认作 $`L(2,\chi_{-4})`$，其中 $`\chi_{-4}`$ 是模 $`4`$ 的本原特征。由 [OpenAI 的定理][dirichlet]可知，这个 Dirichlet $`L`$ 值在一个包含 $`\pi`$ 的域上超越。再结合 $`\pi`$ 的超越性，即得结论。

**对称路径法。** [另一种证明](Li2Project/Catalan/SymmetricPaths.lean)选取两条从 $`-i`$ 到 $`i`$ 的路径，分别从原点的左、右两侧绕行。把两条路径上的迭代积分相加，对数项恰好抵消，得到

```math
2\bigl(L(i)-L(-i)\bigr)=4iG.
```

利用 [2 进 Kummer 理论](Li2Project/Catalan/Orbit.lean)，可以构造一个算术作用，固定 $`\pi`$ 所在的坐标，同时让 $`G`$ 所在的坐标按非零步长 $`c`$ 平移。由[周期轨道定理][periods]，若代数系数多项式满足 $`P(\pi,G)=0`$，则 $`P(\pi,G-nc)=0`$ 对所有整数 $`n\ge 0`$ 都成立。因此一元多项式 $`P(\pi,Y)`$ 有无穷多个不同的根，只能恒为零。再由 $`\pi`$ 的超越性，$`P`$ 的全部系数都为零。

在路径证明的[相对 Čech 上同调表述](Li2Project/Catalan/CechOrbit.lean)中，相对复形与 Tate 直线给出的周期矩阵和路径构造所得的矩阵相同，因此可以沿用同一算术作用。多重对数的几何背景可参阅 [Dupont 和 Fresán 的论文][polylog]。

本项目在 GPT-6.3-Astra 协助下完成。

## 构建与测试

本项目使用 [Lean 4.34.1](lean-toolchain) 和 [`lake-manifest.json`](lake-manifest.json) 锁定的 Mathlib v4.34.1。Mathlib 的预编译模块下载自[官方缓存][mathlib-cache]（`https://cache.mathlib.org/mathlib4-master`）。

所需的 [OpenAI Lean 模块][oai]（`OAI`）均在本地从源码编译。为降低编译内存需求，我们按 [FourRows-Lean 的源码转换规则][adapt]，在 `OAI` 的独立副本中调整了 10 个文件。

以下命令均在仓库根目录运行。

<details>
<summary>首次构建时准备依赖</summary>

在 Linux 上安装 Git、Python 3.10 或更高版本以及 [Elan][elan]，然后从 OpenAI 仓库取出所需的两个源码子目录。

```sh
git clone --filter=blob:none --no-checkout https://github.com/openai/math.git .lake/upstream/math
git -C .lake/upstream/math sparse-checkout init --cone
git -C .lake/upstream/math sparse-checkout set lean/OAI/NumberTheory/Transcendence lean/OAI/NumberTheory/Approximation
git -C .lake/upstream/math switch --detach 0a7d702ba75db81ba09de7600adeefcd637588c1
```

将上一步检出的 OpenAI 源码作为 FourRows-Lean 源码导出工具的输入。

```sh
git clone --no-checkout https://github.com/lixiang90/FourRows-Lean.git .lake/reference/FourRows-Lean
git -C .lake/reference/FourRows-Lean switch --detach 1ceb706016af0a764a3441417a2f0d84ed5b5110
python3 -I -B .lake/reference/FourRows-Lean/prepare.py .lake/upstream/math
```

先复制原始源码，再用导出的 Lean 文件覆盖副本。这样可以保留本项目额外需要的模块。最后下载 Mathlib 缓存。

```sh
mkdir -p .lake/upstream/low-memory/OAI/NumberTheory
cp -R .lake/upstream/math/lean/OAI/NumberTheory/Transcendence .lake/upstream/low-memory/OAI/NumberTheory/
cp -R .lake/upstream/math/lean/OAI/NumberTheory/Approximation .lake/upstream/low-memory/OAI/NumberTheory/
cp -R .lake/reference/FourRows-Lean/OAI .lake/upstream/low-memory/
lake exe cache get
```

</details>

准备好依赖后，按需选择构建目标。直接运行 `lake build` 会构建完整库。

| 用途 | 命令 |
| --- | --- |
| 只构建 Catalan 常数的对称路径证明 | `lake build Li2Project.Catalan.Symmetric` |
| 引用主表中的全部结论 | `lake build Li2Project.Core` |
| 使用有理参数的符号判据和相对超越次数公式 | `lake build Li2Project.Dilog.Rank` |
| 使用完整库，包括相对 Čech 模型和扩展数族 | `lake build Li2Project.Main` |

首次构建会编译目标所需的 `OAI` 模块。内存有限时，可像下面这样限制并发。以下命令构建完整库，检查公开接口、定理陈述和两种路径表述。

```sh
LEAN_NUM_THREADS=1 lake build Li2Project.Main
lake env lean -j1 -DautoImplicit=false LocalLi2/CoreSmoke.lean
lake env lean -j1 -DautoImplicit=false LocalLi2/MainSmoke.lean
lake env lean -j1 -DautoImplicit=false LocalLi2/Audit.lean
lake env lean -j1 -DautoImplicit=false LocalLi2/SymmetricAudit.lean
lake env lean -j1 -DautoImplicit=false LocalLi2/RelativeAudit.lean
```

构建 `Li2Project.Main` 后，可用下面一条命令复现全部 68 项检查，其中包括上面的 5 项。该命令会为 [`LocalLi2/`](LocalLi2/) 中的每个 `.lean` 文件单独启动一个 Lean 进程。

```sh
printf '%s\0' LocalLi2/*.lean | lake env xargs -0 -n 1 lean -j1 -DautoImplicit=false
```

在 Lean 文件开头写 `module` 并导入 [`Li2Project.Core`](Li2Project/Core.lean)，即可引用[主要命题](Li2Project/Statements.lean)，无需加载上游证明的实现。前两项分类由 `T1Iff` 和 `T2Iff` 陈述，分别涵盖两种边界值。也可以单独引用证明充分性的定理。[`t1`](Li2Project/Dilog/Single.lean) 适用于非零代数数，[`t2`](Li2Project/Dilog/Pair.lean) 适用于除三个例外以外的有理数，[`t2_algebraic`](Li2Project/Dilog/Algebraic.lean) 将后者推广到代数数。

```lean
module

import Li2Project.Core

open Li2Project

example : T1Iff := t1_iff
example : T2Iff := t2_iff
example : T3 := t3
example : AlgebraicIndependent (algebraicClosure ℚ ℂ) joint := joint_independent
example : T4 := t4
example : T4 := t4_symmetric
example : Transcendental ℚ catalan := catalan_transcendental
```

### 检查结果

- 10 个 `OAI` 文件在调整前后的源码 SHA-256 哈希值，均与 FourRows-Lean 的 [`prepare.py`][prepare]（3 个文件）和 [`adapt/proofs.json`][proof-hashes]（7 个文件）中的记录一致。
- 我们在全新的目录中从源码编译了全部 206 个 `Li2Project` 模块，包括 `Li2Project.Core` 和 `Li2Project.Main`。此次构建复用了 Mathlib 缓存和此前在本地编译的 `OAI` 模块。
- [68 项 Lean 检查](LocalLi2/)全部通过，涵盖[上面的示例](LocalLi2/CoreSmoke.lean)和[完整库的公开接口](LocalLi2/MainSmoke.lean)。
- [主审计](LocalLi2/Audit.lean)确认 `Li2Project.Main` 共导入 3,770 个 `OAI` 模块，未导入任何 `FourRows` 模块。审计覆盖全部 2,936 个本地声明的公理依赖，其中包括 2,288 个定理。主审计与 467 份 `#print axioms` 报告确认，所用公理仅有 `propext`、`Classical.choice` 和 `Quot.sound`。
- [依赖审计](LocalLi2/SymmetricAudit.lean)确认对称路径证明独立于 Dirichlet 证明，且未导入上述 10 个经过调整的 `OAI` 模块。

## 参考文献

1. OpenAI. [*Arithmetic tensor geometry*][atg]. OpenAI Math Release, preprint, 11 December 2026.
2. OpenAI. [*Monodromy and algebraic relations among periods*][periods]. OpenAI Math Release, preprint, 11 December 2026.
3. Clément Dupont and Javier Fresán. [*A construction of the polylogarithm motive*][polylog]. *Épijournal de Géométrie Algébrique* **9** (2025), article 3. [doi:10.46298/epiga.2025.11558](https://doi.org/10.46298/epiga.2025.11558).
4. OpenAI. [*Catalan's constant is irrational*][irrational]. OpenAI Math Release, preprint, 24 September 2026.
5. Dave Goel. [*Catalan's Constant and Its Cousins Are Transcendental*][goel]. Preprint, Hexagon 2612.01631v1 (2026), Theorem 1.1.
6. twinheterodox. [*Even Dirichlet beta values and odd zeta values from paths between −1 and i*][paths]. Preprint, Hexagon 2612.01661v1 (2026), Theorem 1 and Section 3.
7. Li Xiang. [*Joint algebraic independence of Gamma values, prime logarithms, odd zeta and even beta values*][xiang]. Preprint, arXiv:2612.21001 (2026), Theorem 1.1. [FourRows-Lean][fourrows].

## 许可证

本仓库的原创代码和文档采用 [MIT 许可证](LICENSE)。第三方源码和依赖适用各自的许可证。

[atg]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf
[periods]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/paper.pdf
[polylog]: https://epiga.episciences.org/15277
[irrational]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Catalans-constant-is-irrational-September-24-2026/paper.pdf
[goel]: https://hexagonmath.org/2612.01631v1
[paths]: https://hexagonmath.org/2612.01661v1
[xiang]: https://arxiv.org/abs/2612.21001
[fourrows]: https://github.com/lixiang90/FourRows-Lean/tree/1ceb706016af0a764a3441417a2f0d84ed5b5110
[mathlib-cache]: https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Cache/README.md
[adapt]: https://github.com/lixiang90/FourRows-Lean/blob/1ceb706016af0a764a3441417a2f0d84ed5b5110/vendor/README.md
[prepare]: https://github.com/lixiang90/FourRows-Lean/blob/1ceb706016af0a764a3441417a2f0d84ed5b5110/prepare.py#L17-L25
[proof-hashes]: https://github.com/lixiang90/FourRows-Lean/blob/1ceb706016af0a764a3441417a2f0d84ed5b5110/adapt/proofs.json
[oai]: https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence
[dirichlet]: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/CommonPeriodFields.lean#L413-L416
[elan]: https://github.com/leanprover/elan
