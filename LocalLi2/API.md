# 周期与独立性接口

下表的行号以 [openai/math 固定提交](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence) 的 `lean/OAI/NumberTheory/Transcendence/` 为根。名称空间前缀为 `OAI.NumberTheory.Transcendence`。本地文件位于 `.lake/upstream/math/`。用 `lake env lean LocalLi2/探针名.lean` 检查单个文件。项目的[检查结果](../README-cn.md#检查结果)见中文版 README。

## 导入入口

以 `module` 开头的文件可导入 [`Li2Project.Core`](../Li2Project/Core.lean) 使用主表中的结论。两支的完整分类为 `t1_iff : T1Iff` 与 `t2_iff : T2Iff`。原来的 `t1` 是非零代数点上的超越性，`t2` 是有理点上避开三个例外后的充分条件。[`Li2Project.Main`](../Li2Project/Main.lean) 还导出扩展数族和周期、矩阵接口。

[`Arithmetic/Valuation.lean`](../Li2Project/Arithmetic/Valuation.lean) 用素因数分解处理有理数的赋值。实、复对数公式在 [`Analysis/LogValuation.lean`](../Li2Project/Analysis/LogValuation.lean)。

[`Bridge/`](../Li2Project/Bridge/) 集中导入上游的证明模块。[`PathInputs`](../Li2Project/Bridge/PathInputs.lean) 提供对称路径与相对 Čech 表述共用的算术作用，[`Arch`](../Li2Project/Bridge/Arch.lean) 与 [`Realization`](../Li2Project/Bridge/Realization.lean) 提供上同调比较和路径实现。[`Geometric`](../Li2Project/Bridge/Geometric.lean) 提供权重投影与素数导子所需的几何输入。使用这些定理时，实例仅在相应文件内启用。

[`MainSmoke.lean`](MainSmoke.lean) 仅通过公开接口核对命题及公理报告。[`Audit.lean`](Audit.lean) 读取完整证明，检查所有项目声明的公理依赖。使用 [`Rank.rational_functional`](../Li2Project/Rank/Factor.lean) 时可直接导入 `Li2Project.Rank.Factor`，其假设 [`Rank.Fixes`](../Li2Project/Rank/Fixes.lean) 表示导子固定 π 和所有素数的对数。

## 实际数值

| 文件与行 | 名称或类型 | 用途 |
|---|---|---|
| `Basic.lean:11` | `qbar : IntermediateField ℚ ℂ := algebraicClosure ℚ ℂ` | 目标系数域 |
| `MixedTate/NumericalPeriods.lean:22` | `MixedTate.algebraicIndependent_pi_primeLogs : AlgebraicIndependent qbar (fun i : Option Nat.Primes => i.elim (Real.pi : ℂ) (fun p => ↑(Real.log (p.val : ℝ))))` | `PrimeSmoke.lean` 验证与 `base` 定义相等。无需移除实例 |
| `MixedTate/Dirichlet/Index.lean:22–52,94–155` | `DLIndex.val (i) := LSeries (fun m => i.χ m) i.n`，`DLIndex.catalan : DLIndex.Nontriv` | 指数 2、模 4、本原且奇。现成的 `catalan_hasSum` 及 `catalan_val_eq` 与本地实数级数只差强制转换，见 `DirichletSmoke.lean` |
| `MixedTate/Dirichlet/Over.lean:13`，`OverOne.lean:15` | `DirichletOver.all : DirichletOver F → AlgebraicIndependent F DLIndex.val`，`DirichletOverOne := DirichletOver F1` | `F1 : IntermediateField qbar ℂ`。取模四成员即可，无需另一个含多重 ζ 值的投影 |
| `MixedTate/OneKummer.lean:31`，`Exponential/Numerical/Independence.lean:31` | `logField_le_F1 [OneKummerTheory] : logField ≤ F1`，`Exponential.pi_mem_logField : (Real.pi : ℂ) ∈ logField` | 供 T4 下降到包含 π 的中间域 |
| `Proofs/CommonPeriodFields.lean:413,430` | `MixedTate.DirichletOverOne.assembled : DirichletOverOne`，`MixedTate.OneKummerTheory.assembled : OneKummerTheory` | 短证明的两个无参数装配节点 |

[FourRows 的固定源码](https://github.com/lixiang90/FourRows-Lean/blob/1ceb706016af0a764a3441417a2f0d84ed5b5110/FourRows/Dirichlet.lean) 的 `dirichlet_F1` 也只用这个投影。本项目直接使用 OAI 定理，并按该提交的低内存转换规则调整独立副本中的 10 个 OAI 文件，详见[依赖准备说明](../README-cn.md#构建与测试)。[Family 005](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/005.md) 的无理性不够推出 T4。

## 路径、分次与导子

`PeriodSmoke.lean` 打印完整参数，检查了 `1/3` 与 `i` 的求和，两个字长，并以 `1/3,1/5,i` 检查同时作用的量词顺序。

| 文件与行 | 接口及限制 |
|---|---|
| `Curves/Integrals/LiStep.lean:33–37,331` | `pathLi 1 ξ = -straight (liPole ξ) [false,true]`。路径端点为 `(0,1)` 与 `(1,-1)`，极点为 0 与 ξ⁻¹。`liProjection_dhom` 要求 `IsOfFinOrder ξ`，可以用在 i，不能直接用在 1/3 |
| `MixedTate/Dirichlet/Li.lean:127` | `Curves.hasSum_pathLi : ∀ {ξ : ℂˣ}, ‖↑ξ‖ ≤ 1 → ∀ (d : ℕ), 0 < d → HasSum (fun k => ↑ξ ^ k / ↑k ^ (d + 1)) (pathLi d ξ)`。没有有限阶条件，零次项为 0 |
| `Curves/Integrals/Traverse.lean:94,126,278,369,423–438`，`PathMatrix.lean:111` | `IsTraverse.exists_traverse` 与 `exp_single` 控制一阶积分的指数。`PathRat.inertia_mem` 提供 τ 倍的单字。`pathMatrix_spec [FreeLine]` 与 `IsWordMatrix.mem_iff` 将截断路径写成比较矩阵列的有理组合 |
| `MixedTate/MT/API.lean:18,30`，`PeriodValues.lean:25` | `MTPaths.liMatrix : MTPaths → ∀ {ξ : ℂˣ}, ξ.val ∈ qbar → ∀ n, IsMixedTate (liMatrix ξ n).toSys`。`MTGeo` 将其送入 `MumfordTate.HGeometric`。允许任意代数单位，不限有理数 |
| `MixedTate/TMatrix/Sys.lean:22–34`，`Groups/Velocity/Defs.lean:31–51` | 上游 P 从 Betti 到 de Rham，Kummer 矩阵为 `!![τ,z;0,1]`。右速度 `velocityR D = (P.map D) * P⁻¹` 满足 `velocityR D * P = P.map D` |
| `Groups/Velocity/Weight.lean:95`，`MixedTate/TMatrix/Velocity.lean:32–51,77,131` | `Pred.IsHGeneric.velocity_weight` 同时给出 `X.velocity D = X.wtInf id`。de Rham 对角为 −2 倍字长。`WeightVelocity.exists_of_generic : p.IsGeneric → ∀ w D, ∃ E, WeightVelocity p w D E`。`velocity_part` 在 `w = -2` 时仅保留行列字长差一的系数 |
| `Proofs/CurvePeriodFoundations.lean:40`，`Proofs/CommonPeriodFields.lean:375,380,418,456` | 六个装配节点另有第 430 行的 `OneKummerTheory.assembled`。这里列出 `Curves.FreeLine.assembled`、`GeometricGeneric.assembled`、`OneGeometric.assembled`、`MTPaths.assembled`、`MTGeo.assembled`。普通 `TMatrix` 的三角形状本身不能提供这些输入 |
| `Shared/FieldDerivation.lean:154,164`，`Shared/CDer.lean:19,95` | `CDer := Derivation ℚ ℂ ℂ`。独立族可按任意指定值构造导子。固定系数域并分离每个索引的导子用 `CDer.algebraicIndependent_of_triangular` 处理无限族 |

`PathSpan/Spec.lean` 的 `Config` 要求两个相异普通端点，`IndepSpec.lean` 针对函数族。`Hoffman/PolylogCoeff.lean` 与 `PolylogDeriv.lean` 针对辅助字和参数。两组声明都不能直接给出特殊点数值的独立性。实际路线用上表的切向路径和几何类导子，在长度二的完整矩阵上计算。已把 `pathLi` 与本地二重积分相接，对圆盘外另证反演及分支相容。

## 长度二坐标的实现

`Orbit/Columns.lean` 由 `P.mem_bet_iff_mulVec` 和 `velocityR_mul_P` 得 `D ∘ v = P.toSys.velocityR D *ᵥ v`。若 v 的单字 0 系数消失，权 −2 的导子作用于字 01 时只需第 1 列。`Orbit/Inertia.lean` 取 U 为直线、V 为到第二穿孔的任意切向路径。对有理 Betti 向量 τ U V⁻¹ X₁ V，单字 0、单字 1、字 01 的坐标为 0、τ、−τ V[0]，且 exp(−V[0]) = ξ。导子固定 π 时，对数的整周期差被消去。

`Orbit/Comparison.lean` 使用 `PoleGauge.lean:261` 的 `frame_letter`、`Straight.lean:95,254,262` 的导数与正则化极限、`Analysis/Integral.lean` 的 `mul_inner`。由此得到任意 `ξ : ℂˣ` 在割线外的 `li2 ξ = pathLi 1 ξ`，还得到单字 1 的主支对数。独立探针 `ComparisonSmoke.lean` 覆盖 `1/3, i, -2`。权导子和相邻导子的几何前提分别列在探针打印的类型中。

## 二进 Kummer 与路径

`Schanuel/Kummer/Grading.lean` 提供 `χ`、`shift`、`shift_spec` 及各层 `tateChar`。本地 `KummerSmoke.lean` 给出同一个 σ 满足各条件的存在量词。为与上游的 `Gal(ℂ/ℚ)` 一致，先在 ℂ 上构造 σ，再用 `galRes` 限制到代数闭包。移位参数是沿路径连续提升所得的对数差。对 0 与 1 两个穿孔分别使用 z 和 1−z，后者的对数积分是 −B。本地 `EtalePaths` 和 `Winding` 已用 `Turns.of_log` 与 `Turns.galois` 将数值的二进位移接到 `ProPath.GalRel`、`PathBasis.proBetti`，见 `EtaleSmoke.lean`。

## 通过两个有理对称变换计算式 (6)

令 S 为 01−10，记基点 a 的作用在 X₀、X₁ 上分别增加 A(a) S、B(a) S。一次项来自 `Rel.loop_single`，二阶项的形状来自 `words_diff`。对从 a 到 b 的路径，令 d₀、d₁ 为其 Galois 像减原路径的两个绕数。把环路依次接在路径前后，利用纯二阶项固定，得到 A(b) = A(a) − d₁，B(b) = B(a) + d₀。

- 取 a = −i。反演 z ↦ 1/z 把 a 送到 i，一次矩阵的两列为 (−1,−1)、(0,1)，交换子乘 −1。已证路径 γ 的 d₀、d₁ 都是 0。自然性给出 −A(a)−B(a) = −A(a)，故 B(a) = 0。
- 反射 z ↦ 1−z 把 a 送到 1+i，交换两个单字。自然性给出 B(1+i) = −A(a)。从 a 到 1+i 取任意普通连接路径，有 d₀ = −v，因为 (1+i)/(−i) 乘 exp(logB(−i)) 是单位根。由换基点公式得 A(a) = v。这个 v 正是同一个 σ 的径向 Kummer 位移。
- 两个变换都先在 ℚ 上的坐标环中实现，再用 `ProPath.GalRel.map`。这里只需在二阶截断中求惯性作用，无需另行假设全阶切向基本群的公式。

## 周期右作用

上游 `MixedTate/LoopD/Qual.lean` 的 `LoopD.DQual` 同时接受数域 K、`Drive.Vertex K ι`、`Ready False`、连续的 Galois 表示、一条在比较矩阵上为零的 K 系数关系、素数、代数嵌入和 `GK K` 元素。结论是相同关系在比较矩阵右乘投影后的 Galois 矩阵上仍为零。`Proofs/HoffmanBasis.lean` 中 `LoopD.DQual.assembled` 只用于该一般周期定理。

`Curves/Integrals/Frame.lean` 的 `PathFrame.vertex` 同时使用 `compGL`、`PathBasis.gal`。本地 `NumberFieldFrame.lean` 取 `Cover.unit`、`poleDlog_basis` 和 `positiveBasis.comapHomeo`。`NumberFieldAction.lean` 用 `PathBasis.map_galMatrix_proBetti` 逐路径验证矩阵，换基是 `bettiChart`。探针为 `NumberFieldSmoke.lean`。

## 零点切向路径与共轭

`Curves/Integrals/Traverse.lean:33,95,113,121,126,237` 提供 `IsTraverse`、存在性、改变切向方向、惯性、单字指数及 shuffle。以 `ToZero` 固定从 −i 到 (0,1) 的分支。单字指数分别是 i 和 1/(1+i)。`ToZero.inertia` 在二阶截断中比较所有字。每个根覆盖的纤维搬运乘数由 `rootRatio` 给出，`ToZero.displacement` 对每一层验证。

取 a = (1+√3 i)/2。两个单位在 a 处都是六次单位根，故任取到 a 的路径 p，d = p⁻¹σ(p) 在两塔上的位移与到 (0,1) 的位移相同。由上述换基点公式，二阶环路代数在 a 处逐点固定。`Rel.anchor_conjugacy` 由实际矩阵的乘法相容性推出 d σ(v) = v d。`inertia_by_loop` 换到整格基给出所需共轭。`action_parity` 在式 (6) 中使用该 d。整个论证仅涉及两个 Kummer 塔和模 J³ 的几何环路。

## 算术群的连通分支及有理定义

`Groups/Group/Basic.lean:640` 的 `zIdentityComponent_zSubgroupClosure_mono` 处理有限指数子群。`Orbit/Component.lean` 用它从每个数域上的分支得到 `preserves_component`。 `Catalan/Representation.lean` 在整格和 Tate 直线上实现 `representation e`。对每个嵌入 e，`ComponentAction.lean` 证明算术像闭包的整个复单位连通分支保持所有代数系数关系。

`Groups/Group/Rational.lean:237,322` 处理连通分支的共轭和最小有理闭子群。`Groups/Affine/Descent.lean:124` 给出代数点的稠密性。`Orbit/RationalGroup.lean` 用这些接口证明 `preserves_rational_group`，避免对含超越矩阵元的一次关系保持直接作复合。`Catalan/RationalAction.lean` 把这个定理用于所有嵌入下的算术作用。所用有理群为包含选定复分支的最小有理闭子群，已验证它连通。没有假定固定嵌入后的任意算术像都自动在 ℚ 上有定义。

## 路径复形与几何标架的独立核对

`Curves/Cobar/Face.lean:142–159` 将最大时间置于第 0 个槽。第 0 面插入 y，最后一面插入 x。`Raw.lean:70–103` 给出各次直积、次数及交替面映射。`API.lean:424,453–461` 给出 `Cobar.path`、`toRaw`、`ofRaw` 与 `raw_retract`。`TateSpec.lean:46–54` 的 `PathTateRealization` 采用对偶后的系统。`ArchSpec.lean:15` 取 `archRule qbar`，由 `Proofs/CommonPeriodFields.lean:197` 装配。`LocalLi2/CobarSmoke.lean` 在 ℚ(i) 上的实际穿孔直线、长度 2、标架 PB 上核对 `glDual r.period = PB.toSys.P`。

## 装配后的周期接口

[`Orbit/Derivations.lean`](../Li2Project/Orbit/Derivations.lean) 装配上游的几何输入，得到权重导子与各素数方向。[`Orbit/Realization.lean`](../Li2Project/Orbit/Realization.lean) 进一步给出有限伸缩与复合路径作用。完整的 `#print`、导子展开式与依赖核对在 `LocalLi2/RealizationAudit.lean`。对于每个素数 p，`prime_velocity p` 返回同一个 E 同时给所有割线外非零代数点的公式，`prime_action p` 覆盖所有非零且不等于 1 的有理点。额外的 `PrimeVelocity.catalan_fixed` 以 i 处公式消去 G 的导数。矩阵路线的 `prime_word` 对任意有限复参数群字成立，`scaling_realization` 对每个复缩放参数成立。

## 两座根塔上的实际置换

`Tangential.lean` 的 `ToZero V` 现由真实遍历和截断的局部惯性共轭等式定义。`toZero_iff` 证明这恰好选中 `V [true] = logB (-Complex.I)` 的分支。反向计算从 01 项消去非零的 τ。

`TangentFibres.lean` 中的 `KummerCover.equation i n` 分别是 w^(2^n) = z 和 w^(2^n) = 1−z。用上游 `EtRoot.equiv` 识别 −i 处的几何纤维，`transport` 是 `FinEt.tr` 诱导的置换。`toTangent` 通向归一化值 1 的根纤维。`transport_eq` 验证同一个 d 在每一层的作用正好等于先沿 σ(p₀)、再沿 p₀⁻¹ 的置换。`transport_down` 核验与层间平方映射相容。`exchanges_sheets` 与 `odd_of_exchange` 由 w² = 1−z 上的换层推出绕数为奇数。`Transport.lean` 用此证明式 (6) 的二进系数非零，独立检查见 `TangentAudit.lean`、`SymmetricAudit.lean`。

## 三面相对上同调与八维周期矩阵

`Catalan/Cech.lean` 以第 0 个槽为较晚时间。按通常时间顺序，三面依次写为 (t,y)、(t,t)、(x,t)，交点依次为 (y,y)、(x,y)、(x,x)。`CechCorners.lean` 核对纤维积，`CechPair.lean` 核对实际端点没有三重交。点、面、方形的带号边界见 `boundary`。

`CechRaw.lean` 与 `CechProjection.lean` 给出双向链映射。把非归一化模型中的点和面分别送到它们的交替和。逆方向在方形上取 (v,w) − (v,y) − (x,w) + (x,y)，消去外侧两面。`CechHomotopy.lean` 给出同伦矩阵，`CechNormalize.lean` 接上 `Cobar.path` 和 `Block.complementary`。移位后 `Cellular.pairCell` 在第 0、1、2 次依次放入 X²、3 份 X 和 3 个点。`Cellular.bettiH2` 与 `Cellular.deRhamH2` 是归一化路径零阶上同调与此相对二阶上同调的线性同构。

`CechFrames.lean` 用 `Frames.period_pull`、`Frames.period_shift` 以及 `archRule_natural` 证明两种基一起变换后的周期和 Hodge 作用相同。装配使用 `ArchTheory.assembled` 和 `ArchTateTheory.assembled`。在 ℚ(i) 上取乘法群的一阶上同调并对偶，由 `gm_dual_hsys` 得到周期为 2πi 的 Tate 直线。`CechComparison.lean` 的 `direct_sum_comparison` 把这个直和识别为 `Arithmetic.totalP`。`CechOrbit.lean` 在同一标架上证明有理群作用保留多项式关系，再由两条路径的位移导出 `t4_relative`。此处取相对 Čech 模型作为三面并的相对复形，未用悬挂或任意奇异概形的比较定理。

## 有理点的二阶作用

`Rank/Response.lean` 在 `MT.Sheet` 的有理次数零向量上使用 `Ink.Saturated.sound`。由 `exists_pairIso` 构造直和，把两个低字母组成的观测表与任意自然算子的二阶取值组成一个线性子空间。高字母读数为零时，用 `exists_cyclic` 缩到循环对象，证明该子空间是线性映射的图。`Rank/Velocity.lean` 通过有理态射的比较关系验证右对数导数的自然性。`Rank/PathScore.lean` 把 `MT.sharp_exists`、`Ink.saturate` 与 `ArchPathRealization` 接到同一个 `Score` 上。`Rank/Law.lean` 在 ℚ(i) 上用 `Ensemble.assembled` 得到同时适用于所有配置的观测数据和泛函。

取不同有理数 s,t ∈ (0,1)，以 Xᵤ = log u、Yᵤ = log(1−u) 记数。`Rank/Frame.lean` 的比较矩阵从 Betti 到 de Rham，列依次由实路径、两个极点处的正向惯性和四个乘积确定。01 行的空列为 L(s) − L(t) − (Xₜ − Xₛ)Yₛ，两个一次列为 −τ Yₛ 和 τ Xₜ。00 行的相应三项为 (Xₜ − Xₛ)²/2、τ(Xₜ − Xₛ)、0。`Rank/Parity.lean` 用共轭在各列上的符号证明单值矩阵的对数没有偶数步长的分量。

`Rank/Bilinear.lean` 将低字母观测记为双线性型 B。固定 π 和全部素数对数的 ℚ-导子 D 满足 B(Xₜ − Xₛ, Xₜ − Xₛ) = 0 以及 D(L(s) − L(t)) = B(−Yₛ, Xₜ − Xₛ) + B(Xₜ, Yₜ − Yₛ)。取 t = s² 消去对角，再取 t = 1−s 并使用反射公式，得到 2D L(s) = B(Yₛ, Xₛ) − B(Xₛ, Yₛ)。s = 1/2 单独由反射解决。`Rank/Functional.lean` 在有限素数支撑上展开，得到 `interval_functional` 中不依赖于 s 的 ℚ-线性泛函。

## 符号的判据与超越次数

`Rank/Reduction.lean` 用 `li2_landen` 处理负数，用 `li2_cut_inversion` 和 `jump_on_cut` 处理大于 1 的两种值，端点直接求值。`Rank.rational_functional` 中的线性映射只依赖所选导子，量词覆盖每个有理数和两支。

`SymbolFamily x v` 记录两条已分开的数学输入。其一，固定 π 和所有素数对数的每个导子在 x 上都给出 v 上的有理线性泛函。其二，每个这样的泛函都可用一个还固定 G 的导子实现。`SymbolFamily.of_coordinates` 把各方向的交换子经标量扩张和 `CDer.combine` 合并为一个导子。`rational_symbol_family` 在实际二重对数上同时验证这两个条件。

令 `logField ≤ F ≤ pairLogsField`。前者为代数数、π 和所有素数对数生成的域，后者再加入 G。`LinearFamily.algebraic_iff` 把在指定子族上代数等价为落入其符号张成的子空间。用 `Fields.dSpan_le_iff` 可把原族的微分空间缩到符号基对应的子族。`Fields.rank_dSpan` 和 `Fields.ai_iff_li_differential` 随即给出 `LinearFamily.trdeg_eq`。有限族可用 `rational_trdeg_finite` 直接计算自然数 `symbolRank`，无限族由 `rational_trdeg` 保留基数，允许重复参数和逐项选支。

## 代数参数的两个方向

`Orbit/Kummer.lean` 的 `project_kummer` 对任意满足 Dπ = 0 的导子适用。把 `WeightVelocity.exists_of_generic` 的权重取为 −2，同一个投影 E 在每个代数数的对数上保留 D 的值。应用三维块中的 `derivative_li2` 得到割线外的数值公式。`Conditional/LogProjection.lean` 另证割线两侧的正确斜率和 E(G) = 0。`logList` 的 none 坐标为 2πi，各 some 坐标为参数的主对数。在它们线性无关时，`MixedTate.algebraicIndependent_logarithms` 给出可任意指定取值的导子。

乘法阶有限的 ζ 不满足这个独立性条件。改用 `MixedTate.PolylogVelocityTheorem.assembled` 在权重 2 的作用。将 `PolylogVelocity.formula` 中的自同构取为恒等，d 取 1，经路径等式得到 4(L(ζ) − conj L(ζ))。两次积分保留非实参数虚部的符号，故在 ζ ≠ ±1 时非零。定理 `root_transcendental` 以整个 F₁ 为底域。

## 固定一阶周期和单位根处各阶多重对数

`Period.velocity_ab_add` 在长度二的目标行上将原导子的作用分为权重 −2 和 −4 两项。若 D 固定 π 和 log z，前一项对 L(z) 的贡献为零。`degree_two_projection` 给出同一个权重 −4 导子，固定 F₁，并在符合这些条件的所有代数参数上保留 D 对两支的取值。

`cyclotomicPolylogField` 由 F₁ 与所有单位根 ξ 上的 `pathLi (d+1) ξ` 生成，d 遍历自然数，对应通常阶数 d+2。对高于二阶的值，用 `Paths.pathLi_match` 和二行的 `TMatrix.step` 排除权重 −4。二阶用闭圆盘级数等式核对，包括 ξ = 1。每个素数方向都固定单位根的对数和二重对数，其交换子也固定它们。于是 `cyclotomic_direction p r` 给出一个固定整个上述域的导子，同时将所有有理点两支送到 (p,r) 位置的符号系数。

`SymbolFamily x v B K` 允许将实现导数时固定的域增大到 K。独立性、代数性和秩的等价判据适用于 B ≤ F ≤ K。`cyclotomic_symbol_family` 取 B 为 π 与素数对数生成的域，K 为 `cyclotomicPolylogField`。`dirichlet_with_symbols_iff` 用上游 `DLIndex.val_mem` 的有限 Fourier 展开，将 F 选为 F₁ 加入全部本原、阶数 n ≥ 2 且 χ(−1) = (−1)^(n−1) 的 L 值所得的域。此处以 `DirichletOver.all` 为起始独立族，包含模四例子。

## 多重 ζ 值与两级基域

`Orbit/ZetaMatrices.lean` 用 `liMatrix_adjacent` 证明，去掉 Tate 因子后，相邻层的矩阵条目是有理数，故满足 Dπ = 0 的导子的权重 −2 分量固定全部 `liMatrix 1 n`。取两个此类导子的交换子，再投影到权重 −4，矩阵仍然固定。`Paths.mzvField_le` 通过 `Hoffman.Realization.assembled` 将这个结论传到全部收敛多重 ζ 值。

`zeta_log_projection` 给出固定 `zetaConstants` 的对数方向。`zeta_direction` 给出固定 `zetaPolylogField` 的素数对方向。两域都含 π、收敛多重 ζ 值及单位根处阶数 ≥ 2 的单变量多重对数，后者还加入了 F₁，因而含有全部素数对数。前者使用 `independent_over_zetaConstants`，后者使用 `zeta_symbol_family`。

`zetaAndL` 的左支为 `Hoffman.genS`，包括奇整数处的 ζ 值及索引为 `Hoffman.Multi` 的生成元。右支限制为 `DLIndex.Nontriv`。在 F₁ 上使用 `MZVOver.independent`，再用 `DirichletOver.nontriv` 在 F₁ 与多重 ζ 值的合成域上加入右支。此处没有将所有多重 ζ 值当成独立族。

## 不预先加入素数对数时的秩

`LinearFamily R x v B K` 将相同的证明用于两种标量域。符号判据用 R = ℚ，`SymbolFamily` 是这个特例。方向表用 R = ℂ，`LinearFamily.of_directions` 由逐行导子给出全部复线性泛函。首次投影只固定 π，先减去 `subtract_prime_directions` 指定的对数变化，余项通过 `Rank.rational_functional` 计算。由 `SymbolFamily.extend` 将有理符号上的泛函扩张到复向量。反向用 `zeta_prime_velocity`、`zeta_direction` 实现每一行。

`gradient` 取两类行。每个素数 p 给出 vₚ(q) 与所选分支斜率的积。每个素数对给出一个符号系数。只在代数数域上求绝对秩时，把权重导子除以 −4，得到以二重对数值本身为坐标的一行，见 `absoluteGradient`。

## 双侧族

`lips x` 的指标是 ι × Bool，固定同一参数时 false 对应下侧，true 对应上侧。固定 π 的导子在两支上的差是 2πi 乘以 log x 的导数，见 `deriv_jump`。因此指定两支相同的导数可以应用 `degree_two_projection`，将下侧值的独立性提升到底域 F₁。反向把对数和下侧的导子相加即可。

`pi_lips_iff` 适用于大于 1 的实代数参数。`pi_ratLips_iff` 允许任意有理点作为输入，在判据内同时检验位置、乘法独立性与有理符号线性无关性。`rat_lips_singleton_iff` 在含 π 并包含于 `zetaConstants` 的任意底域上成立。

`primeLips` 以 Nat.Primes × Bool 为指标。`odd_lips_independent` 将奇素数的两支放在 `zetaWithLogTwo` 上。由 `two_lips_mem` 接入 2 的两支，得到 `primeLips_of_two`。选不同的中间域，就能单独证明全素数族，或将它与 `zetaAndL` 合并。

`pi_primeLipField` 给出 π² 的成员资格、π 的非成员资格及添加 π 的扩张次数。前两项分别由显式值与 `sqrt_sum_not_mem` 得到。独立性保证清分母后的等式是多项式恒等式，再用 `degreeOf` 排除奇次的平方。用 `lips_mem_iff` 恢复 π·log p 和 L(1/p)，进而由 `primeLipField_adjoin_pi` 识别 T3 的生成域。
