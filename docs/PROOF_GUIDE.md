# 中文证明导航：从有限禁图到 Turán 谱闭包中的区间

本文面向熟悉极值超图理论的读者，说明 Chen–Liu 论文 *Intervals in the closure of the single-hypergraph Turán spectrum* 的主论证在本工程中的实际组织方式。论文版本为 `Turan-spectrum-v61.pdf`，日期为 2026 年 10 月 21 日。下列验收记录对应 `20261127T101746.308082Z-5`，完成时间为 `2026-11-27T10:24:00.139055+00:00`。

**主定理的无条件入口是 `SingleSpectrum.paper_main : SingleSpectrum.PaperMainStatement`。稀疏基图存在性、普通密度公式、B 上界和 C₅ 上界都由工程内部证明提供；全部项目模块、总公理审计及精确主定理检查已在同一次源文件保持不变的验收中通过。**

这里的“通过验收”对应实际报告中的 `verification_passed=true` 与 `main_theorem_proved=true`，不是根据源码中出现了一个 `theorem` 声明推断的。[验收报告](../verification/runs/20261127T101746.308082Z-5/report.json) 与 [VERIFICATION.md](VERIFICATION.md) 给出可复查的记录和标准。审计声明数量及运行时间见第 13 节。

## 1. 最终目标究竟是什么

### 1.1 单个禁图、普通 Turán 密度与闭包

[Turan/Spectrum.lean](../SingleSpectrum/Turan/Spectrum.lean) 明确区分两个集合：

```lean
def singleTuranSpectrum (r : ℕ) : Set ℝ :=
  {x | ∃ n : ℕ, ∃ F : RGraph r (Fin n),
    F.edges.Nonempty ∧ F.turanDensity = x}

def closedSingleTuranSpectrum (r : ℕ) : Set ℝ :=
  closure (singleTuranSpectrum r)
```

每个谱点都来自**一个具有至少一条边的有限 r-均匀禁图**。其 Turán 密度是普通的禁同构嵌入极值问题的密度：`F.Free G` 表示不存在 `Embedding F G`。工程没有通过定义把普通 Turán 密度替换为同态禁图密度或 Lagrangian 上确界。

[Turan/Basic.lean](../SingleSpectrum/Turan/Basic.lean) 先定义 `extremalNumber` 与 `extremalDensity`，由子集平均证明归一化极值数的单调性。`turanDensity` 用这些密度值的下确界定义，随后 `tendsto_turanDensity` 证明它确实是通常的极限。这使后面使用的所有 `π(F)` 都有相同的普通极值语义。

谱 `singleTuranSpectrum r` 本身是可数的，代码中有 `countable_singleTuranSpectrum`；非退化实区间只能出现在这里研究的闭包中。阅读 PDF 提取文本时要留意：上横线有时会丢失，不能由纯文本中的 `Πr` 判断该处是否指闭包。

### 1.2 精确主命题

[Targets.lean](../SingleSpectrum/Targets.lean) 中的目标是：

```lean
def SpectrumClosureHasInterval (r : ℕ) : Prop :=
  ∃ a b : ℝ, a < b ∧
    Set.Icc a b ⊆ closedSingleTuranSpectrum r

def PaperMainStatement : Prop :=
  ∀ r : ℕ, 3 ≤ r → SpectrumClosureHasInterval r
```

`a < b` 保证区间非退化，`Icc` 指闭区间，结论的集合是单个有限禁图谱的闭包。目标没有改成有限禁图族的谱，也没有改成某个抽象集合的区间性质。

三均匀部分还记录了更精确的 `ThreeUniformIntervalStatement`：存在 `ε > 0`，使

\[
[\rho,\rho+\varepsilon]\subseteq\overline{\Pi_3},
\qquad \rho+\varepsilon<\frac12,
\qquad \rho=\frac{\sqrt{4891}-52}{36}.
\]

`PaperMainStatement` 是一个 `Prop` 的定义。定义目标本身不会生成它的证明。

## 2. 从哪个入口开始阅读

首先读 [Construction/Main.lean](../SingleSpectrum/Construction/Main.lean)。最终入口为：

```lean
theorem paper_main : PaperMainStatement :=
  paper_main_of_cycle_bound
    tightFiveCycle_turanDensity_lt_twelve_twentyFive
```

`paper_main_of_cycle_bound` 接入已证明的 `sparseBaseExistence`；更早的组装接口分别保留密度公式、B 上界或稀疏存在性参数。这种分层便于独立理解和复用各段论证。最终入口实际提供了所有参数：

| 原来的数学输入 | 提供它的定理 | 入口文件 |
|---|---|---|
| 普通密度与无同态 Lagrangian 上确界相等 | `densityLagrangianBridge r` | [Turan/DensityBridge.lean](../SingleSpectrum/Turan/DensityBridge.lean) |
| `π(B) ≤ 4/9` | `fourEdgeB_turanDensity_le` | [Turan/BFree.lean](../SingleSpectrum/Turan/BFree.lean) |
| 论文 Lemma 4.1 的稀疏基图存在性 | `sparseBaseExistence` | [Construction/PartialSpreadExistence.lean](../SingleSpectrum/Construction/PartialSpreadExistence.lean) |
| `π(C₅) < 12/25` | `tightFiveCycle_turanDensity_lt_twelve_twentyFive` | [Certificate/C5/CertifiedDensity.lean](../SingleSpectrum/Certificate/C5/CertifiedDensity.lean) |

底层模块继续保留一些显式参数。判断最终主定理是否仍有数学假设，应查看**完整定理类型和实际调用链**，不能仅根据某个文件出现 `hbase`、`hbridge` 或 `hC` 就认定该输入未被证明。

下面的图展示数学依赖；完整的编译与审计记录另见第 13 节。

```mermaid
flowchart TD
    S["稀疏基图存在性"] --> A["锥构造与三次误差序列"]
    D["密度公式与有限积准则"] --> A
    D --> F["五部构造的闭包性质"]
    C["C₅ 精确有限证书"] --> F
    A --> I["固定点、间距与区间填充"]
    F --> I
    D --> U["悬挂与高均匀度转移"]
    I --> M["无条件主定理：paper_main"]
    U --> M
```

## 3. 基础对象：哪些定义对应通常的组合对象

[Hypergraph/Basic.lean](../SingleSpectrum/Hypergraph/Basic.lean) 的 `RGraph r V` 保存有限边集以及每条边的大小为 `r` 的证明。`Hom` 要求每条边的像仍是边，因而自动在每条边上单射；`Embedding` 再要求全体顶点上的单射。`TwoCovered`、`NoIsolatedVertices`、顶点限制和抽样拉回图也都是实际有限对象。

需要区分两个限制操作：`induce s` 保留原顶点类型，只删除不在 `s` 内的边；`restrict s` 把顶点类型改成 `s` 的子类型。最优支持论证通常使用后者，因为它真实移除了零权顶点。

[Lagrangian/Basic.lean](../SingleSpectrum/Lagrangian/Basic.lean) 使用论文的归一化：

\[
p_H(x)=r!\sum_{e\in E(H)}\prod_{v\in e}x_v,
\qquad \lambda(H)=\max_{x\in\Delta_{V(H)}}p_H(x).
\]

对应接口是 `polynomial`、`lagrangian`、`exists_optimal`。空顶点类型和空边集有单独处理，不需要给空单纯形随意指定一个最优向量。

[Lagrangian/Support.lean](../SingleSpectrum/Lagrangian/Support.lean) 定义 `IsOptimal` 与 `IsMinimalOptimal`，通过合并未覆盖顶点的权重证明最小最优支持两覆盖，并证明 `Hom.lagrangian_le`。`IsMinimalOptimal.restrict_lagrangian`、`restrict_twoCovered`、`restrict_noIsolatedVertices` 是后续乘积论证经常使用的接口。

[Lagrangian/Stationarity.lean](../SingleSpectrum/Lagrangian/Stationarity.lean) 沿两个正权坐标之间的质量转移求导，得到正支持上的驻点条件。这里用到的“最优权重满足导数相等”是实际证明，不是额外 KKT 假设。

## 4. Lemma 2.1 与 2.2：为什么最后仍是单个禁图

### 4.1 密度公式已经内部证明

[Turan/DensityBridge.lean](../SingleSpectrum/Turan/DensityBridge.lean) 的

```lean
RGraph.turanDensity_eq_homAvoidingLagrangianSup
```

对每个有边的有限禁图 `F` 证明

\[
\pi(F)=\sup_{F\nrightarrow T}\lambda(T).
\]

下界方向使用有限加权抽样。逆方向通过有限完全盒不等式、碰撞估计和两次极限，将普通无嵌入副本条件连接到无同态条件；相关底层模块为 `Analysis/FiniteBox`、`Analysis/FiniteCollision`、`Turan/HomDensity`、`Turan/HomSampling`。逆方向没有偷偷增加 `F` 两覆盖的限制。

`DensityLagrangianBridge` 仍是一个有用的模块接口，但 `densityLagrangianBridge r` 已经给出每个均匀度上的无条件实例。

### 4.2 有限乘积准则的输出是一个有限图

[Turan/Classes.lean](../SingleSpectrum/Turan/Classes.lean) 定义：

- `HomClosed P`：类 `P` 对逆同态封闭。
- `ClassLagrangianValues P`：类中实际有限图的 Lagrangian 值集合。
- `HighProductExclusion P d`：任意有限非空指标集上的因子都满足 `λ(Hᵢ) > d` 时，它们的实际乘积不在 `P` 中。

[Hypergraph/DenseProduct.lean](../SingleSpectrum/Hypergraph/DenseProduct.lean) 构造 `denseProduct r N d`，即所有满足 `r!|H| > dN^r` 的 `N` 点图的乘积。对每个固定 `N`，因子集合有限，因此这确实是**一个有限 r-图**，不是一个无限禁图族的简写。

[Turan/ProductCriterion.lean](../SingleSpectrum/Turan/ProductCriterion.lean) 的 `denseProduct_turanDensity_bounds` 在类的封闭性、乘积排除、上确界及明确的有限参数条件下证明；这些参数条件对充分大的 `N` 同时成立：

\[
d\le\pi(W_{N,r}(d))
\le d\,\frac{N^r}{(N)_r}.
\]

再由 `mem_closedSpectrum_of_product_criterion` 取极限得到 `d ∈ closedSingleTuranSpectrum r`。这一步是整项形式化保持“单个禁图”语义的关键：锥类、五部类和高均匀度类最终都经过这个实际有限乘积，而非直接把某个变分值宣布为谱点。

这里的结论是：这些值的任意邻域中都有一个实际有限禁图的普通密度。它不声称每个闭包值本身都恰等于某个单图密度。禁图可通过重标号放到 `Fin n` 上，且在所用的充分大参数范围内具有边，因此确实落入目标谱的定义。

## 5. 论文第 3 节：锥与局部稀疏结构

[Hypergraph/Cone.lean](../SingleSpectrum/Hypergraph/Cone.lean) 定义实际的三均匀锥：保留基图 `Q` 的三元边，并加入新顶点与每对基顶点组成的边。顶点类型使用 `Option V`，其中 `none` 是锥顶。

[Hypergraph/Sparsity.lean](../SingleSpectrum/Hypergraph/Sparsity.lean) 区分：

\[
\operatorname{Sparse}(Q):\quad |Q[S]|\le |S|-2\quad (|S|\ge2),
\]

以及 `LocallyAdmissible m`：二元共度至多 2，且上述不等式仅要求在 `2 ≤ |S| ≤ m` 上成立。不能把“局部 admissible”直接当作全局稀疏。

论文中的配置 `J` 和 `B` 使用实际边集定义。`Lagrangian/JFree.lean` 给出所需的 J-free Lagrangian 上界；`Lagrangian/SparseCone.lean` 在基图同时满足 `Sparse` 和 `CodegreeLe 2` 时给出锥的 `4/9` 上界，不能省略后一个条件。B 的上界由邻域结构、加权 Mantel、最优权重和见证序列论证组成，最终是已经验证的 `fourEdgeB_turanDensity_le`。主链使用的是这个上界，不需要把论文引用的 `π(B)=4/9` 等号的所有独立表述另行包装。

第 3 节的恢复、锥顶识别及乘积排除论证位于 `Combinatorics/ConeApex`、`ConeRecovery`、`RecoveryLocal`、`RecoveryCounting`、`ConeRestore`、`ConeClosure` 等模块。最后读 [Turan/ConeClass.lean](../SingleSpectrum/Turan/ConeClass.lean) 即可看到它们的用途：

- `ConeClass Q` 由映入“给基图加有限多个孤点后取锥”的图组成。
- `coneClass_lagrangian_supremum` 精确计算类的上确界为 `max (4/9) λ(cone Q)`。
- 在 `Q.LocallyAdmissible 12` 的前提下，`coneClass_highProductExclusion` 使用上述 B 上界证明实际有限乘积排除。
- 在相同的局部 admissible 前提下，`cone_value_mem_closedSingleTuranSpectrum` 结合密度公式给出论文 Theorem 3.1 所需的闭包归属。

增加基图孤点在这里是有意的数学步骤，用于得到正确的 `max (4/9, λ(cone Q))`，不是忽略了顶点集变化。

## 6. Lemma 4.1：已经无条件完成的替代证明

这一部分与论文采用完整 spread Steiner 三元系统的路线不同。工程实现了**常正密度阶段的三角形删除过程**，直接产生足够稠密的 spread 部分三元系统。全过程只使用有限非负权重及有限求和，不依赖测度论，也没有把随机过程的成功或准随机性保持列为未证输入。

最终入口是 [Construction/PartialSpreadExistence.lean](../SingleSpectrum/Construction/PartialSpreadExistence.lean)：

```lean
theorem partialSpreadExistence : PartialSpreadExistence
theorem sparseBaseExistence : SparseBaseExistence
```

二者都没有参数。旧的 `SpreadSTSExistence` 条件路线保留在独立模块中，供比较或复用；当前 `sparseBaseExistence` 的证明不使用它。

### 6.1 为什么只需要部分三元系统

[Construction/PartialSpread.lean](../SingleSpectrum/Construction/PartialSpread.lean) 要求每个样本 `P` 满足两个结构条件：

\[
\Delta_2(P)\le1,\qquad
|P|\ge\frac{33}{200}N^2-1.
\]

此外，整个分布满足 spread 界：

\[
\Pr(E\subseteq P)\le\left(\frac K N\right)^{|E|}.
\]

最后一个条件对任意指定的有限三元组集合 `E` 成立。它不要求每对顶点恰被一条边覆盖，因此没有 Steiner 同余条件。

从两个独立样本的并集出发，二元共度自动至多 2。把重叠造成的边数损失与实际删除边数之和控制在 `N²/64` 以内，有

\[
2\left(\frac{33}{200}N^2-1\right)-\frac{N^2}{64}
\ge\frac{5}{16}N^2\qquad(N\ge64).
\]

因此完整 Steiner 系统的全部边数并非 Lemma 4.1 的必要输入。`partial_spread_edge_margin` 正式验证了这一余量。

### 6.2 实际三角形删除过程及漂移

初始剩余图为普通完全图 `K_N`。每次从剩余图的三角形中均匀选择一个，删除它的三条二元边，并把该三元组记录到 `P` 中。不同记录三元组不共用顶点对，因此记录系统始终满足二元共度至多 1。

过程运行到

\[
T_N=\left\lfloor\frac{33N^2}{200}\right\rfloor,
\qquad p_t=1-\frac{6t}{N^2}\ge\frac1{100}.
\]

这里 `p_t` 是确定性的目标参数；在已经选择 `t` 条三元组时，实际剩余图边数恰为 `(N²p_t−N)/2`。证明保留了这一有限规模修正项。

`TriangleStateGood t P` 同时要求二元共度、`|P|=t` 和所有不同顶点对的公共邻居数满足

\[
|Y_{uv}(t)-Np_t^2|\le\frac{N}{10^8}.
\]

[Construction/TriangleKernel.lean](../SingleSpectrum/Construction/TriangleKernel.lean) 定义实际条件转移核：在好状态且可选三角形非空时均匀选择；否则保持原状态。证明成功时会排除这次停止，因此定义停止过程并没有假定原过程可以持续到终点。

实际计数在 `Hypergraph/TrianglePacking`、`TriangleRemoval`、`TriangleRemovalCounting` 中完成，包括

\[
3Q_t=\sum_{uv\in E(G_t)}Y_{uv},
\]

以及对 `u ≠ v` 的精确总下降量

\[
\sum_{\triangle\in G_t}\bigl(Y_{uv}(G_t)-Y_{uv}(G_t-\triangle)\bigr)
=\sum_{w\in N(u)\cap N(v)}
\bigl(Y_{uw}+Y_{vw}-\mathbf1_{uv\in E(G_t)}\bigr).
\]

每步公共邻居数的变化绝对值至多 2，会影响一个指定顶点对的三角形选择至多有 `N²` 个。纯标量估计 `Analysis/TriangleDriftBounds` 把这些恒等式变成：在好状态下，`Q_t ≥ N³/10⁸`，条件平均漂移与目标漂移的误差至多

\[
\frac{10^9}{N^2}(E_t+1),
\]

其中 `E_t` 是全部顶点对误差的最大值。目标轨道的一步变化保留了精确的 `36/N³` 项：

\[
Np_t^2-Np_{t+1}^2=\frac{12p_t}{N}-\frac{36}{N^3}.
\]

### 6.3 有限历史、噪声与首次退出

`Probability/FiniteLaw` 的概率对象是有限集合上的权重，满足非负及总和为 1。`FiniteHistory S T` 记录 `T+1` 个状态，转移核只能读取已经写入的前缀。这样“适应性”和“过去保持不变”都是明确的定义与定理。

关键模块及作用如下：

| 模块 | 关键数学内容 |
|---|---|
| [RareIncrement.lean](../SingleSpectrum/Probability/RareIncrement.lean)、[RareIncrementSupport.lean](../SingleSpectrum/Probability/RareIncrementSupport.lean) | 稀有有界增量的中心化指数矩；界只需在正权转移上成立 |
| [FiniteHistorySupport.lean](../SingleSpectrum/Probability/FiniteHistorySupport.lean) | 正权历史由实际可能的转移组成；传播状态不变量 |
| [FinitePreservation.lean](../SingleSpectrum/Probability/FinitePreservation.lean) | 过去噪声在最终历史法则下的分布与当时边缘分布相同 |
| [FiniteHistoryConcentration.lean](../SingleSpectrum/Probability/FiniteHistoryConcentration.lean) | 对全部观测量、全部时间的联合尾界 |
| [FiniteHistoryTracking.lean](../SingleSpectrum/Probability/FiniteHistoryTracking.lean) | 误差等于初误差、中心化噪声和累计漂移误差之和 |
| [StoppedTracking.lean](../SingleSpectrum/Analysis/StoppedTracking.lean) | `finite_system_no_first_exit`，漂移估计只要求在此前的好状态上成立 |

取

\[
\eta=\frac{10^{-8}}{4e^{10^9}},
\qquad \theta=\frac{\eta}{8\cdot10^8}.
\]

实际过程的联合噪声失败概率由 `triangleNoise_failure_probability` 控制为

\[
4N^4\exp\!\left(-\frac{\eta^2N}{16\cdot10^8}\right).
\]

`triangleHistory_good_of_small_noise` 从初始误差恰为 2 开始，利用首次退出论证证明所有时刻保持好状态；它并不预先假设 `good 0` 或最终成功。`triangleSuccessfulHistories_probability` 由此得到充分大 `N` 时成功事件的概率至少为 `1/2`。

### 6.4 Spread、条件化与有限修复

每个指定的尚未选择三元组，其下一步被选中的概率至多为 `10⁸/N³`。`Probability/SequentialSpread` 对实际适应性选择过程证明有限集合包含概率界，结合 `T_N ≤ N²` 得到

\[
\Pr(E\subseteq P_{T_N})\le (10^8/N)^{|E|}.
\]

条件化到成功事件后，概率至多放大 2 倍。对非空 `E`，用 `2a^{|E|} ≤ (2a)^{|E|}` 吸收该因子；空集另用概率至多 1 处理。这给出实际常数 `K=200000000`。

条件分布的样本类型是成功事件的子类型。因此每个样本都满足二元共度和边数条件，甚至原分布赋予零权的样本也满足这些结构字段。这里没有把“几乎处处成立”误写成结构中要求的逐样本成立。

`Construction/SpreadTriple`、`LocalRepair`、`MediumSparsity`、`SpreadTripleRepair`、`PartialSpreadRepair` 接着给出有限并集、坏记录计数、期望估计和删边修复，产出 `SparseBaseWitness δ Q` 的三个确切条件：

1. `Q.LocallyAdmissible 96`。
2. 对 `96 ≤ |S| ≤ δ|V(Q)|`，有 `|Q[S]| ≤ |S|²/48`。
3. `|Q| ≥ 5|V(Q)|²/16`。

`partialSpreadExistence` 用已经证明的最终参数界选择统一的 `N₀`；`sparseBaseExistence` 再把它接入修复定理。这是无条件存在性证明，而不是把一个更弱的随机存在性假设改了名字。

### 6.5 为什么常数极保守，只声称充分大规模

`N ≥ 10000` 只是漂移估计的一项局部条件，**不能单独推出过程成功**。成功还要求 Gronwall 余量和指数尾界满足相应不等式。`Analysis/TriangleProcessParameters.lean` 证明这些条件最终同时成立。

`10⁸`、`10⁹` 及 `e^{10⁹}` 的选择用于让有限估计有充分余量，而非优化可计算规模。证明给出固定正 `δ` 和一个存在的规模阈值，没有给出有用的小型数值阈值。这与主定理只需“充分大的序列项”和“某个正区间长度”的用途一致。

## 7. 第 4 节的变分估计与三次误差序列

[Lagrangian/ConeWeights.lean](../SingleSpectrum/Lagrangian/ConeWeights.lean) 把最优支持和驻点条件接到真实的锥上。若某个基子图 `R ⊆ Q` 的锥 Lagrangian 大于 `4/9`，则最优权重中每个基顶点的权重至多为

\[
\frac{20}{\delta N}.
\]

该结论包括删边后保留的孤点，并通过真正的正权支持限制处理零坐标。删除一条基边的多项式差为 $6x_ux_vx_w$，因此越过目标值时的单步变化至多

\[
6\left(\frac{20}{\delta N}\right)^3
=\frac{48000}{\delta^3N^3}.
\]

`exists_cone_subgraph_near_threshold_of_locallyAdmissible` 完成这项删边选择。[Construction/SparseSequence.lean](../SingleSpectrum/Construction/SparseSequence.lean) 的 `exists_cubic_cone_sequence` 随后构造实际基图序列 `R n`，并最终满足

\[
\frac{1}{9(n+1)}\le a_n-\frac49
\le\frac{1}{9(n+1)}+
\frac{48000/\delta^3}{(n+1)^3},
\qquad a_n=\lambda(\operatorname{cone}(R_n)).
\]

使用 `Fin (n+1)` 是为了避开零分母。若用实际基图阶数 `N=n+1` 作索引，就是 `1/(9N)` 的主项；不能在保持同一个索引的同时把 `n+1` 随意替换为 `n`，再仍声称误差是三次量级。

### 与论文 Theorem 1.4 的关系

主链把上述 `a_n` 通过锥类和有限乘积准则放入 $\overline{\Pi_3}$，随后直接在这个闭集上进行分析。这提供了主定理所需的全部序列输入。论文第 8 节也明确说明，式 (4.11) 的锥值可以直接用于 Proposition 6.4。

论文 Theorem 1.4 单独表述为实际禁图 `F_n` 的密度序列。现有有限乘积逼近定理提供逐项逼近的数学工具，但工程目前没有另外封装一个具名的完整 Theorem 1.4 禁图序列端点。**本导航不把已验证的锥 Lagrangian 序列冒称为已独立包装的 `π(F_n)` 序列。**

[Analysis/Sequence.lean](../SingleSpectrum/Analysis/Sequence.lean) 用上述显式双边不等式代替先建立一套 `BigO` 接口，证明：

- `cubic_error_tendsto`：收敛到 `4/9`。
- `cubic_error_eventually_strict_decrease`：最终严格下降。
- `cubic_error_spacing`：相邻超额量之比趋于 1。

这些都是带 `∀ᶠ n in atTop` 的最终量词结论；后续代码真实丢弃有限初段，不要求小规模项也满足估计。

## 8. 第 5 节：五部变分式为什么保持谱闭包

### 8.1 变分运算对应实际构造

[Analysis/FivePart.lean](../SingleSpectrum/Analysis/FivePart.lean) 定义

\[
\operatorname{fivePart}(a)
=\max_{x\in\Delta_5}\left(\sum_{i=1}^5a_i x_i^3+6e_3(x)\right).
\]

`Hypergraph/Substitution` 构造五个实际内部图及全部跨三个不同部分的三元边；`Lagrangian/Substitution.lagrangian_substitution` 证明其 Lagrangian 恰等于上述 `fivePart`，不是只证明一侧不等式。

### 8.2 染色刚性与支持条件

[Combinatorics/CliqueProduct.lean](../SingleSpectrum/Combinatorics/CliqueProduct.lean) 证明 Greenwell–Lovász 所需的有限乘积结论：独立集大小界、等号时为坐标纤维，以及正规 `q` 色染色由一个坐标及颜色置换给出。证明使用团分解和矩形恒等式。

`CycleColoring` 在实际紧五圈及其幂上证明合法染色的刚性。`legal_tightFiveCycle_constant_or_injective` 对任意颜色类型有效，因而也能用于模板替换。`ColoringExtension`、`ComponentColoring`、`MultiProductColoring` 完成沿影图和有限乘积的传播。

`CycleComponents` 定义由 C₅ 副本及边内合并规则生成的等价关系。关键的 Lemma 5.3 接口为

```lean
cycleComponentsUniversal_of_full_support_optimal
```

它明确要求一个**全正支持的最优权重**以及 `π(C₅) < λ(H)`。任意图直接附加孤点会破坏全局分量唯一性，所以不能省略支持条件。后续 Proposition 5.4 的接口通过实际最小最优支持限制获得两覆盖、无孤点和分量唯一性，然后证明乘积染色只依赖一个坐标。

### 8.3 类、上确界与普通密度

`Turan/FivePartClass` 的 `FivePartAvoiding F` 要求存在合法五色染色，且颜色 `j` 内没有 `F j` 的同态。`FivePartSupremum` 证明其 Lagrangian 上确界恰为五部变分值；`FivePartProduct` 用刚性与最小支持证明高 Lagrangian 因子的乘积不属于该类。

[Turan/FivePartClosure.lean](../SingleSpectrum/Turan/FivePartClosure.lean) 再使用有限乘积准则与 `continuous_fivePart`，得到

```lean
closedSingleTuranSpectrum_closedUnderFivePart
```

该可复用接口显式保留 `hbridge` 与 `hC : π(C₅) < 12/25`；最终主链分别以 `densityLagrangianBridge` 和 `tightFiveCycle_turanDensity_lt_twelve_twentyFive` 提供它们。这里出现 `12/25` 的原因可直接从均匀五部权重看出：对非负内部参数，跨部三元边已经贡献

\[
6\binom53\left(\frac15\right)^3=\frac{12}{25}.
\]

因此所需的 C₅ 上界是严格小于这一通用下界，而不要求求出精确的 `π(C₅)`。

## 9. 第 6 节：降维、固定点与填满区间

### 9.1 五变量最大化真实降到一变量

[Analysis/FivePartReduction.lean](../SingleSpectrum/Analysis/FivePartReduction.lean) 证明 `fivePartMap_eq_reducedFivePart`，其中 `fivePartMap a t = fivePart ![a,a,a,a,t]`，而

\[
\begin{aligned}
P_{a,t}(u)
&=\frac{a+6}{16}(1-u)^3
 +\frac94u(1-u)^2+t u^3,\\
f_a(t)&=\max\left\{a,\max_{0\le u\le1}P_{a,t}(u)\right\}.
\end{aligned}
\]

`t` 已由 `u=1` 实现，故公式不需再列一个独立的 `max t`。实际公开等式只要求 `a ≥ 4/9`；固定点与后续斜率估计另外明确写出各自需要的参数范围。

降维证明先用四变量平方和证书处理边界，再比较合并及均分两个前四坐标的变化，迫使超过边界值的最大化点具有四个相等坐标。这里没有用“由对称性可设相等”代替优化证明。

### 9.2 首个固定点及其谱归属

[Analysis/FixedPoint.lean](../SingleSpectrum/Analysis/FixedPoint.lean) 定义

\[
R(a)=\frac{a-12+\sqrt{(a-12)^2+108}}8,
\qquad 16R(a)^2+4(12-a)R(a)-27=0.
\]

`fixedPoint_base` 证明 `R(4/9)=ρ`。`PolynomialBounds` 通过配方证明首个固定点性质与所需区间上的斜率界。

[Analysis/Iteration.lean](../SingleSpectrum/Analysis/Iteration.lean) 的 `FirstFixedPointIterationData.tendsto_iterate` 证明迭代真正趋于首个固定点，`fixed_mem_of_invariant_closed` 再推出该点属于闭集。因此 `R(a_n) ∈ K` 是由迭代、闭性和五部不变性推导的结论，不是区间填充阶段额外假定的谱事实。

间距传递使用已经证明的精确差商

\[
R(a)-R(b)=
\frac{(a-b)R(b)}{4(R(a)+R(b))+12-a},
\]

从 `a_n−4/9` 的相邻比趋于 1 得到 `R(a_n)−ρ` 的相邻比也趋于 1，无须先建立平方根导数的渐近展开。

### 9.3 收缩与覆盖如何配合

在 `4/9 ≤ a ≤ 4/9+10⁻⁶`、`ρ ≤ s < t ≤ R(a)` 上，`reducedFivePart_slope_bounds` 给出

\[
\frac{t-s}{125}\le f_a(t)-f_a(s)\le\frac{t-s}{64}.
\]

令 `b_n=R(a_n)`。比值趋于 1 保证最终

\[
\frac{b_{n+1}-\rho}{b_n-\rho}>\frac{124}{125}.
\]

结合斜率下界和 `f_{a_n}(b_n)=b_n`，得到 `f_{a_n}(ρ) ≤ b_{n+1}`。于是连续映射 `f_{a_n}` 的像覆盖相邻条带 `[b_{n+1},b_n]`；斜率上界负责放大空隙的逆像。

### 9.4 不需要假定“最长空隙存在”

[Analysis/GapFilling.lean](../SingleSpectrum/Analysis/GapFilling.lean) 采用全部空区间长度的上确界。

如果 `[ρ,b₀]` 中有点不在闭集 `K` 内，闭性给出一个正长度开区间，内部避开 `K`。利用该区间的中点和 `b_n → ρ`，找到包含它的相邻条带；中间值定理产生两个端点的原像，严格单调性和 `K` 的不变性保证原像区间也避开 `K`。`1/64` 收缩界使其长度至少扩大 64 倍。

抽象定理 `interval_subset_of_gap_expansion` 实际只需扩大至少 2 倍：选一个长度超过所有空隙长度上确界一半的空区间，扩大后便超过上确界，矛盾。整个证明不需要补集分量的最大元，也不需要先构造一个最长空隙。

`IntervalFromSequence.closed_set_interval_of_reducedFivePart` 和 `PaperAnalysis.closed_set_interval_of_cubic_approximation` 把所有步骤组装起来，包括最终参数范围、丢弃有限初段、固定点归属与正长度。最后的区间长度是真正的 `b_N−ρ > 0`，并非新增的存在性输入。

## 10. 第 7 节：从三均匀区间到所有 r ≥ 4

令 `r=k+3`。`Hypergraph/Suspension` 把每条三元边与同一组 `k` 个锚点合并成 r-边。[Lagrangian/Suspension.lean](../SingleSpectrum/Lagrangian/Suspension.lean) 用质量分配及 AM–GM 证明精确公式

\[
\lambda_r(\operatorname{susp}_k H)
=\gamma_r\lambda_3(H),\qquad
\gamma_r=\frac{9r!}{2r^r}>0.
\]

选择

\[
q=r(r-1)+1,\qquad
c_r=\frac{(q)_r}{q^r}>\frac12.
\]

`Analysis/CrossingDensity` 对这一严格大于 `1/2` 的界给出有限乘积证明；`ColorThreshold` 给出缺一个颜色时的严格阈值差。`Analysis/SymmetricTupleWeights` 通过对称化和重复坐标拆分证明论文式 (7.4) 所需的不等式，没有把 Muirhead 不等式作为未证输入。

`Lagrangian/LegalColorCount.legalColoring_constant_or_surjective_of_full_support_optimal` 证明：当 `r ≥ 4`、存在全正最优权重且 `λ(H)>c_r` 时，合法 `q` 色染色恒定或满射。最小最优支持包装负责在后续应用中满足这些条件。一般均匀度的网格传播、列约化和 suspension 因子移除由 `GeneralColoringExtension`、`ColumnReduction`、`SuspensionAnchors`、`SuspensionRemoval` 等实际组合模块完成。

`Turan/SuspensionClass` 定义论文中的悬挂避免类；`ReinforcedClass` 再构造具有 `q` 个颜色类的增强类，只有一个指定颜色类允许内部悬挂结构，其余类内部没有边。`ReinforcedProduct` 对实际有限乘积证明 Proposition 7.5 所需的排除，`ReinforcedSupremum` 精确计算类的 Lagrangian 上确界。

最终的变分映射是 [Analysis/UniformityTransfer.lean](../SingleSpectrum/Analysis/UniformityTransfer.lean) 中的 `transferMap r`：

\[
\Psi_r(a)=\max_{x\in\Delta_q}
\left(\gamma_r a x_0^r+r!e_r(x)\right).
\]

工程证明其连续性及双边斜率界

\[
\gamma_rq^{-r}(b-a)
\le\Psi_r(b)-\Psi_r(a)
\le\gamma_r(b-a)
\qquad(0\le a\le b).
\]

下界保证严格单调；只证明连续性并不足以保证一个非退化区间的像仍非退化。`TransferRange` 同时验证所需参数范围内 `c_r ≤ Ψ_r(a) < 1`。

[Turan/UniformityTransfer.lean](../SingleSpectrum/Turan/UniformityTransfer.lean) 先对单个禁图密度应用有限乘积准则，再以连续性扩展到闭包，得到 `transferMap_closedSpectrum_mem`。由于三均匀区间位于 `[0,1/2)`，而 `c_r>1/2`，整个区间均在有效范围内。最后 `Targets.spectrumClosureHasInterval_of_transfer` 用中间值定理和严格单调性，得到高均匀度的非退化闭区间。

## 11. C₅ 有限证书：精确数值、图论语义与密度上界

### 11.1 已证上界与精确归一化

紧五圈是实际边集 `{012,123,234,340,401}`。证书证明

\[
\pi(C_5)\le\frac{479}{1000}<\frac{12}{25}.
\]

具体有限断言对六点 C₅-free 三图 `H` 验证

\[
216000000\,|E(H)|+\operatorname{codeScore}(H)
\le2069280000.
\]

六点三元边共有 `binom(6,3)=20` 个，故归一化正好是

\[
\frac{2069280000}{216000000\cdot20}=\frac{479}{1000}.
\]

`codeScore` 使用全部 `6!=720` 个置换的对称化**总和**。常数已经与该定义匹配，不能再额外除一次 720。[DensityFromCertificate.lean](../SingleSpectrum/Certificate/C5/DensityFromCertificate.lean) 写出了精确的归一化和从有限断言到普通 Turán 密度的推导。

### 11.2 正半定性与抽样语义都要验证

证书使用七个整数核矩阵。`Analysis/FiniteGram` 把精确整数 Gram 恒等式转成实数二次型非负性；具体 `Block0` 至 `Block6` 的全部恒等式都由有限内核检查证明；最后的整体验收重新检查这些模块及其依赖。

`Lagrangian/FlagSampling`、`ScoreExpectation` 把这些正半定核的贡献解释为独立加权抽样下的非负期望。`Turan/FlagCertificate` 再借助已证密度公式，推导普通禁嵌入副本问题的上界。这里需要真实图编码、抽样拉回图、置换和整数评分之间的语义等式，不能只验证一个与图论未连接的数表。

六点编码为 `BitVec 20`。有限覆盖先把前五个位置重标号到 34 个表项之一，再检查每种第六点扩张的 1024 种选择。每条覆盖记录提供一个具体 C₅ 副本，或者一个到某个代表的具体置换。

**835 个代表只需构成经过核验的覆盖列表，不要求是一份无重复、最小或精确同构类型分类。** 所需逻辑是：每个 C₅-free 输入都能由已验证的表和置换转到列表中某项，且每项满足评分界。重复或冗余表项不影响此推理。相反，“程序枚举出了 835 项”本身不证明覆盖；`RootCheck`、`ExtensionChecks`、`Coverage` 和 `RepresentativeBounds` 的连接缺一不可。

### 11.3 从完整有限检查到普通 Turán 密度

全部 1,024 条五点归一化记录、34 组共 34,816 条扩张记录和 835 项代表评分界，都经过 Lean 的精确检查。实际置换枚举与分类见证表的连接也已经证明；用于减少计算的位打包及评分变换由等式连接到原始 `codeScore`，没有改变 `CertifiedBound` 的含义。

[CertifiedDensity.lean](../SingleSpectrum/Certificate/C5/CertifiedDensity.lean) 的 `finite_six_vertex_bound` 把覆盖、代表界与真正的 `tightFiveCycle.Free H` 连接，随后通过已证抽样语义给出：

| 终点 | 结论 |
|---|---|
| `tightFiveCycle_turanDensity_le` | `π(C₅) ≤ 479/1000` |
| `tightFiveCycle_turanDensity_lt_twelve_twentyFive` | `π(C₅) < 12/25` |

第二个终点正是 `Construction/Main.lean` 传入 `paper_main_of_cycle_bound` 的证明。完整数值检查和最终总审计的实际通过记录见第 13 节；Python 预处理、浮点优化或数据文件自身均不构成这两个定理的证明。

## 12. 论文与模块的阅读索引

| 论文位置 | 数学职责 | 建议首先查看的模块或接口 |
|---|---|---|
| Theorem 1.1 | 单个有限禁图谱闭包中的区间 | `Targets.PaperMainStatement`；`Construction/Main.paper_main` |
| Lemma 2.1 | 密度公式、最优支持与同态单调性 | `Turan/DensityBridge`；`Lagrangian/Support` |
| Lemma 2.2 | 用单个有限乘积逼近类的变分上确界 | `Turan/ProductCriterion.mem_closedSpectrum_of_product_criterion` |
| Theorem 2.4 | 完全图乘积的极值独立集与染色 | `Combinatorics/CliqueProduct` |
| Theorem 3.1 | 局部 admissible 锥的闭包归属 | `Turan/ConeClass.cone_value_mem_closedSingleTuranSpectrum` |
| Lemma 4.1 | 足够稠密且局部稀疏的实际基图 | `Construction/PartialSpreadExistence.sparseBaseExistence`；本工程使用 triangle-removal 替代路线 |
| Lemma 4.2 与第 4 节选择步骤 | 最优基权重界、删边误差、锥序列 | `Lagrangian/ConeWeights`；`Construction/SparseSequence` |
| Theorem 1.4 对主定理所需的序列后果 | 三次误差、最终下降、间距比趋于 1 | `Analysis/Sequence`；当前主链直接使用闭包中的锥值 |
| Lemmas 5.1–5.3、Proposition 5.4 | 合法染色、C₅ 分量与乘积刚性 | `CycleColoring`、`ColoringExtension`、`ComponentLagrangian`、`MultiProductColoring` |
| Theorem 1.5 | 五部构造保持谱闭包 | `Turan/FivePartClosure.closedSingleTuranSpectrum_closedUnderFivePart` |
| Lemma 6.1 | 五变量优化降维 | `Analysis/FivePartReduction.fivePartMap_eq_reducedFivePart` |
| 第 6 节固定点与 Proposition 6.4 | 迭代归属、重叠、空隙排除 | `FixedPoint`、`Iteration`、`GapFilling`、`IntervalFromSequence`、`PaperAnalysis` |
| Lemmas 7.2–7.4、Proposition 7.5 | suspension 因子移除与一般合法染色 | `SuspensionRemoval`、`SymmetricTupleWeights`、`LegalColorCount`、`ReinforcedProduct` |
| Theorem 7.1 | 连续严格递增的高均匀度谱转移 | `Analysis/UniformityTransfer`；`Turan/UniformityTransfer` |
| 所需的 `π(C₅)<12/25` | 已证精确有限证书与抽样密度上界 | `Certificate/C5/CertifiedDensity` |

这些行说明主论证的对应关系，不声称论文中的每个独立陈述、推论或最优常数都有同名的最终 Lean 定理。特别是 Hausdorff 维数、Lebesgue 测度和可数序嵌入推论，应在其各自端点存在并通过验证后另行确认。

## 13. 如何判定“证明已完成”

### 13.1 三个不同层次

阅读工程时，应区分：

1. **目标已定义**：例如 `PaperMainStatement : Prop`。
2. **带参数的推理已证明**：例如 `paper_main_of_cycle_bound hC`。
3. **所有输入已经提供，精确目标的无条件证明实际通过完整验收**。

`paper_main` 已在记录的最终验收中达到第 3 层。可复用的条件组装仍存在于第 2 层，但不是用它们的公理输出代替了无条件终点的检查。

尤其需要注意，`#print axioms paper_main_of_cycle_bound` 只列标准三个公理是正确且有意义的，但 **`hC` 是定理参数，不会作为额外公理列出**。因此条件定理的干净公理输出不能代替证明该参数。

### 13.2 允许的基础公理与禁止的逃逸方式

验收允许 Lean/Mathlib 常用的三个基础公理：

```text
propext
Classical.choice
Quot.sound
```

不允许 `sorry`、自定义数学公理或 `native_decide`。有限证书允许通过 Lean 内核核验的普通 `decide` / `decide +kernel` 路线；辅助生成的声明也属于审计范围。数值搜索程序、外部半正定优化结果或未核验的计算输出只能提供候选数据。

无条件稀疏构造还保留了专门的 16 项端点审计 [TriangleProcessAudit.lean](../audit/TriangleProcessAudit.lean)，便于单独研究该替代证明。最终接受整个工程的依据是下面的全声明审计与精确主定理检查，而不是把早期局部日志当作总验收。

### 13.3 最终验收记录与复现

迁移到 Lean 模块系统后，验收同时检查原主定理 `SingleSpectrum.paper_main` 和 Palomar 入口 `SingleSpectrum.interval_in_closure_of_single_turan_densities`。313 个证明模块中的 11,338 个声明均通过公理审计，319 条验收命令全部成功。可查阅[迁移后的验收报告](../verification/runs/20261127T145415.431697Z-24344/report.json)和[两个主定理的公理输出](../verification/runs/20261127T145415.431697Z-24344/0319-main-theorem.log)。下表保留迁移前 312 个模块的验收记录，供核对原始证明。

[VERIFICATION.md](VERIFICATION.md) 规定的流程检查固定的 Lean/Mathlib 版本、全部项目模块的聚合覆盖、真实全模块与默认 Lake 目标构建、全部项目声明的传递公理依赖，以及源文件集合和哈希在验证期间保持不变。

逐模块实际运行 `lake --fail-fast build +Module:olean`，最后执行一次 `lake --rehash --fail-fast build`，对全聚合依赖重新计算哈希，再运行总公理审计和精确主定理检查。省去每个模块重复的 `--rehash` 只改变重复读取的开销，不省略最后的聚合重算或源码 SHA-256 一致性检查。

记录的验收实际接受了以下完整程序：

```lean
import SingleSpectrum

example : SingleSpectrum.PaperMainStatement := SingleSpectrum.paper_main

#print axioms SingleSpectrum.paper_main
```

| 记录项 | 实际验收值 |
|---|---|
| 验收编号 | `20261127T101746.308082Z-5` |
| 完成时间（UTC） | `2026-11-27T10:24:00.139055+00:00` |
| 构建的项目模块数 | 312 |
| 总公理审计中的项目模块数 | 312 |
| 审计的全部项目声明数 | 11,269 |
| 其中定理声明数 | 9,333 |
| 其中私有声明数 | 7,515 |
| 串行 Lake 构建命令耗时之和 | 361.481 秒 |
| 整次验收经过的时间 | 373.831 秒 |

定理与私有声明两个子类可以重叠，不能把它们相加视为总声明数。构建耗时是报告所列构建命令时长之和，不是 CPU 时间，也不包括此前的探索、证书搜索或局部验证。

可复查 [完整验收报告](../verification/runs/20261127T101746.308082Z-5/report.json)、[总公理审计日志](../verification/runs/20261127T101746.308082Z-5/0317-all-axioms.log) 与 [精确主定理日志](../verification/runs/20261127T101746.308082Z-5/0318-main-theorem.log)。报告中的 `verification_passed`、`main_theorem_proved`、`all_axioms_audit_passed`、`main_typecheck_succeeded` 和 `source_unchanged` 均为 `true`。

这些结论对应报告记录的源码快照。若数学源文件、审计程序或构建配置改变，应重新运行验收；单独通过结构预检不会生成主定理证明。上述范围说明仍然适用：所证明的是论文主定理及其实际依赖链，并不自动生成论文每个独立推论或 Theorem 1.4 的另一个完整序列包装。
