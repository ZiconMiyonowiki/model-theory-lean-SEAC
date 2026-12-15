# 证明路径与范围

## 从原簇到等维严格块

1. [Reduction](../SEAC/Reduction.lean) 和 [Slice](../SEAC/Slice.lean) 在有限超越次数的扩域上处理维数高于 $n$ 的情形。记录整数投影的维数截断、加法投影维数及原点组的自由性。最后用固定参数的自同构回到原簇，保留原维数的泛性。
2. [Critical](../SEAC/Critical.lean) 和 [Cases](../SEAC/Cases.lean) 在有理行空间上表述临界性。真临界要求秩严格介于 $0$ 和 $n$ 之间。最大行空间作为旗的终点，每个相邻区间不允许再插入临界空间。
3. [FlagBounds](../SEAC/FlagBounds.lean) 控制商块的秩、加法维数及加法余维。[FlagRelative](../SEAC/FlagRelative.lean) 把代数闭相对基域上的严格泛点转成分块所需的自同构。分块时保留前块已解的坐标。
4. [Relative](../SEAC/Relative.lean) 的 `strong_of_strict` 覆盖 $n\le3$、$n=4$、$n=5$ 有真临界投影、$p\le2$、$p=n$ 和秩增量至多 $4$ 的极大临界旗。其三项输入 `LowPoints`、`DominantPoints`、`FourPoints` 分别是 $p\le2$、$p=n$ 和 $(n,p)=(4,3)$ 的严格等维泛点问题。

## 占优加法投影

[`dominant_points`](../SEAC/Dominant.lean) 单独证明了 `DominantPoints`，从而 [`strong_of_dominant`](../SEAC/Blocks.lean) 能够直接应用。关键的量词顺序如下。

1. `Ax.uniform_all` 在实际指数点之前固定主开条件。相对 Schanuel 下界给出满超越次数，或者乘法坐标落在基域且出现加法仿射平面。
2. `Pos.cover_plane` 用有限表控制第二种情形。表中记录可能的非零有理方向或固定坐标值。函数域关系和整数短关系给出随半径次幂以下的增长估计。
3. `Geo.avoid_bad` 在给定主开条件下构造有范数控制的候选点，同时避开表中指定的方向和水平集。所需次数界先于有限表确定。
4. 两个主开条件相乘，选取充分大的同一尺度并使用上述估计，排除第二种情形。最后用独立的占优分块结论回到原簇。

## 有限秩指数点的计数

在第 102 篇第 1 节中，$A$ 是事先选定的有限维有理空间，含 $2\pi i$。以下证明给出固定主开集上 $z\in A^n$ 的坏点上界，开集先于半径选定。文献输入的 Lean 类型与出处见[外部前提](References.md)。

1. 若乘法坐标代数相关，[FiniteRankPure](../SEAC/FiniteRankPure.lean) 取极小消失子和。清除公共相位补空间上的分母后，常系数陪集结论把一个非零字符值限制在有限集内。利用乘法自由性去掉这些水平集。
2. 若乘法坐标代数独立，[FiniteRankFamily](../SEAC/FiniteRankFamily.lean) 固定有限个方程的极小消失子和。[FiniteRankTwist](../SEAC/FiniteRankTwist.lean) 排除所有支撑差共同消去某个非零整数列的可能。这一步需要严格性。秩一时还用加法自由性。
3. [FiniteRankJoint](../SEAC/FiniteRankJoint.lean) 证明统一分母和非周期列的对数界。各个方程的整周期近似可以不同。[FiniteRankLists](../SEAC/FiniteRankLists.lean) 处理周期列的剩余类，得到乘法坐标的有限表。[FiniteRankFibers](../SEAC/FiniteRankFibers.lean) 在主开集上对每个乘法值求出加法纤维的统一大小上界。
4. [`article102`](../SEAC/FiniteRankReal.lean) 给出复系数非空主开集，乘法像维数小于 $n$ 时完全排除上述坏点，对所有 $R\ge2$ 给出 $C(1+\log R)^e$ 的计数上界。主线使用 [`cover_from_log`](../SEAC/FiniteRank.lean)，由相对基的 $\exp(A)\subseteq K$ 将开集取在 $K$ 上。它给出随半径增长比任意正幂都慢的有限表。

## 加法投影为曲线

对维数等于秩的严格块，[CurveLocus](../SEAC/CurveLocus.lean) 把 $K$ 上的元组方程转成复系数相对超曲面。这里用 `liftEqn` 交换两组多项式变量，保留任意预先给定的不消失条件。

* [CurveAnnuli](../SEAC/CurveAnnuli.lean) 复用 EAC21 的圆环避坏结论，控制参数化的重复度，并估计全部坐标的范数。所得点数下界为 $cR^d$，范数上界为 $C R^D$，其中 $0<d\le D$。证明允许两个指数不同。[CurveGrowth](../SEAC/CurveGrowth.lean) 把它转成整数尺度上的结论。对每个充分大的 $m$，有至少 $m$ 个相异候选点，范数至多 $m^b$。
* [CurveFree](../SEAC/CurveFree.lean) 在 `Ax.uniform_all` 选定的开集内证明，非泛指数点必有全部加法坐标落入 $A$。若有坐标在 $A$ 外而乘法坐标全在 $K$ 中，相对 Schanuel 下界迫使加法超越次数至少为一。这已经达到加法曲线维数，故任何取值在 $A$ 内的非零整数行关系都会与加法自由性矛盾。
* [`Curve.generic_points`](../SEAC/Curve.lean) 同时满足计数开条件、例外开条件和指定主开条件。在整数尺度 $m^2$ 取至少 $m^2$ 个候选点，范数上界为 $N=m^{2b}$。有限表 $T(N)$ 的基数小于 $m$，删去后至少剩下 $m$ 个泛点。
* [`curve_points`](../SEAC/Curves.lean) 用 `FiniteRank.cover_from_log` 证明所需的有限表条件。[`strong_of_adim`](../SEAC/Subcases.lean) 处理切片和所有临界分块，给出任意正秩、任意乘法平移、加法投影维数至多一的 [`seac_curve`](../SEAC/Curves.lean)。[`ideal_curve`](../SEAC/CurveIdeal.lean) 给出 OMA 变量顺序的素理想版本。

## 适用边界

秩至多二的严格块或者加法占优，或者加法像维数至多一。按 [Subcases](../SEAC/Subcases.lean) 的秩归约，上述两个端点还覆盖秩三且有真临界投影的情形，以及相邻秩增量至多二的极大临界旗。六项共同归约中仍需解决的严格块为 $p=2$ 且加法投影不占优的情形，以及 $(n,p)=(4,3)$。