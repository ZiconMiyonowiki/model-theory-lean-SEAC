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

六项共同归约中的 `LowPoints` 与 `FourPoints` 仍需单独证明。引用外部 SC 只提供数论下界。
