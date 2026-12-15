# 外部前提和记号

本文列出构建中显式量化的文献命题。已在相同 Lean 环境中复用的证明可沿 import 链检查。归约中等待后续证明的输入另列在[证明路径](Proofs.md)。

## Schanuel 不等式

[OpenAI，`OAI.NumberTheory.Transcendence.schanuel`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean#L10-L14) 给出以自然数和复数元组表述的绝对不等式。

本地 [`SEAC.Rel.SC`](../SEAC/RelFields.lean) 将同一命题写作显式前提，保留空元组。几何形式和素理想形式的主定理均显式接收参数 `sc`。

```lean
def SC : Prop := ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    (n : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))
```

工程不加载该外部 Lean 模块，不在环境中声明 SC 公理。相对形式 [`SEAC.Flag.RelativeSC`](../SEAC/FlagDefs.lean) 涉及有限超越次数基域和含周期的有理线性空间。由上述绝对命题到所需相对形式的扩张论证见 [`SEAC.extensions`](../SEAC/Relative.lean)。

## Günaydın 分母定理

第 102 篇第 1 节引用 [A. Günaydın, *Rational solutions of polynomial-exponential equations*, 定理 1.1，第 1 页](https://arxiv.org/pdf/1110.6405#page=1)。本地前提是 [`g : SEAC.FiniteRank.Gunaydin`](../SEAC/FiniteRankSources.lean)。以下两段代码均出自 `SEAC.FiniteRank` 命名空间。

```lean
def Gunaydin : Prop :=
  ∀ {s t : Type} [Fintype s] [Fintype t] [Nonempty s] [Nonempty t]
    (P : s → MvPolynomial t ℂ) (α : s → t → ℂ)
    (W : Submodule ℚ (t → ℚ)) (hW : IsCompl (common α) W),
    ∃ N : ℕ, 0 < N ∧ ∀ q : t → ℚ,
      Nondeg (fun i => eval (fun j => (q j : ℂ)) (P i) * Complex.exp (phase (α i) q)) →
      ∀ j, ∃ m : ℤ, (N : ℚ) * W.projection (common α) hW.symm q j = m
```

`Nondeg` 要求总和为零且每个非空真子和都非零。`common α` 表示使各项的线性相位在取指数之前相等的有理向量空间。先选定补空间 $W$，再选正整数 $N$。对所有非退化有理解，沿该公共空间投影到 $W$ 后乘以 $N$ 得到整向量。坐标和求和下标都用非空有限类型表示。

## Laurent 指数多项式定理

第 102 篇第 1 节使用 [M. Laurent，定理 1(ii)，印刷页 124](https://www.numdam.org/item/AST_1987__147-148__121_0.pdf#page=5) 的单方程版本。Lean 前提 [`l : SEAC.FiniteRank.LaurentII`](../SEAC/FiniteRankSources.lean) 对应 [Günaydın 文中定理 1.2(ii)，第 2 页](https://arxiv.org/pdf/1110.6405#page=2)。

```lean
def LaurentII : Prop :=
  ∀ {s t : Type} [Fintype s] [Fintype t] [Nonempty s] [Nonempty t]
    (P : s → MvPolynomial t ℂ) (β : s → t → ℂ), (∀ i j, β i j ≠ 0) →
    ∃ a b : ℝ, ∀ n : t → ℤ, n ≠ 0 →
      Nondeg (fun i => eval (fun j => (n j : ℂ)) (P i) * character (β i) n) →
      ∃ m : t → ℤ, periods β m ∧ ‖n - m‖ < a * Real.log ‖n‖ + b
```

`character (β i) n` 表示 $\prod_j\beta_{ij}^{n_j}$。`periods β m` 比较各项在 $m$ 上的字符值。常数 $a,b$ 对所有非零非退化整数解统一，范数取各坐标绝对值的最大值。零向量在 [`scaled_bound`](../SEAC/FiniteRankLaurent.lean) 中单独处理。

原文还使用 Laurent 定理 1(i) 的常系数陪集结论。[`laurentI_of_II`](../SEAC/FiniteRankCosets.lean) 已经在 Lean 中由 `LaurentII` 推出 `LaurentI`，因此 `seac_curve`、`seac_ends` 和 `ideal_curve` 只需 `sc`、`g`、`l` 三项。占优分支 `seac_dominant` 和 `ideal_dominant` 只需 `sc`。

## OMA 和 EAC21

[OMA 原始表述](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/wpc-exponential-closedness.lean) 的定义及其许可、来源和改动说明在 [EACOMA/Statement.lean](../EACOMA/Statement.lean)。使用的原文件 Git blob 为 `ca09126e3e18597b0ce5b48bc68337dff8a1fc4e`。本工程只提取普通 EAC 命题作表述对照，`CheckEAC.audit` 和 [`EACOMA.target_iff_geometric`](../EACOMA.lean) 证明了相应等价关系。

给定 $p=(z,w)$，注意两个多项式求值约定。

| 表达式 | `Sum.inl i` | `Sum.inr i` |
| --- | --- | --- |
| `EACOMA.pack n p`、`Flag.Satisfies`、`Geo.models` | 加法 $z_i$ | 乘法 $w_i$ |
| `EAC21.coords p` | 乘法 $w_i$ | 加法 $z_i$ |

[`EACOMA.eval_swap`](../EACOMA/Geometry.lean) 核对重命名与求值。[`SEAC.ideal_generic`](../SEAC/Ideal.lean) 还检查重命名不引入新的系数。OMA 的 `CheckEAC.Y n` 是右边乘法变量的乘积，素理想不含它确保可以在环面开集上恢复原理想。

[EAC21](https://github.com/ZiconMiyonowiki/model-theory-lean-EAC21/tree/f427906ba88a5a2e535999bd12ed0492c3d7d4d3) 作为 Lake 依赖直接导入。普通指数点稠密与有限参数泛点是两个不同结论，因此后者还要用本工程的坏点排除和基域论证。
