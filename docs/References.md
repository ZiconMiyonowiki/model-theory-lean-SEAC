# 外部前提和记号

本文列出构建中显式量化的文献命题。已在相同 Lean 环境中复用的证明可沿 import 链检查。归约中等待后续证明的输入另列在[证明路径](Proofs.md)。

## Schanuel 不等式

[OpenAI，`OAI.NumberTheory.Transcendence.schanuel`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean#L10-L14) 给出以自然数和复数元组表述的绝对不等式。

本地 [`SEAC.Rel.SC`](../SEAC/RelFields.lean) 将同一命题写作显式前提，保留空元组。这是当前入口 `SEAC.seac_dominant` 及 `SEAC.ideal_dominant` 中的参数 `sc`。

```lean
def SC : Prop := ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
    (n : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))
```

工程不加载该外部 Lean 模块，不在环境中声明 SC 公理。相对形式 [`SEAC.Flag.RelativeSC`](../SEAC/FlagDefs.lean) 涉及有限超越次数基域和含周期的有理线性空间。由上述绝对命题到所需相对形式的扩张论证见 [`SEAC.extensions`](../SEAC/Relative.lean)。

## OMA 和 EAC21

[OMA 原始表述](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/wpc-exponential-closedness.lean) 的定义及其许可、来源和改动说明在 [EACOMA/Statement.lean](../EACOMA/Statement.lean)。使用的原文件 Git blob 为 `ca09126e3e18597b0ce5b48bc68337dff8a1fc4e`。本工程只提取普通 EAC 命题作表述对照，`CheckEAC.audit` 和 [`EACOMA.target_iff_geometric`](../EACOMA.lean) 证明了相应等价关系。

给定 $p=(z,w)$，注意两个多项式求值约定。

| 表达式 | `Sum.inl i` | `Sum.inr i` |
| --- | --- | --- |
| `EACOMA.pack n p`、`Flag.Satisfies`、`Geo.models` | 加法 $z_i$ | 乘法 $w_i$ |
| `EAC21.coords p` | 乘法 $w_i$ | 加法 $z_i$ |

[`EACOMA.eval_swap`](../EACOMA/Geometry.lean) 核对重命名与求值。[`SEAC.ideal_generic`](../SEAC/Ideal.lean) 还检查重命名不引入新的系数。OMA 的 `CheckEAC.Y n` 是右边乘法变量的乘积，素理想不含它确保可以在环面开集上恢复原理想。

[EAC21](https://github.com/ZiconMiyonowiki/model-theory-lean-EAC21/tree/f427906ba88a5a2e535999bd12ed0492c3d7d4d3) 作为 Lake 依赖直接导入。普通指数点稠密与有限参数泛点是两个不同结论，因此后者还要用本工程的坏点排除和基域论证。
