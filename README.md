# SEAC 的 Lean 形式化

本项目研究复指数映射的强指数代数闭性。给定不可约、加法自由、乘法自由、rotund 的闭子簇
$V \subseteq \mathbb{G}_a^n \times \mathbb{G}_m^n$ 和乘法平移 $a\in (\mathbb{C}^\times)^n$，寻找 $(z,a\exp z)\in V$ 上的泛点。这里 $n>0$，$p$ 表示加法投影的 Zariski 闭包维数。目前只给出了几种特殊情况，而已经过形式化的包括对任意n，p=n与p=1的情况。

## 已核验的结论

* **任意 $n$，$p=n$** 见 [`SEAC.seac_dominant`](SEAC/Dominant.lean)。外部数学前提为显式参数 `sc : SEAC.Rel.SC`。结论覆盖 $\dim V>n$。
* **任意 $n$，$p=1$** 见 [`SEAC.seac_curve`](SEAC/Curves.lean)。它接受 $p\le 1$，允许 $\dim V>n$。显式前提为 SC、Günaydın 的分母定理和 Laurent 的指数多项式定理。[`SEAC.seac_ends`](SEAC/Curves.lean) 把两端合并成一条定理。直接使用 `seac_dominant` 时只需 SC。
* **OMA 素理想形式**见 [`SEAC.ideal_dominant`](SEAC/Ideal.lean) 和 [`SEAC.ideal_curve`](SEAC/CurveIdeal.lean)。取 $a=1$，先加法、后乘法。对任意有限参数集 $T$，给出的点消去理想中的每个多项式，且系数属于 $\mathbb Q(T)$ 的任一多项式在点上为零当且仅当它属于原理想。
* 两端的证明还推出 $n\le 2$、$n=3$ 存在真临界投影、极大临界旗相邻秩增量至多 $2$ 的情形，见 [`seac_le_two`、`seac_three_critical`、`seac_flag_jumps_le_two`](SEAC/Curves.lean)。
* [`SEAC.Cases`](SEAC/Cases.lean) 列出六个目标范围。[`SEAC.strong_of_strict`](SEAC/Relative.lean) 证明了六项的共同归约。它还需要严格等维簇的泛点输入，现阶段不能据此宣称六项全部完成。

## 泛点的含义

[`SEAC.Strong V a`](SEAC/Statement.lean) 给出一个包含平移坐标的有限定义参数集 $S$。对每个包含 $S$ 且在有理数上超越次数有限的子域 $K$，存在复指数点，满足以下两条。

1. 对每个系数在 $K$ 内的多项式，在该点消失等价于在整个 $V$ 上消失。
2. 该点全部坐标在 $K$ 上的超越次数等于原簇维数。

`Strong.finite` 允许传入任意有限 $T$，包括未列出全部定义参数的情形。此时仍有第一条以及超越次数下界。`Strong.dense` 推出 Zariski 稠密性。

## 阅读和复核

* [文献前提和坐标约定](docs/References.md) 逐项记录引文与实际使用的 Lean 命题。SC 只作为定理参数，构建过程无需下载或加载单独的 SC 工程。
* [证明路径](docs/Proofs.md) 说明两个端点的证明，以及如何从严格等维块回到原簇。
* 依赖为 [EAC21 固定提交](https://github.com/ZiconMiyonowiki/model-theory-lean-EAC21/tree/f427906ba88a5a2e535999bd12ed0492c3d7d4d3)、Lean 4.36.0 和 [mathlib 固定提交](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。版本保存在 `lean-toolchain` 和 `lake-manifest.json`。

在安装 elan 的环境中，从仓库根目录执行以下命令。第一条用来获取 mathlib 的编译缓存。

```sh
lake exe cache get
lake build SEAC
lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean
lake env lean --run Replay.lean
```

[Audit.lean](Audit.lean) 输出关键定理签名和递归公理依赖，检查 SEAC、EACOMA 以及用到的 EAC21 声明，只允许 `propext`、`Classical.choice` 和 `Quot.sound`。[Replay.lean](Replay.lean) 在基础依赖之上重放本地逻辑声明。两种检查都保留定理类型中列出的前提，不能据此消去文献前提。
