# Furdui–Sîntămărian 猜想的成立范围与 Lean 4 形式化

**中文** · [English](README.en.md) · [中文证明](Furdui-review.md) · [English proof](Furdui-review.en.md) · [定理陈述](lean/Statements.lean) · [复验记录](verification.txt) · [第三方来源](THIRD_PARTY.md)

把数列 $H_n/n$ 中连续的若干项相乘，再对起始下标 $n$ 求和。Furdui 与 Sîntămărian 猜想，只要乘积至少有两个因子，结果就能写成指定的 ζ 值的有理线性组合。**两个或三个因子时成立，四个及以上时均不成立。**

本项目用 Lean 4 形式化了这一整族级数的[有限差分归约](lean/Reduction.lean)，再应用 [OpenAI 已证明的独立性定理](THIRD_PARTY.md#upstream-proof)得到上述分类。同一论证还推出，从四个因子开始，每个级数的和都是超越数。

> **AI 协作声明 · AI disclosure**
>
> 本项目的数学推导、Lean 形式化、复验脚本和文档主要由 AI 完成。仓库维护者发起了这项工作并决定将成果存档，不主张独立完成了数学证明。形式化证明由 Lean 内核检查。
>
> AI produced most of the mathematical derivations, Lean formalization, verification scripts, and documentation for this project. The repository maintainer initiated the work and chose to archive the results. The maintainer does not claim to have developed the mathematical proof independently. The Lean kernel checked the formal proofs.

## 结论

对正整数 $q$，令 $H_n=\sum_{j=1}^n 1/j$，并记

$$
S_q = \sum_{n=1}^{\infty}\prod_{i=0}^{q}\frac{H_{n+i}}{n+i}.
$$

乘积共有 $q+1$ 个因子。[原猜想](https://ssmr.ro/gazeta/gma/2023/gma1-2-2023-continut.pdf#page=38)允许使用的单重 ζ 值从 $\zeta(2)$ 到 $\zeta(q+2)$。形式化证明给出的完整分类为

$$
S_q\in\mathrm{span}_{\mathbb{Q}}\lbrace\zeta(2),\ldots,\zeta(q+2)\rbrace
\quad\Longleftrightarrow\quad q\in\lbrace 1,2\rbrace.
$$

更强地，数族 $1,\zeta(2),\zeta(3),\ldots,S_3,S_4,\ldots$ 在代数数域 $\overline{\mathbb Q}$ 上**线性独立**。这里的关系只涉及有限项。因此每个 $q\ge3$ 的 $S_q$ 都是超越数，否则它就是常数 $1$ 的代数数倍。线性独立仍允许这些数之间存在非线性关系。

## 已有结果与本项目的工作

[Furdui 与 Sîntămărian 的原文](https://ssmr.ro/gazeta/gma/2023/gma1-2-2023-continut.pdf#page=35)已列出[两个和三个因子的求值公式](lean/Classification.lean#L31-L36)。

$$
S_1=\zeta(2)+2\zeta(3),\qquad
S_2=-\frac{1}{2}\zeta(2)+\frac{5}{4}\zeta(3)+\frac{5}{8}\zeta(4).
$$

**四个因子就足以给出反例。** [Chen 与 Nguyen 的定理 1](https://arxiv.org/pdf/2507.19502#page=7)给出了 $S_3$ 的显式公式，其中有一项 $-\zeta(2)\zeta(3)/6$，其余各项都符合原猜想的要求。两位作者将它列为潜在反例。现在结合偶数点 ζ 值的公式和 OpenAI 关于 $\pi$ 与奇数点 ζ 值的代数独立性定理，就能证明这个乘积无法改写成所要求的线性组合。

**如何同时处理所有参数？** 本项目用[有限差分](lean/Reduction.lean)证明，对每个 $q\ge1$ 都有

$$
q!\cdot S_q=\sum_{m=1}^{\infty}\frac{H_m}{m^{q+1}}+R_q.
$$

等号右边第一项是权重 $q+2$ 的 Euler 和。余项 $R_q$ 是常数 $1$ 和权重至多为 $q+1$ 的多重 ζ 值的有理线性组合。这里的权重是多重 ζ 值各个指数之和。这一步无需使用独立性定理。在 [Lean 证明](lean/Extension.lean#L12-L20)中，`reduction k` 对应这里的 $q=k+1$。

**独立性定理用在哪里？** [OpenAI 证明的 Hoffman 基定理](THIRD_PARTY.md#upstream-proof)保证不同权重的部分不能互相抵消。对 $q\ge3$，由 [Euler 和公式](lean/Euler.lean)和上面的代数独立性定理可知，最高权重的部分不能写成 $\zeta(q+2)$ 的代数数倍。

假如存在涉及 $S_3,S_4,\ldots$ 的有限线性关系，在系数非零的 $S_q$ 中取最大的 $q$。只看权重 $q+2$ 的部分，所有下标更小的级数都消失了，单重 ζ 值里也只可能剩下 $\zeta(q+2)$，这就与上一段矛盾。详见[联合线性独立性的形式证明](lean/Family.lean)和[数学说明](Furdui-review.md)。

## 核对形式化陈述

[Statements.lean](lean/Statements.lean) 采用 mathlib 的 `harmonic`、`riemannZeta`、`HasSum`、`LinearIndependent` 和 `Transcendental`。自然数下标 $n$ 对应原级数的 $n+1$，乘积恰有 $q+1$ 个因子。以下定理位于 `HarmonicReduction.Statements` 命名空间。

| 定理 | 结论 |
| --- | --- |
| `hasSum` | 对 $q\ge1$，原级数收敛到 `S q`。 |
| `classification` | 存在 $q+1$ 个有理系数使原式成立，当且仅当 $q=1$ 或 $q=2$。 |
| `joint` | 常数、单重 ζ 值和所有 $S_{i+3}$ 在代数数域上联合线性独立。 |
| `outside_alg` | 对 $q\ge3$，即使允许常数项和任意整数点 $k\ge2$ 的 $\zeta(k)$，仍无法用代数系数线性表示 $S_q$。 |
| `transcendental` | 对 $q\ge3$，`Transcendental ℚ (S q)`。 |

[EndToEnd.lean](lean/EndToEnd.lean) 将上游的三条已证定理接入本地证明。两个入口都无需调用方另行提供独立性假设。Lean 内核检查这些形式化陈述的证明。判断数学结果的首创性还需另行考察文献。

## 完整复验

准备好以下依赖后，在本仓库根目录运行 [verify.py](verify.py)。复验脚本本身不联网。下方命令适用于 Windows PowerShell。

1. 安装 [Lean 4.34.1](https://github.com/leanprover/lean4/releases/tag/v4.34.1)，构建提交为 `5045d0056413266e57c625dcd7c365b10e377c52`。需要 `lean`、`leanc` 和 `leanchecker`。
2. 准备 [mathlib 的固定提交](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) 及其已编译依赖。可在该提交的独立 Git 工作树中执行 `lake exe cache get`。脚本核对 mathlib 和其 `lake-manifest.json` 中各依赖的 Git 提交。
3. 下载 MIT 存档的 [HoffmanBasis.solution.ndjson.zst](https://math.mit.edu/~drew/leopoldt/exports/HoffmanBasis.solution.ndjson.zst)，保留压缩格式。仓库不包含证明包、可执行文件和编译缓存。
4. 使用 Python 3.10 或更新版本，激活 Python 环境后运行 `python -m pip install -r requirements.txt`，安装[固定版本的两个包](requirements.txt)。本次使用 Python 3.10.9。若两个包已装在独立目录，可设置 `PYTHONPATH`。

运行以下命令，按提示依次输入三个绝对路径。输入时无需在路径两端加引号。

```powershell
$env:FURDUI_LEAN_BIN = Read-Host 'Lean 4.34.1 bin directory'
$env:FURDUI_MATHLIB = Read-Host 'Built mathlib checkout'
$env:FURDUI_PROOF_EXPORT = Read-Host 'Compressed HoffmanBasis solution file'
$env:PYTHONUTF8 = '1'
$work = Join-Path ([IO.Path]::GetTempPath()) ("furdui-" + [guid]::NewGuid())
python -B -u .\verify.py `
  --lean-bin "$env:FURDUI_LEAN_BIN" `
  --mathlib "$env:FURDUI_MATHLIB" `
  --export "$env:FURDUI_PROOF_EXPORT" `
  --work $work
```

`--work` 必须是仓库外尚未创建的新目录，验证产物留在该目录以供复查。脚本先校验压缩及解压后的 SHA-256，再由 Lean 内核检查上游新增的 20,661 条声明，编译 17 个本地模块，核对 12 条指定定理的公理报告，最后用 `leanchecker` 重放全部 18 个模块。成功时最后一行为 `Checked 18 modules. leanchecker exit code 0.`。

本次复验沿用固定版本的 Lean 标准库和已编译的 mathlib。上游输入来自 [OpenAI 的 HoffmanBasis 证明](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/HoffmanBasis.lean)对应的 [Andrew Sutherland 在 MIT 存档的证明项](https://math.mit.edu/~drew/leopoldt/#HoffmanBasis)。没有重编整个 OpenAI 仓库。12 条报告中的公理集合均为 `propext`、`Classical.choice` 和 `Quot.sound`。

## 两份检查记录

- [完整复验记录](verification.txt)包括 `Statements.lean` 的五条定理、18 个模块的重放结果和 24 个文件的 SHA-256。
- [PowerShell 复验记录](lean/end-to-end.txt)对应 [Verify.ps1](lean/Verify.ps1) 的独立运行，覆盖 17 个模块和七条关键定理，附有 20 个文件的 SHA-256。[分步说明](lean/README.md)列出各模块的作用及单独检查本地归约或复用上游模块的命令。

## 许可与引用

本项目的证明源码、复验脚本和文档采用 [Apache License 2.0](LICENSE)。论文、上游证明和外部软件的署名、版本及许可见[第三方来源说明](THIRD_PARTY.md)。
