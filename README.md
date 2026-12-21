# 连续调和数乘积级数的 Lean 证明

[原题与证明](Furdui-review.md) · [直接表述](lean/Statements.lean) · [上游接入](lean/EndToEnd.lean) · [复验记录](verification.txt) · [模块说明](lean/README.md)

> **AI 协作声明 · AI disclosure**
>
> 本项目的数学推导、Lean 形式化、复验脚本和文档主要由 AI 完成。仓库维护者发起了这项工作并决定将成果存档，不主张独立完成了数学证明。形式化证明由 Lean 内核检查。
>
> AI produced most of the mathematical derivations, Lean formalization, verification scripts, and documentation for this project. The repository maintainer initiated the work and chose to archive the results. The maintainer does not claim to have developed the mathematical proof independently. The Lean kernel checked the formal proofs.

For the Furdui–Sîntămărian series, the proposed rational representation holds exactly for $q=1,2$. The constant $1$, the ordinary zeta values at all integers $\ge 2$, and the series values for $q\ge3$ are jointly linearly independent over the algebraic numbers.

## 结论

对正整数 $q$，令 $H_n=\sum_{j=1}^n 1/j$，并记

$$
S_q = \sum_{n=1}^{\infty}\prod_{i=0}^{q}\frac{H_{n+i}}{n+i}.
$$

[Furdui 与 Sîntămărian 在 2023 年提出的猜想](https://ssmr.ro/gazeta/gma/2023/gma1-2-2023-continut.pdf#page=38)要求每个 $S_q$ 都能写成下列有理线性组合。其成立范围为

$$
S_q\in\mathrm{span}_{\mathbb{Q}}\lbrace\zeta(2),\ldots,\zeta(q+2)\rbrace
\quad\Longleftrightarrow\quad q\in\lbrace 1,2\rbrace.
$$

更强地，数族 $1,\zeta(2),\zeta(3),\ldots,S_3,S_4,\ldots$ 在 $\overline{\mathbb Q}$ 上线性独立。这里的关系只涉及有限项。因此每个 $q\ge3$ 的 $S_q$ 都是超越数。否则 $S_q$ 本身就是常数 $1$ 的代数数倍。

[Chen 与 Nguyen 的四因子求值](https://math.colgate.edu/~integers/aap6/aap6.pdf#page=9)对应 $q=3$。本项目用有限差分统一处理所有参数，再利用 Euler 和公式、Hoffman 基及 $\pi$ 与奇数点 ζ 值的代数独立性排除抵消。[数学说明](Furdui-review.md)给出了各步推导。

## 核对形式化陈述

[Statements.lean](lean/Statements.lean) 采用 mathlib 的 `harmonic`、`riemannZeta`、`HasSum`、`LinearIndependent` 和 `Transcendental`。自然数下标 $n$ 对应原级数的 $n+1$，乘积恰有 $q+1$ 个因子。以下定理位于 `HarmonicReduction.Statements` 命名空间。

| 定理 | 结论 |
| --- | --- |
| `hasSum` | 对 $q\ge1$，原级数收敛到 `S q`。 |
| `classification` | 存在 $q+1$ 个有理系数使原式成立，当且仅当 $q=1$ 或 $q=2$。 |
| `joint` | 常数、单重 ζ 值和所有 $S_{i+3}$ 在代数数域上联合线性独立。 |
| `outside_alg` | 对 $q\ge3$，即使允许常数项和任意整数点 $k\ge2$ 的 $\zeta(k)$，仍无法用代数系数线性表示 $S_q$。 |
| `transcendental` | 对 $q\ge3$，`Transcendental ℚ (S q)`。 |

[EndToEnd.lean](lean/EndToEnd.lean) 将上游的三条已证定理接入本地证明。两个入口都无需调用方另行提供独立性假设。`joint` 断言的是线性独立性。

## 完整复验

在已经准备好以下文件的环境中，从本仓库根目录运行 [verify.py](verify.py)。脚本不联网。以下 PowerShell 示例从环境变量读取绝对路径。

1. 安装 [Lean 4.34.1](https://github.com/leanprover/lean4/releases/tag/v4.34.1)，构建提交为 `5045d0056413266e57c625dcd7c365b10e377c52`。需要 `lean`、`leanc` 和 `leanchecker`。
2. 准备 [mathlib 的固定提交](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) 及其已编译依赖。可在该提交的独立 Git 工作树中执行 `lake exe cache get`。脚本核对 mathlib 和其 `lake-manifest.json` 中各依赖的 Git 提交。
3. 下载 MIT 存档的 [HoffmanBasis.solution.ndjson.zst](https://math.mit.edu/~drew/leopoldt/exports/HoffmanBasis.solution.ndjson.zst)，保留压缩格式。仓库不包含证明包、可执行文件和编译缓存。
4. 使用 Python 3.10 或更新版本，在相应环境中安装 [requirements.txt](requirements.txt) 中的两个包。本次使用 Python 3.10.9。若已安装在独立目录，可设置 `PYTHONPATH`。

```powershell
$env:PYTHONUTF8 = '1'
$work = Join-Path ([IO.Path]::GetTempPath()) ("furdui-" + [guid]::NewGuid())
python -B -u .\verify.py `
  --lean-bin "$env:FURDUI_LEAN_BIN" `
  --mathlib "$env:FURDUI_MATHLIB" `
  --export "$env:FURDUI_PROOF_EXPORT" `
  --work $work
```

先将这三个环境变量设为工具目录、mathlib 根目录和压缩文件的绝对路径。`--work` 必须是仓库外尚未创建的新目录，验证产物留在该目录以供复查。脚本先校验压缩及解压后的 SHA-256，再由 Lean 内核检查上游新增的 20,661 条声明，编译 17 个本地模块，核对 12 条指定定理的公理报告，最后用 `leanchecker` 重放全部 18 个模块。成功时最后一行为 `Checked 18 modules. leanchecker exit code 0.`。

本次复验沿用固定版本的 Lean 标准库和已编译的 mathlib。上游输入来自 [OpenAI 的 HoffmanBasis 证明](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/HoffmanBasis.lean)对应的 [Andrew Sutherland 在 MIT 存档的证明项](https://math.mit.edu/~drew/leopoldt/#HoffmanBasis)。没有重编整个 OpenAI 仓库。12 条报告中的公理集合均为 `propext`、`Classical.choice` 和 `Quot.sound`。

## 两份检查记录

- [仓库复验记录](verification.txt)包括 `Statements.lean` 的五条定理和 18 个模块的重放结果。
- [原始端到端记录](lean/end-to-end.txt)覆盖 17 个模块和七条关键定理，保留了当时 20 个文件的 SHA-256。原版 [Verify.ps1](lean/Verify.ps1) 对应这份记录。[分步说明](lean/README.md)还列出只检查本地归约或复用已生成上游模块的命令。
