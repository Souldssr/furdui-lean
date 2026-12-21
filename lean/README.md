# 连续调和数乘积猜想的 Lean 验证

[完整仓库复验](../README.md#完整复验) · [English](../README.en.md) · [数学说明与依赖范围](../Furdui-review.md) · [PowerShell 复验记录](end-to-end.txt) · [原有条件证明记录](verification.txt)

下列 PowerShell 命令复现原始的 17 模块验证。仓库另附 [Statements.lean](Statements.lean)，直接使用 mathlib 的调和数与黎曼 ζ 函数，并单独证明超越性。要连同它一起检查，请使用根目录的 [verify.py](../verify.py)，详见[完整记录](../verification.txt)。

## 上游证明与本地复验

最终声明在 [EndToEnd.lean](EndToEnd.lean)。`furdui` 对每个正整数 $q$ 给出原猜想的分类，`outside` 对 $q\ge3$ 排除常数和所有单重 ζ 值的有理线性组合。`joint_alg` 与 `joint_rat` 分别给出代数数和有理数上的全族线性独立性。它们不再要求调用方提供 `OddValues` 或 `HoffmanInput`。

### 首次运行

按照[依赖说明](../README.md#完整复验)准备好 Lean、已构建的 mathlib、压缩证明导出和 Python 环境。在项目根目录运行以下 PowerShell 命令。前三个变量如已在当前会话中设置，可以跳过对应的输入步骤。

```powershell
$env:FURDUI_LEAN_BIN = Read-Host 'Lean 4.34.1 bin directory'
$env:FURDUI_MATHLIB = Read-Host 'Built mathlib checkout'
$env:FURDUI_PROOF_EXPORT = Read-Host 'Compressed HoffmanBasis solution file'
$upstream = Join-Path ([IO.Path]::GetTempPath()) ("hoffman-" + [guid]::NewGuid())
& .\lean\Verify.ps1 -RebuildUpstream -Replay -Upstream $upstream
```

预期最后一行是 `Checked 17 module(s).`，包括 16 个本地模块和合并的上游模块。此命令会生成 `CheckedHoffman.olean`。首次构建需要 Python、`zstandard` 和 `orjson`。本次使用 Python 3.10.9、zstandard 0.25.0 和 orjson 3.13.0。可在当前 Python 环境中安装，或用 `-PythonTools` 指定包目录。

### 复用已经检查的上游模块

保持上游目录不变，在同一 PowerShell 会话中运行

```powershell
& .\lean\Verify.ps1 -EndToEnd -Replay -Upstream $upstream
```

`-ProofExport` 可覆盖 `FURDUI_PROOF_EXPORT`。`-Upstream` 指定上游目录，省略时使用系统临时目录下的 `furdui-lean/openai`。路径选项请使用绝对路径。

### 复验范围

- 导出由 [Andrew Sutherland 在 MIT 发布](https://math.mit.edu/~drew/leopoldt/#HoffmanBasis)。使用 [HoffmanBasis.solution.ndjson.zst](https://math.mit.edu/~drew/leopoldt/exports/HoffmanBasis.solution.ndjson.zst)，只需 solution 文件。导出来源是 [OpenAI 证明入口](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/HoffmanBasis.lean)，提交 `0a7d702ba75db81ba09de7600adeefcd637588c1`，MIT 页面标注的导出工具为 lean4export v4.34.0，导出文件头的格式版本为 3.1.0。
- 传输文件的 SHA-256 为 `8257933cc4453d016aa31f63b2f3fa315d661816133b6509e20cd6b8059f34e9`。MIT 公布的解压后 SHA-256 为 `236a8e5180c6fa38b38317886a1c978452aa1b8070dbc82e481d38b6dbb01ac6`。
- [Names.lean](replay/Names.lean) 枚举已有 mathlib 声明。[pack.py](replay/pack.py) 检查 Lean 构建提交、导出格式版本、解压后的摘要和三个目标名，保留新增声明用到的表达式。它会拒绝新的公理和不安全声明。
- [Replay.lean](replay/Replay.lean) 把表达式还原成 Lean 声明。合并多个模块时给新增的私有名称统一加前缀，防止同名冲突。公开名称、已有 mathlib 常量和三个目标名保持不变。每条新增声明都由 `Environment.addDeclCore` 开启检查后加入，成功后生成 `CheckedHoffman.olean`。
- 本地导入的是包含证明体的模块。[上游比较配置](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/HoffmanBasis.json)只用于核对名称和允许的公理。挑战文件中有待填的证明，未被导入。
- 本次对照了上述提交与 [25d68c071b48](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean) 的定理入口、Hoffman 定义、挑战声明、比较配置、工具链和依赖清单。这六份文件的哈希分别相同。实际核验对象始终是 MIT 存档的前一提交的证明项。没有从后一提交重新编译整个 OpenAI 仓库。
- `-Replay` 让 Lean 自带的 `leanchecker` 重放指定模块，复用已安装的 Lean 标准库和 mathlib。没有从空内核重建标准库或全部 mathlib。脚本还会检查三条上游定理和四条本地定理的公理报告。

### 单独检查原有的条件证明

```powershell
& .\lean\Verify.ps1 -Replay
```

仅检查不依赖 mathlib 的有限代数归纳可以运行

```powershell
& .\lean\Verify.ps1 -CoreOnly -Replay
```

脚本将编译警告视作错误。默认把本地编译产物写入系统临时目录下的新目录，可用 `-Build` 指定另一个空目录。脚本结束后恢复本次修改的进程环境变量。

已验证的工具是 [Lean 4.34.1](https://github.com/leanprover/lean4/releases/tag/v4.34.1) 和 [mathlib 的 d13f23b 版本](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612)。脚本读取环境变量 `FURDUI_LEAN_BIN` 和 `FURDUI_MATHLIB`。可用 `-LeanBin`、`-Mathlib` 传入同一版本的其他安装位置。完整复验须有 mathlib 及所需依赖的已编译模块。脚本不联网安装工具或下载上游证明。

## 证明结构

| 源文件 | 主要内容 |
| --- | --- |
| [Reduction](Reduction.lean) | 在一般交换环中用有限差分证明对所有参数的主项归约 `leading`，只导入 Std。 |
| [Series](Series.lean) | 用实数序列解释归约，证明移位差分的有理边界值和余项子空间定理 `low_within`。 |
| [Weights](Weights.lean)、[Convergence](Convergence.lean) | 将调和数幂拆为严格嵌套和，并证明收敛。 |
| [Euler](Euler.lean)、[LowWeights](LowWeights.lean) | 从有限和证明 Euler 公式与两个低权重求值。 |
| [Obstruction](Obstruction.lean) | 定义单重 ζ 值和输入 `OddValues`，用多项式代入排除同权重抵消。 |
| [Classification](Classification.lean)、[Small](Small.lean) | 定义原猜想对应的 `Target`，推导 $q=1,2$ 的值和分类。 |
| [Hoffman](Hoffman.lean) | 定义 `HoffmanInput`，构造投影，得出 `furdui_iff`。 |
| [Extension](Extension.lean) | `reduction` 不要求独立性。其余定理处理改变系数域后的投影和代数独立性。 |
| [Family](Family.lean) | `joint_rational` 与 `joint_independence` 证明全族的条件线性独立性。末尾列出各结论的参数。 |
| [TupleSum](TupleSum.lean) | 证明递增元组按最大指标分拆后恰好等于嵌套求和，并证明权重和收敛条件。 |
| [ZetaBridge](ZetaBridge.lean) | 对齐两种单重 ζ 值定义，用 mathlib 的偶数点公式及正性构造 `OddValues`。 |
| [BasisBridge](BasisBridge.lean) | 将复数中的有理线性包转回实数并构造 `HoffmanInput`。 |
| [EndToEnd](EndToEnd.lean) | 从三个实际的上游定理导出四条不再需要独立性参数的定理。 |
| [Statements](Statements.lean) | 用显式有理系数重述分类，验证级数的和与联合线性独立性，证明代数系数下的排除结论和超越性。 |

## 怎样核对定理与原题

- `productTerm q n` 的起始指标是 0，对应原题的 $m=n+1$。乘积有 $q+1$ 个因子。`Sums` 指实数部分和的极限。
- `Z i` 以实际级数定义，等于 $\zeta(i+2)$。`Target q` 要求极限存在且落在 $\zeta(2),\ldots,\zeta(q+2)$ 的有理线性包中。
- `reduction q` 归约的是 $S_{q+1}$。在全族定理中，`Index.zeta i` 表示 $\zeta(i+2)$，`Index.product i` 表示 $S_{i+3}$，另有一个常数 1。
- `furdui_iff` 和 `joint_rational` 的参数是 `OddValues`、`HoffmanInput` 两组数据。`joint_independence` 还给定域 $K,V$、实数嵌入 $e$ 和两条在 $K$ 上的独立性。在 `EndToEnd.joint_alg` 中取 $K=\overline{\mathbf Q}$、 $V=\mathbf C$，对应 Lean 的 `algebraicClosure ℚ ℂ` 和 `ℂ`。

`#print axioms` 显示的 `propext`、`Classical.choice` 和 `Quot.sound` 是 Lean 的标准逻辑基础。参数中的数学假设请看 `#check` 打印的定理类型。`EndToEnd.lean` 的四个结论都已具体化。
