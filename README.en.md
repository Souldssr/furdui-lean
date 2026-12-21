# Products of consecutive harmonic numbers in Lean 4

[中文](README.md) · **English** · [Theorem statements](lean/Statements.lean) · [Verification log](verification.txt) · [Sources and licenses](THIRD_PARTY.md)

The rational representation conjectured by Furdui and Sîntămărian holds exactly when the product has **two or three factors**. With four or more factors, each series sum is transcendental. This repository contains the Lean proofs, a [mathematical argument in Chinese](Furdui-review.md) and the tools to replay the proofs.

> **AI 协作声明 · AI disclosure**
>
> 本项目的数学推导、Lean 形式化、复验脚本和文档主要由 AI 完成。仓库维护者发起了这项工作并决定将成果存档，不主张独立完成了数学证明。形式化证明由 Lean 内核检查。
>
> AI produced most of the mathematical derivations, Lean formalization, verification scripts, and documentation for this project. The repository maintainer initiated the work and chose to archive the results. The maintainer does not claim to have developed the mathematical proof independently. The Lean kernel checked the formal proofs.

## Results

For a positive integer $q$, let $H_n=\sum_{j=1}^n 1/j$ and define

$$
S_q=\sum_{n=1}^{\infty}\prod_{i=0}^{q}\frac{H_{n+i}}{n+i}.
$$

There are $q+1$ factors. [Furdui and Sîntămărian](https://ssmr.ro/gazeta/gma/2023/gma1-2-2023-continut.pdf#page=38) conjectured that each sum is a rational linear combination of the ordinary zeta values from $\zeta(2)$ to $\zeta(q+2)$. The precise classification is

$$
S_q\in\mathrm{span}_{\mathbb{Q}}\lbrace\zeta(2),\ldots,\zeta(q+2)\rbrace
\quad\Longleftrightarrow\quad q\in\lbrace 1,2\rbrace.
$$

The two [explicit evaluations](lean/Classification.lean#L31-L36) are

$$
S_1=\zeta(2)+2\zeta(3),\qquad
S_2=-\frac{1}{2}\zeta(2)+\frac{5}{4}\zeta(3)+\frac{5}{8}\zeta(4).
$$

For $q=3$, [Chen and Nguyen](https://arxiv.org/abs/2507.19502) obtained a closed form and identified a potential counterexample. The argument here treats all $q\ge 3$ at once.

**Joint linear independence.** The indexed family

$$
1,\ \zeta(2),\ \zeta(3),\ \ldots,\ S_3,\ S_4,\ \ldots
$$

is linearly independent over $\overline{\mathbb{Q}}$. Every relation involves finitely many indices. In particular, if some $S_q$ with $q\ge 3$ were algebraic, it would be an algebraic multiple of the first entry, $1$.

## Read the formal statements

[Statements.lean](lean/Statements.lean) defines the series with mathlib's `harmonic` and `tsum`. Lean starts the summation index at zero, so the first harmonic number in term `n` is $H_{n+1}$. The following theorems are in `HarmonicReduction.Statements`.

| Theorem | What it proves |
| --- | --- |
| [`hasSum`](lean/Statements.lean#L39) | For every positive $q$, the series converges to `S q`. |
| [`classification`](lean/Statements.lean#L47) | A representation with $q+1$ rational coefficients exists exactly when $q=1$ or $q=2$. |
| [`joint`](lean/Statements.lean#L79) | The full indexed family is linearly independent over the algebraic numbers. |
| [`outside_alg`](lean/Statements.lean#L92) | For $q\ge3$, no finite linear combination of $1$ and the values $\zeta(k)$ at integers $k\ge2$ with algebraic coefficients equals $S_q$. |
| [`transcendental`](lean/Statements.lean#L104) | `Transcendental ℚ (S q)` holds for $q\ge3$. |

### How the argument works

[Finite differences](lean/Reduction.lean) reduce $q!\,S_q$ to the Euler sum $\sum_{m\ge1} H_m/m^{q+1}$ plus terms of weight at most $q+1$. The Euler sum has weight $q+2$. The [Hoffman basis](lean/BasisBridge.lean) separates this weight from all the lower ones.

For $q\ge3$, [Euler's identity](lean/Euler.lean) and the algebraic independence of $\pi$ and the odd zeta values [rule out](lean/Obstruction.lean) any equality between the highest-weight term and an algebraic multiple of $\zeta(q+2)$. In any proposed finite relation involving the $S_q$, take the largest $q$ with a nonzero coefficient. Projecting to weight $q+2$ gives exactly that impossible multiple. [Family.lean](lean/Family.lean) formalizes this step.

[EndToEnd.lean](lean/EndToEnd.lean) supplies the upstream results from the checked proof terms. The final theorems require no independence hypotheses from the caller.

## Reproduce the full check

The recorded run used 64-bit Windows, Lean 4.34.1 and Python 3.10.9. Prepare these inputs before running the offline [verification driver](verify.py).

1. Install [Lean 4.34.1](https://github.com/leanprover/lean4/releases/tag/v4.34.1) with `lean`, `leanc` and `leanchecker`. The driver checks build `5045d0056413266e57c625dcd7c365b10e377c52`.
2. Use a separate Git checkout of [mathlib at `d13f23b`](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). From that checkout run `lake exe cache get` with the matching toolchain. Keep its dependency checkouts intact. The driver checks their revisions against `lake-manifest.json`.
3. Download [`HoffmanBasis.solution.ndjson.zst`](https://math.mit.edu/~drew/leopoldt/exports/HoffmanBasis.solution.ndjson.zst) from [Andrew Sutherland's archive at MIT](https://math.mit.edu/~drew/leopoldt/#HoffmanBasis). Keep it compressed.
4. Use Python 3.10 or newer with the packages in [requirements.txt](requirements.txt). In an activated Python environment, run `python -m pip install -r requirements.txt` from the root of this repository.

In PowerShell, start in the repository root and enter the three absolute paths when prompted. Use paths without surrounding quotation marks.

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

The work directory must be new and outside the repository. The driver leaves its outputs there for inspection. The final line of a successful run is

```text
Checked 18 modules. leanchecker exit code 0.
```

### What the verification covers

The driver checks both SHA-256 digests of the export, rebuilds one upstream module by checking 20,661 declarations in the Lean kernel, compiles 17 local modules and runs `leanchecker` on all 18. Each of the 12 named axiom reports lists only `propext`, `Classical.choice` and `Quot.sound`.

The run reuses the installed Lean standard library and compiled mathlib dependencies. It checks the [archived proof terms](THIRD_PARTY.md#upstream-proof) without rebuilding the entire OpenAI repository. Kernel checking establishes the formal statements. Readers can compare those statements with the original problem using the [definitions and indexing](lean/Statements.lean#L12-L15).

- [Full verification log](verification.txt) includes the 18-module replay and SHA-256 digests of 24 files.
- [PowerShell verification log](lean/end-to-end.txt) covers the separate 17-module run through `EndToEnd.lean`. The [module guide in Chinese](lean/README.md) explains both entry points.

## License and attribution

The project files are licensed under [Apache-2.0](LICENSE). See [Third-party sources](THIRD_PARTY.md) for the mathematical references, proof archive, tools and their respective terms. This repository does not bundle the upstream proof export or compiled libraries.
