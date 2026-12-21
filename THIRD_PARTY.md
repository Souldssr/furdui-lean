# 第三方来源与许可 · Third-party sources and licenses

[中文首页](README.md) · [English README](README.en.md) · [Apache-2.0](LICENSE)

本仓库在 [Apache License 2.0](LICENSE) 下发布本项目的 Lean 证明、复验工具和文档。下列论文、上游证明、证明导出和外部软件各自保留原有许可及署名。仓库只提供这些材料的链接、版本和校验信息，复验所需的外部文件须另行取得。AI 协作声明见[首页](README.md)和[证明文档](Furdui-review.md)。

The [Apache License 2.0](LICENSE) covers this project's own proof sources, verification tools and documentation. The papers, third-party software and external proof artifacts retain their respective terms. This repository links to those materials and records the versions used for verification. It does not redistribute the external proof archive, Lean toolchain, mathlib or Python packages.

## Mathematical references

- **Ovidiu Furdui and Alina Sîntămărian.** [*A series involving a product of three consecutive harmonic numbers*](https://ssmr.ro/gazeta/gma/2023/gma1-2-2023-continut.pdf#page=35), 2023, pp. 35–38. The [conjecture on p. 38](https://ssmr.ro/gazeta/gma/2023/gma1-2-2023-continut.pdf#page=38) uses `k` for this repository's `q`. The paper gives both low-index evaluations.
- **Wilson J. Chen and Vincent Nguyen.** [*A Series Involving a Product of Four Consecutive Harmonic Numbers*](https://math.colgate.edu/~integers/aap6/aap6.pdf#page=9), *Integers* [26A (2026), A6](https://math.colgate.edu/~integers/vol26a.html). Theorem 1 treats the four-factor case. See also the [preprint](https://arxiv.org/abs/2507.19502) and [equation (3)](https://arxiv.org/pdf/2507.19502#page=1) for Euler's identity.
- **OpenAI.** [*Algebraic independence of odd zeta values*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/paper.pdf), December 11, 2026 edition. The [manuscript directory](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/README.md) gives the authors' suggested citation. The proof here uses the independence of pi and the odd zeta values and the Hoffman basis theorem.

## Upstream proof

[OpenAI Math](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) is licensed under [Apache-2.0](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/LICENSE). The pinned [Lean entry point](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/HoffmanBasis.lean) provides `algebraicIndependent_pi_oddZeta`, `hoffman_basis_rat` and `hoffman_basis_alg`. See the [upstream scope](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md#scope) and the [local bridge](lean/EndToEnd.lean).

[Andrew Sutherland's archive at MIT](https://math.mit.edu/~drew/leopoldt/#HoffmanBasis) supplies the [compressed solution export](https://math.mit.edu/~drew/leopoldt/exports/HoffmanBasis.solution.ndjson.zst). The archive identifies the exporter as [lean4export](https://github.com/leanprover/lean4export) v4.34.0. The export header reports format 3.1.0. The local [packer](lean/replay/pack.py) and [replay tool](lean/replay/Replay.lean) reconstruct the additional declarations in a separate module. They qualify private names to avoid collisions when merging modules. The formalization of the harmonic-number series and its [verification record](verification.txt) belong to this project.

| Input | Pinned revision or SHA-256 |
| --- | --- |
| `openai/math` | `0a7d702ba75db81ba09de7600adeefcd637588c1` |
| Compressed export | `8257933cc4453d016aa31f63b2f3fa315d661816133b6509e20cd6b8059f34e9` |
| Uncompressed export | `236a8e5180c6fa38b38317886a1c978452aa1b8070dbc82e481d38b6dbb01ac6` |

## Verification software

The check runs against existing Lean and mathlib installations. The [mathlib manifest](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/lake-manifest.json) pins the transitive Lean dependencies. The [Python requirements](requirements.txt) pin the two Python libraries. The license entries below refer to the components used for the recorded runs.

| Component | Use | License or terms |
| --- | --- | --- |
| [Lean 4.34.1](https://github.com/leanprover/lean4/releases/tag/v4.34.1) | Compiler, kernel, `leanc` and `leanchecker` | [Apache-2.0](https://github.com/leanprover/lean4/blob/v4.34.1/LICENSE). See also `LICENSES` in the binary distribution. |
| [mathlib4](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) | Definitions and theorems used by the proof | [Apache-2.0](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/LICENSE) |
| [Python 3.10.9](https://www.python.org/downloads/release/python-3109/) | Verification driver and export packing | [Python license and notices](https://docs.python.org/3.10/license.html) |
| [orjson 3.13.0](https://pypi.org/project/orjson/3.13.0/) | Parse the proof export | `MPL-2.0 AND (Apache-2.0 OR MIT)` per package metadata |
| [zstandard 0.25.0](https://pypi.org/project/zstandard/0.25.0/) | Stream decompression | `BSD-3-Clause` per package metadata |
