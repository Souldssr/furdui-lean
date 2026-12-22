# Furdui–Sîntămărian 猜想的复核

**中文证明** · [English proof](Furdui-review.en.md) · [项目首页](README.md) · [定理陈述](lean/Statements.lean) · [复验记录](verification.txt) · [参考文献](THIRD_PARTY.md#mathematical-references)

> **AI 协作声明 · AI disclosure**
>
> 本项目的数学推导、Lean 形式化、复验脚本和文档主要由 AI 完成。仓库维护者发起了这项工作并决定将成果存档，不主张独立完成了数学证明。形式化证明由 Lean 内核检查。
>
> AI produced most of the mathematical derivations, Lean formalization, verification scripts, and documentation for this project. The repository maintainer initiated the work and chose to archive the results. The maintainer does not claim to have developed the mathematical proof independently. The Lean kernel checked the formal proofs.

对 $q\ge1$，设 $H_0=0,\ H_n=\sum_{j=1}^{n}1/j$，并记

$$
S_q=\sum_{n=1}^{\infty}\prod_{i=0}^{q}\frac{H_{n+i}}{n+i}.
$$

## 问题与结论

[原猜想，2023 年论文第 38 页](https://ssmr.ro/gazeta/gma/2023/gma1-2-2023-continut.pdf#page=38)要求 $S_q$ 属于 $\zeta(2),\ldots,\zeta(q+2)$ 的有理线性包。原文用 $k$ 表示这里的 $q$，因子数是 $q+1$。两因子和三因子的等式已在原文给出。[Chen 与 Nguyen 定理 1](https://math.colgate.edu/~integers/aap6/aap6.pdf#page=9)给出四因子的确切表达式，该文把它列为潜在反例。

**复核结论**　原猜想要求的表示恰好在 $q=1,2$ 成立。所用独立性结果已通过上游 Lean 证明项接入，详见[端到端验证](lean/end-to-end.txt)。对其余参数有更强的结论

$$
q\ge3\quad\Longrightarrow\quad
S_q\notin\mathrm{span}_{\overline{\mathbb{Q}}}
\lbrace 1,\zeta(2),\zeta(3),\ldots\rbrace.
$$

这里的线性组合都是有限的。原猜想只要求有理系数和有限的指定区间，因此有理系数下的较弱结论已足以否定原猜想。

所用深层结果来自 [Algebraic independence of odd zeta values，第 1 节](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/paper.pdf)。一是 $\pi,\zeta(3),\zeta(5),\ldots$ 在代数数域上联合代数独立，二是数值多重 ζ 值的 Hoffman 基按权重张成且跨权重线性独立。后者保证不同权重的空间之和是直和。[上游形式化范围说明](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md#scope)列出了这两条陈述。下文写明它们各自用在哪里。

## 逐项检查原证明

| 可能出错处 | 复核结果 |
| --- | --- |
| 原级数的收敛 | 对固定 $q\ge1$，通项为 $O_q((1+\log n)^{q+1}/n^{q+1})$，绝对收敛。 |
| 局部主部的符号 | 在 $x=-j$，其余分母因子的乘积为 $(-1)^j j!(q-j)!$，有 $j$ 个分子不含这个极点，另有 $q+1-j$ 个含它。 |
| 移位时差分的方向 | 令 $h_n=H_{n-1}$。把 $\Delta$ 展成后项减前项，得到的额外项正好是 $[(h_n+1/n)^d-h_n^d]/(n+j)^s$，应当减掉。 |
| 余项是否确实降阶 | 仅在 $j\ge1$ 时拆 $1/(n^\ell(n+j)^s)$，两极点不同。对 $1\le\ell\le d$ 和 $s\ge1$，有 $d-\ell+\max(\ell,s)<d+s$。 |
| 单极点与发散级数 | 原证明的 $O(n^{-2})$ 比较必须在有理函数恒等式中固定独立变量 $h$，且差分的后项取 $h+1/n$。这样 $1/n$ 系数是恒为零的多项式。若先代入 $H_{n-1}$，这句论证就不充分了。第二份证明完全避开这一步。 |
| 差分边界 | 上界是 $O((1+\log n)^d/n)$，趋于零。下端点是有理数，归入权重 0 即可。无需假定下端点总是零。 |
| 低权重能否消去高权重 | 只引用奇数点代数独立性无法完成这一步。必须另用跨权重直和性，或一个足够弱的同类结论。 |
| 偶权重的重复计数 | $q=4$ 即权重 6 时， $\zeta(3)^2$ 只出现一次。其系数为 $-1/48$。下面的代入法不要求数出重数。 |
| 任意多个 $S_q$ 的线性关系 | 在一个有限关系中取系数非零的最大 $q$，再投影至权重 $q+2$。即使同时出现更大整数点的单重 ζ 值，也全部被该投影消去。 |

## 一条独立的证明

本节采用从 0 开始的序列下标，与 Lean 文件一致。把序列逐项加、减、乘。令

$$
p_j(n)=\frac1{n+j+1},\qquad h_j(n)=H_{n+j}.
$$

以下只需两条恒等式

$$
h_{i+1}=h_i+p_i,\qquad p_i-p_j=(j-i)p_i p_j.
$$

### 1. 哪些余项可以丢到低权重

记 $L_b$ 为以下两类序列生成的有理线性空间。

1. $p_0^{r+2} h_0^d$，其中 $r,d\ge0$， $r+d+2\le b$。
2. $p_j h_j^a h_{j+1}^c-p_0 h_0^a h_1^c$，其中 $j,a,c\ge0$，没有次数限制。

第一类的和是权重 $r+d+2$ 的多重 ζ 值的有限线性组合。展开 $H_n^d$ 后将所有指标按大小排列，相等的指标合并指数。最外层指标是 $n+1$，严格大于内部指标，指数至少为 2，保证收敛。

第二类可写为 $f(n+j)-f(n)$，其中 $f(n)=p_0(n)h_0(n)^a h_1(n)^c\to0$。先取有限和可得

$$
\sum_{n=0}^{N-1}\big(f(n+j)-f(n)\big)
=\sum_{i=0}^{j-1}f(N+i)-\sum_{i=0}^{j-1}f(i)
\longrightarrow -\sum_{i=0}^{j-1}f(i)\in\mathbf Q .
$$

此处从未分别对两个可能发散的级数求和。因此 $L_b$ 中每个序列的部分和都收敛，其极限只含权重不超过 $b$ 的部分。这个上界的证明不需要先知道不同权重线性独立。

### 2. 带一个分母的乘积

若 $W=h_{i_1}\cdots h_{i_d}$，固定 $j$ 并令 $a$ 为满足 $i_t\le j$ 的因子个数，则

$$
p_j W - p_0 h_0^a h_1^{d-a}\in L_d. \qquad\text{(A)}
$$

对 $d$ 归纳。 $d=0$ 是第二类生成元。假设长度 $d$ 的 (A) 已证。由 $h_1=h_0+p_0$ 展开可知

$$
p_jW-p_0 h_0^d\in L_{d+1}.
$$

因而只要 $j\ne t$，将两个这样的式子相减，除以非零整数 $t-j$ 即得

$$
p_j p_t W\in L_{d+1}. \qquad\text{(B)}
$$

处理长度 $d+1$ 的乘积时，逐个将 $h_i$ 换成 $h_j$（若 $i\le j$）或 $h_{j+1}$（若 $i>j$）。每一步的差只涉及若干 $\pm p_t$，且走过的区间避开了 $t=j$。乘回 $p_j$ 和另外 $d$ 个因子后，(B) 保证差属于 $L_{d+1}$。最后用第二类生成元平移至 0，即得下一阶的 (A)。

### 3. 连续分母的有限差分

固定 $N$，令 $W_N=h_1\cdots h_N$， $B_{a,k}=p_a\cdots p_{a+k}$。对 $a+k\le N$，有

$$
k!\cdot B_{a,k}W_N -
p_0^{k+1}h_0^a h_1^{N-a-k}\in L_N. \qquad\text{(C)}
$$

$k=0$ 就是 (A)，因为 $1,\ldots,N$ 中有 $a$ 个指标不超过 $a$。若 $a+k+1\le N$，则

$$
(k+1) B_{a,k+1}=B_{a,k}-B_{a+1,k}.
$$

把两条 $k$ 阶结论相减，右边恰好提出因子 $h_1-h_0=p_0$，完成归纳。令 $N=q+1,a=0,k=q$，逐项求和便得到

$$
\boxed{ q! S_q = \sum_{m=1}^{\infty}\frac{H_m}{m^{q+1}}+R,\qquad
R\in \sum_{v\le q+1}\mathcal Z_v .}
$$

$\mathcal Z_v$ 表示权重 $v$ 的多重 ζ 值线性包，权重 0 包含常数。到这里没有使用算术张量几何。

### 4. 为何最高权重无法消去

设 $w=q+2\ge5$。借助 Hoffman 基定理投影到权重 $w$。主项本身是该权重的，因为 $H_m=H_{m-1}+1/m$。若 $S_q$ 是常数和单重 ζ 值的有限线性组合，主项就只能是 $\zeta(w)$ 的代数数倍。由 [Euler 和公式，见式 (3)](https://arxiv.org/pdf/2507.19502#page=1)，

$$
2\sum_{m\ge1}\frac{H_m}{m^{w-1}}=
(w+1)\zeta(w)-\sum_{r=2}^{w-2}\zeta(r)\zeta(w-r).
$$

于是后面的卷积也必须是 $\zeta(w)$ 的代数数倍。把每个偶数点 $\zeta(2i)$ 写成 $c_i\pi^{2i}$，其中 $c_i$ 为正有理数。由奇数点 ζ 值和 $\pi$ 的联合代数独立性，这个关系若成立，必为多项式恒等式，故可任意代入形式变量。

- $w$ 为奇数时，把代表 $\zeta(w)$ 的变量设为 0，其他变量都设为 1。卷积所有项非负， $r=2$ 的项严格为正。
- $w$ 为偶数时，把代表 $\pi$ 的变量设为 0，所有奇数点变量都设为 1。卷积所有项非负， $r=3$ 的项等于 1，包括 $w=6$。

两种情况中 $\zeta(w)$ 的代数数倍都变成零，矛盾。这一步只对已由独立性得到的多项式恒等式代入，不对实际 ζ 函数作变量替换。

### 5. 同时出现多个 $S_q$ 的情形

在任意有限关系中，选出系数非零的最大 $q$。投影到权重 $q+2$ 后，所有满足 $3\le j<q$ 的 $S_j$ 的各项都被消掉，单重 ζ 值只剩下可能的 $\zeta(q+2)$。这与第 4 节矛盾。若所有 $S_q$ 的系数都为零，常数和各单重 ζ 值分别属于不同权重且自身非零，由直和性即知其系数也都为零。

因此，在所述外部结果下， $1,\zeta(2),\zeta(3),\ldots,S_3,S_4,\ldots$ 在 $\overline{\mathbf Q}$ 上联合线性独立。形式证明给每个元素安排一个位置，常数放在 0， $\zeta(w)$ 放在 $2w$， $S_q$ 放在 $2(q+2)+1$。在有限关系中取系数非零的最后一个位置即可覆盖上述两种情形。

## Euler 公式与小参数的独立核验

为减少条件证明的前提，Lean 中直接证明了这里用到的 Euler 和公式。记 $Z_N(s)=\sum_{m=1}^N m^{-s}$， $A_N(w)=\sum_{m=1}^N H_{m-1}/m^{w-1}$。对 $w\ge3$ 有有限恒等式

$$
\begin{aligned}
\sum_{r=2}^{w-2} Z_N(r)Z_N(w-r)
  &=(w-1)Z_N(w)-2A_N(w)-2E_N(w),\\
E_N(w)&=\sum_{m=1}^N\frac{H_N-H_{N-m}}{m^{w-1}}.
\end{aligned}
$$

将左边按 $n=m$、 $n>m$、 $n<m$ 分开。对 $n>m$ 用有限几何和可得

$$
\sum_{r=2}^{w-2}\frac{1}{n^r m^{w-r}}
=\frac{1}{m^{w-1}}\left(\frac1{n-m}-\frac1n\right)
-\frac{1}{n^{w-1}}\left(\frac1{n-m}+\frac1m\right).
$$

第一项对 $n$ 求和，括号里的和为 $H_m-(H_N-H_{N-m})$。第二项对 $m$ 求和，括号里的和为 $2H_{n-1}$。对角线贡献 $(w-3)Z_N(w)$。由 $H_N-H_{N-m}\le m/(N+1-m)$ 得

$$
0\le E_N(w)\le\sum_{m=1}^N\frac{1}{m(N+1-m)}
=\frac{2H_N}{N+1}\longrightarrow0.
$$

因此可以在有限恒等式上取极限，得到第 4 节的公式。 $w=3$ 时左边为空和，得到 $A_\infty(3)=\zeta(3)$。

另令 $T_N=\sum_{a,b\ge1,\ a+b\le N}(ab)^{-2}$。把 $1/(a^2b^2)$ 展成
$(a^{-2}+b^{-2})/(a+b)^2+2(a^{-1}+b^{-1})/(a+b)^3$ 并按 $a+b$ 分组，得到

$$
0\le Z_N(2)^2-T_N=Z_N(4)-4A_N(4)\le E_N(3).
$$

最后的不等式来自对被截去的部分逐项使用 $b^{-2}\le b^{-1}$。令 $N\to\infty$ 就得到 $A_\infty(4)=\zeta(4)/4$。再代入 [Small.lean](lean/Small.lean) 的两个差分恒等式，得到

$$
S_1=\zeta(2)+2\zeta(3),\qquad
S_2=-\tfrac12\zeta(2)+\tfrac54\zeta(3)+\tfrac58\zeta(4).
$$

## 端到端 Lean 验证

[EndToEnd.lean](lean/EndToEnd.lean) 给出的最终结论如下。定理名都在 `HarmonicReduction.EndToEnd` 命名空间下。

| 定理 | 数学陈述 |
| --- | --- |
| `furdui` | 对每个 $q\ge1$，原题中的有理线性表示成立当且仅当 $q=1$ 或 $q=2$。 |
| `outside` | 对每个 $q\ge3$，原级数收敛，其和不属于常数 1 和全部整数点单重 ζ 值的有理线性包。 |
| `joint_alg` | 存在一列实数 $x_i$，对每个 $i\ge0$ 都有 $x_i=S_{i+3}$，并且 $1$、全部 $\zeta(i+2)$ 和全部 $x_i$ 在 $\overline{\mathbf Q}$ 上联合线性独立。 |
| `joint_rat` | 同一数族在 $\mathbf Q$ 上联合线性独立。 |

这里的存在量词来自收敛性。每个 $x_i$ 都由给定级数的部分和极限唯一确定。联合独立性的形式陈述使用带标签的指标，常数、单重 ζ 值和调和数乘积各有自己的标签，因而不会因预先去重而漏掉潜在的线性关系。

### 用标准函数直接陈述结果

[Statements.lean](lean/Statements.lean) 把 $S_q$ 定义为含 mathlib 调和数 `harmonic` 的无穷和。`hasSum` 利用各项非负，把部分和收敛转为 `HasSum`。`classification` 将线性包展开成 $q+1$ 个有理系数的有限和，所用的 ζ 值取自 `riemannZeta`。在正整数点 $k\ge2$，这些值的虚部为零，见 [ZetaBridge.zeta_eq](lean/ZetaBridge.lean)。

`joint` 把上面的 $x_i$ 换成 $S_{i+3}$。`outside_alg` 从线性独立性推出 $S_q$ 不属于常数项和全部单重 ζ 值的代数数线性包。若 $q\ge3$ 且 $S_q$ 为代数数，则在复数域中 $S_q=S_q\cdot 1$ 已经给出了这样的表示。因此 $S_q$ 超越。这一步对应 `transcendental`。这五条定理的公理报告见[仓库复验记录](verification.txt)。

### 上游如何接入

[OpenAI 定理入口](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/HoffmanBasis.lean)中的三条定理通过 [MIT 存档的 Lean 证明导出](https://math.mit.edu/~drew/leopoldt/#HoffmanBasis)接入。导出的哈希校验通过后，Lean 4.34.1 的内核对本机 mathlib 之外的 20,661 个声明逐条检查。合并时对新增的私有名称及其引用统一加前缀，保留公开定理名称。

- [ZetaBridge](lean/ZetaBridge.lean) 证明本地级数 $Z(i)$ 在复数中的像等于 $\zeta(i+2)$，其中使用 mathlib 的 `riemannZeta`。用 mathlib 的伯努利数公式与级数正性构造偶数点系数。再通过上游 `algebraicIndependent_pi_oddZeta` 得到所需的代数独立性。
- [TupleSum](lean/TupleSum.lean) 对严格递增元组和“最大指标加上界内的剩余元组”构造双射。通过非负可和性验证分组，得到每个嵌套和对应的 [Hoffman 定义](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/Hoffman/Defs.lean)中的数值、权重和末指数条件。
- [BasisBridge](lean/BasisBridge.lean) 利用 `hoffman_basis_rat` 取得跨权重独立性和按权重张成性。对复数等式取实部，将有理线性包转回实数。空字的值也由 Lean 证明为 1。
- [Family](lean/Family.lean) 的一般系数域定理在最终文件中取 $K=\overline{\mathbf Q}$ 和 $V=\mathbf C$。实数嵌入复数后，所需的两项独立性分别由 `hoffman_basis_alg` 和 `algebraicIndependent_pi_oddZeta` 提供。

[归约定理](lean/Extension.lean)、[Euler 和公式](lean/Euler.lean)及[低权重求值](lean/LowWeights.lean)本身都不使用上游独立性。原先的 [分类](lean/Hoffman.lean) 和 [全族定理](lean/Family.lean) 仍可独立用作条件定理。四个最终定理的类型不含这两组外部参数。

三个上游定理和四个最终定理的公理依赖均为 `propext`、`Classical.choice` 和 `Quot.sound`。验证复用了固定版本的 Lean 标准库和 mathlib。上游检查的对象是已发布的证明项，未从源码重编整个 OpenAI 仓库。此结果不涉及研究优先权认定。见[复验说明](lean/README.md)与[本次记录](lean/end-to-end.txt)。
