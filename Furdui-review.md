# Furdui–Sîntămărian 猜想的成立范围

**中文证明** · [English proof](Furdui-review.en.md) · [项目首页](README.md) · [定理陈述](lean/Statements.lean) · [复验记录](verification.txt) · [参考文献](THIRD_PARTY.md#mathematical-references)

> **AI 协作声明 · AI disclosure**
>
> 本项目的数学推导、Lean 形式化、复验脚本和文档主要由 AI 完成。仓库维护者发起了这项工作并决定将成果存档，不主张独立完成了数学证明。形式化证明由 Lean 内核检查。
>
> AI produced most of the mathematical derivations, Lean formalization, verification scripts, and documentation for this project. The repository maintainer initiated the work and chose to archive the results. The maintainer does not claim to have developed the mathematical proof independently. The Lean kernel checked the formal proofs.

## 问题与结论

令 $H_0=0$，并记 $H_n=\sum_{j=1}^n 1/j$。对每个正整数 $q$，定义

$$
S_q=\sum_{n=1}^{\infty}\prod_{i=0}^{q}\frac{H_{n+i}}{n+i}.
$$

乘积共有 $q+1$ 个因子。对固定的 $q\ge1$，通项为 $O_q((1+\log n)^{q+1}/n^{q+1})$，故级数绝对收敛。

Furdui 与 Sîntămărian 在 [2023 年的论文第 38 页](https://ssmr.ro/gazeta/gma/2023/gma1-2-2023-continut.pdf#page=38)提出猜想，认为 $S_q$ 总属于 $\zeta(2),\ldots,\zeta(q+2)$ 的有理线性包。原文用 $k$ 表示这里的 $q$，并给出了两个和三个因子的求值公式。Chen 与 Nguyen 在[定理 1](https://math.colgate.edu/~integers/aap6/aap6.pdf#page=9)中给出了四个因子时的显式公式，并指出它可能构成反例。该公式含有一项 $-\zeta(2)\zeta(3)/6$。问题在于，这个乘积本身能否改写成原猜想所允许的 ζ 值的有理线性组合。

**定理一（完整分类）** 对每个 $q\ge1$，有

$$
S_q\in\mathrm{span}_{\mathbb Q}\lbrace\zeta(2),\ldots,\zeta(q+2)\rbrace
\quad\Longleftrightarrow\quad q\in\lbrace 1,2\rbrace.
$$

**定理二（联合线性独立性）** 下列带指标的数族

$$
1,\quad \zeta(2),\zeta(3),\ldots,\quad S_3,S_4,\ldots
$$

在代数数域 $\overline{\mathbb Q}$ 上线性独立。这里的线性组合都只含有限个非零系数。特别地，

$$
q\ge3\quad\Longrightarrow\quad
S_q\notin\mathrm{span}_{\overline{\mathbb Q}}
\lbrace 1,\zeta(2),\zeta(3),\ldots\rbrace.
$$

因此，对每个 $q\ge3$，原猜想要求的有理线性表示都不成立。这也说明每个这样的 $S_q$ 都是超越数，因为任何代数数都能写成常数 $1$ 的代数数倍。

**证明思路** 先用[有限差分](#有限差分归约)从 $q!S_q$ 中分离出一个 Euler 和，并给出所有余项的权重上界。再用[两条独立性定理](#独立性论证)证明，在可能的线性关系中，这个 Euler 和无法被抵消。随后从有限和出发，[推导 Euler 公式并计算两个小参数的值](#euler-公式与小参数求值)。最后两节分别[复核另一种推导](#部分分式法的逐项复核)并[说明数学证明与 Lean 形式化的对应关系](#端到端-lean-验证)。

## 有限差分归约

本文采用求和指标严格递增的多重 ζ 值记法。设 $s_1,\ldots,s_t$ 均为正整数，且 $s_t\ge2$，定义

$$
\zeta(s_1,\ldots,s_t)
=\sum_{1\le m_1\lt\cdots\lt m_t}
\frac{1}{m_1^{s_1}\cdots m_t^{s_t}}.
$$

多重 ζ 值的**权重**是各指数之和 $s_1+\cdots+s_t$。记 $\mathcal Z_v$ 为所有权重为 $v$ 的多重 ζ 值的有理线性包。空字对应的值为一，故 $\mathcal Z_0=\mathbb Q$，另有 $\mathcal Z_1=0$。本节所说的权重上界，只表示相应的数属于该上界以内各权重空间之和。暂时无需证明这个和是直和。

与 [Reduction.lean](lean/Reduction.lean) 和 [Series.lean](lean/Series.lean) 一致，以下序列用非负整数 $n\ge0$ 编号，序列之间的运算都逐项进行。对 $j\ge0$，令

$$
p_j(n)=\frac{1}{n+j+1},\qquad h_j(n)=H_{n+j}.
$$

下面的归约用到两条恒等式

$$
h_{i+1}=h_i+p_i,\qquad p_i-p_j=(j-i)p_i p_j.
$$

### 1. 余项求和与权重上界

对非负整数 $b$，令 $L_b$ 为以下两类序列生成的有理线性空间。

1. $p_0^{r+2}h_0^d$，其中 $r,d\ge0$ 且 $r+d+2\le b$。
2. $p_jh_j^a h_{j+1}^c-p_0h_0^a h_1^c$，其中 $j,a,c\ge0$，对次数不作限制。

第一类序列的和属于 $\mathcal Z_{r+d+2}$。把 $H_n^d$ 展开成多重和，其中 $d$ 个指标都在 $1$ 与 $n$ 之间。按指标的大小关系分组，指标相等时把相应的指数相加。最后一个指标 $n+1$ 严格大于其他所有指标，其指数为 $r+2\ge2$。因此，每组求和都给出一个具有上述权重的收敛多重 ζ 值。当 $d=0$ 时，和就是 $\zeta(r+2)$。

第二类序列可写成 $f(n+j)-f(n)$，其中 $f(n)=p_0(n)h_0(n)^a h_1(n)^c$ 趋于零。先取有限和，得到

$$
\begin{aligned}
\sum_{n=0}^{N-1}\big(f(n+j)-f(n)\big)
&=\sum_{i=0}^{j-1} f(N+i)-\sum_{i=0}^{j-1}f(i)\\
&\longrightarrow -\sum_{i=0}^{j-1}f(i)\in\mathbb Q.
\end{aligned}
$$

边界上的每个函数值都是有理数。平移前后的两个级数分开求和时都可能发散，因此这里始终对差求和。由此可知 $L_b$ 中每个序列的部分和都收敛，极限属于 $\sum_{v=0}^{b}\mathcal Z_v$。由定义还有 $L_b\subseteq L_{b+1}$。

### 2. 带一个分母的乘积

令 $W=h_{i_1}\cdots h_{i_d}$，允许指标重复，也允许空乘积。固定 $j$，令 $a$ 为满足 $i_t\le j$ 的因子个数。我们要证明

$$
p_jW-p_0h_0^a h_1^{d-a}\in L_d. \qquad\text{(A)}
$$

对 $d$ 作归纳。当 $d=0$ 时，左端就是第二类生成元。假设长度为 $d$ 的任意乘积都满足 (A)。利用 $h_1=h_0+p_0$ 展开，得到

$$
p_jW-p_0h_0^d\in L_{d+1}.
$$

事实上，展开后多出的每一项都是 $p_0^{\ell+1}h_0^{d-\ell}$ 的有理数倍，其中 $1\le\ell\le d$。这个单项式是权重为 $d+1$ 的第一类生成元。分别对指标 $j$ 和 $t$ 写出上式，再将两式相减。当 $j\ne t$ 时，除以 $t-j$ 并利用 $p_j-p_t$ 的恒等式，得到

$$
p_jp_t W\in L_{d+1}. \qquad\text{(B)}
$$

现在考虑长度为 $d+1$ 的乘积，并在它前面乘上 $p_j$。依次考察每个 $h_i$，用 $h_j$ 替换满足 $i\le j$ 的因子，用 $h_{j+1}$ 替换满足 $i\gt j$ 的因子。前一种替换用到 $h_j-h_i=\sum_{t=i}^{j-1}p_t$，后一种用到 $h_i-h_{j+1}=\sum_{t=j+1}^{i-1}p_t$。两个求和区间都避开了 $t=j$。乘回 $p_j$ 和另外 $d$ 个因子后，由 (B) 可知每一步的差都属于 $L_{d+1}$。最后用第二类生成元将 $p_jh_j^a h_{j+1}^{d+1-a}$ 平移回下标零，即得长度为 $d+1$ 时的 (A)。

### 3. 连续分母的有限差分

固定 $N$，记 $W_N=h_1\cdots h_N$，并令 $B_{a,k}=p_a\cdots p_{a+k}$。对满足 $a,k\ge0$ 且 $a+k\le N$ 的整数，有

$$
k!\cdot B_{a,k} W_N-p_0^{k+1}h_0^a h_1^{N-a-k}\in L_N.
\qquad\text{(C)}
$$

当 $k=0$ 时，这就是 (A)，因为不超过 $a$ 的指标在 $1,\ldots,N$ 中恰有 $a$ 个。作归纳时，设 $a+k+1\le N$。提出两个乘积中的公因子，再用 $p_a-p_{a+k+1}$ 的恒等式，得到

$$
(k+1)B_{a,k+1}=B_{a,k}-B_{a+1,k}.
$$

对 $k$ 阶的 (C)，用起点为 $a$ 的式子减去起点为 $a+1$ 的式子。两式中第二项之差为

$$
p_0^{k+1}h_0^a h_1^{N-a-k-1}(h_1-h_0)
=p_0^{k+2}h_0^a h_1^{N-a-k-1}.
$$

这就证明了 $k+1$ 阶的 (C)，且权重上界始终为 $N$。令 $N=q+1$，再取 $a=0$ 和 $k=q$。此时 $B_{0,q}W_{q+1}$ 是 $S_q$ 中起始下标为 $n+1$ 的通项，第二项是 $H_{n+1}/(n+1)^{q+1}$。逐项求和并令 $m=n+1$，便得到归约公式

$$
\boxed{q!\cdot S_q=\sum_{m=1}^{\infty}\frac{H_m}{m^{q+1}}+R_q},
\qquad R_q\in\sum_{v=0}^{q+1}\mathcal Z_v.
$$

在 Lean 中，先由 [`leading`](lean/Reduction.lean#L279) 得到通项的分解，再由 [`reduction`](lean/Extension.lean#L12-L20) 完成求和，其中 `reduction k` 对应这里的 $q=k+1$。这些步骤均不依赖独立性定理。

## 独立性论证

接下来的两步用到 OpenAI 的论文 [*Algebraic independence of odd zeta values* 第 1 节](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/paper.pdf)中的两个结果。另见[上游形式化范围说明](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md#scope)。

- **Hoffman 基定理** 考虑指数序列只含 $2$ 和 $3$ 的多重 ζ 值。每个权重空间 $\mathcal Z_v$ 在 $\mathbb Q$ 上由其中权重为 $v$ 的那些值张成。把所有权重的这些值放在一起，再加上空字对应的 $1$，所得数族在 $\overline{\mathbb Q}$ 上线性独立。因此，把系数域扩充到 $\overline{\mathbb Q}$ 后，各权重空间之和是直和。在这个直和上，只保留某一权重的 Hoffman 字所对应的项，就得到了向该权重空间的投影。
- **代数独立性定理** $\pi,\zeta(3),\zeta(5),\ldots$ 在 $\overline{\mathbb Q}$ 上代数独立。因此，若一个系数均为代数数的多项式在这组数上取值为零，它就必定是零多项式。

第一条定理把 Euler 和与余项分开。第二条定理用来证明这个 Euler 和不可能是同权重单重 ζ 值的代数数倍。

### 4. 为何最高权重无法消去

对每个整数 $w\ge3$，记

$$
U_w=\sum_{m=1}^{\infty}\frac{H_m}{m^{w-1}}
=\zeta(1,w-1)+\zeta(w).
$$

第二个等号由 $H_m=H_{m-1}+1/m$ 和求和指标严格递增的约定得到。因此 $U_w\in\mathcal Z_w$。

现在固定 $q\ge3$，令 $w=q+2\ge5$。把归约公式投影到权重 $w$ 的空间后，余项 $R_q$ 的投影为零，右端只剩下 $U_w$。如果 $S_q$ 能表示成常数 $1$ 和单重 ζ 值的有限线性组合，且系数都是代数数，那么投影后 $U_w$ 就必须是 $\zeta(w)$ 的代数数倍。

由 [Euler 和公式，见 Chen 与 Nguyen 预印本的式 (3)](https://arxiv.org/pdf/2507.19502#page=1)，有

$$
2U_w=(w+1)\zeta(w)-\sum_{r=2}^{w-2}\zeta(r)\zeta(w-r).
$$

我们将在[下文证明这一恒等式](#euler-公式与小参数求值)。若 $U_w=c\zeta(w)$，其中 $c\in\overline{\mathbb Q}$，则右端的卷积和等于 $(w+1-2c)\zeta(w)$。把每个偶数点的 ζ 值写成 $\zeta(2i)=c_i\pi^{2i}$，其中 $c_i$ 是正有理数。为 $\pi$ 和式中出现的每一个奇数点 ζ 值分别引入一个变量。由代数独立性可知，上述等式若成立，就必定是关于这些变量的多项式恒等式。

- **当 $w$ 为奇数时**，令代表 $\zeta(w)$ 的变量为零，其余变量均为一。卷积和中的各项都非负。由于 $r=2$ 时的另一个指标 $w-2$ 是不小于 $3$ 的奇数，这一项严格为正。
- **当 $w$ 为偶数时**，令代表 $\pi$ 的变量为零，所有代表奇数点 ζ 值的变量均为一。卷积和中的各项仍都非负。由于 $r=3$ 时的另一个指标 $w-3$ 是不小于 $3$ 的奇数，这一项等于一。这也包括 $w=6$ 时该项为平方的情形。

在两种情况下，假设中的 $\zeta(w)$ 的代数数倍都变为零，而卷积和严格为正，矛盾。这里的代入只作用于形式多项式恒等式，ζ 函数的实际取值始终不变。所以 $U_w$ 不可能是 $\zeta(w)$ 的代数数倍。

### 5. 同时涉及多个级数的线性关系

设 $I\subseteq\lbrace 2,3,\ldots\rbrace$ 和 $J\subseteq\lbrace 3,4,\ldots\rbrace$ 是两个有限集。考虑 $\overline{\mathbb Q}$ 上的线性关系

$$
a_0+\sum_{k\in I}a_k\zeta(k)+\sum_{j\in J}b_j S_j=0.
$$

若有某个 $b_j$ 非零，取这类指标中最大的一个，记为 $q$。将关系式投影到权重 $w=q+2$ 的空间。当 $3\le j\lt q$ 时，级数 $S_j$ 的各部分权重至多为 $j+2\lt w$。单重 ζ 值中只可能留下 $\zeta(w)$，即使 $I$ 含有更大的指标也是如此。对缺失的项取 $a_w=0$（即 $w\notin I$ 的情形），于是得到

$$
a_w\zeta(w)+\frac{b_q}{q!}U_w=0.
$$

由于 $b_q\ne0$，这与第 4 步矛盾。故所有 $b_j$ 都为零。剩下的 $1$ 和各个 $\zeta(k)$ 都非零且权重互异，因此其余系数也都为零。这就证明了定理二，也证明了定理一的必要性。

[Family.lean](lean/Family.lean) 把常数放在位置 $0$，把 $\zeta(w)$ 放在位置 $2w$，把 $S_q$ 放在位置 $2(q+2)+1$。在系数非零的项中取位置最大的一项，就能用同一个论证处理上述两种情形。

## Euler 公式与小参数求值

现在证明第 4 步所用的恒等式，并计算定理一充分性证明所需的两个级数。本节不依赖上游独立性定理。

### Euler 公式的有限和形式

记 $Z_N(s)=\sum_{m=1}^N m^{-s}$，并令 $A_N(w)=\sum_{m=1}^N H_{m-1}/m^{w-1}$。对整数 $w\ge3$ 和 $N\ge1$，[Euler.lean](lean/Euler.lean) 证明了下面的有限和恒等式

$$
\begin{aligned}
\sum_{r=2}^{w-2}Z_N(r)Z_N(w-r)
&=(w-1)Z_N(w)-2A_N(w)-2E_N(w),\\
E_N(w)&=\sum_{m=1}^N\frac{H_N-H_{N-m}}{m^{w-1}}.
\end{aligned}
$$

展开左端各个乘积，把正方形区域 $1\le m,n\le N$ 分成对角线和两个三角形。对角线贡献 $(w-3)Z_N(w)$。由 $r\mapsto w-r$ 的对称性，两个三角形上的和相等。当 $n\gt m$ 时，利用有限等比数列求和公式可得

$$
\begin{aligned}
\sum_{r=2}^{w-2}\frac{1}{n^r m^{w-r}}
&=\frac{1}{m^{w-1}}\left(\frac{1}{n-m}-\frac{1}{n}\right)\\
&\quad-\frac{1}{n^{w-1}}\left(\frac{1}{n-m}+\frac{1}{m}\right).
\end{aligned}
$$

对第一项，先对 $n=m+1,\ldots,N$ 求和，括号内各项之和为 $H_m-(H_N-H_{N-m})$。对第二项，先对 $m=1,\ldots,n-1$ 求和，括号内各项之和为 $2H_{n-1}$。因此一个三角形上的和为

$$
A_N(w)+Z_N(w)-E_N(w)-2A_N(w)
=Z_N(w)-A_N(w)-E_N(w).
$$

将上式乘二再加上对角线的贡献，便得到所要证明的有限和恒等式。由 $H_N-H_{N-m}\le m/(N+1-m)$ 和 $w\ge3$ 可得

$$
0\le E_N(w)\le\sum_{m=1}^N\frac{1}{m(N+1-m)}
=\frac{2H_N}{N+1}\longrightarrow0.
$$

记 $A_\infty(w)$ 为 $A_N(w)$ 的极限。在有限和恒等式中取极限，再利用 $U_w=A_\infty(w)+\zeta(w)$，就得到第 4 步的 Euler 公式。当 $w=3$ 时，卷积和为空和，故 $A_\infty(3)=\zeta(3)$。

### 权重为四的 Euler 和

按照 [LowWeights.lean](lean/LowWeights.lean) 的做法，比较平方 $Z_N(2)^2$ 与在三角形区域内截取的部分和

$$
T_N=\sum_{a=1}^{N-1}\sum_{b=1}^{N-a}\frac{1}{a^2b^2}.
$$

对每一对正整数都有

$$
\frac{1}{a^2b^2}
=\frac{a^{-2}+b^{-2}}{(a+b)^2}
+\frac{2(a^{-1}+b^{-1})}{(a+b)^3}.
$$

按 $m=a+b$ 分组，可得 $T_N=2\sum_{m=1}^N Z_{m-1}(2)/m^2+4A_N(4)$，其中 $Z_0(2)=0$。将正方形区域沿对角线拆开，两个三角形之和恰好等于上式的第一项，对角线则贡献 $Z_N(4)$。被截去的指标对满足 $1\le a,b\le N$ 且 $b\gt N-a$。对这些项逐一使用 $b^{-2}\le b^{-1}$，就得到被截去部分的上界 $\sum_{a=1}^N(H_N-H_{N-a})/a^2=E_N(3)$。因此

$$
0\le Z_N(2)^2-T_N=Z_N(4)-4A_N(4)\le E_N(3).
$$

取极限便有 $A_\infty(4)=\zeta(4)/4$。

### 两个和三个因子的求值

下面写出 [Small.lean](lean/Small.lean) 中用于望远镜求和的两条差分恒等式。仍从零开始编号，令

$$
F_q(n)=\prod_{i=0}^{q}\big(p_i(n)h_{i+1}(n)\big),\qquad
M_{r,d}(n)=\frac{H_n^d}{(n+1)^{r+2}}.
$$

于是 $S_q=\sum_{n\ge0} F_q(n)$。记前向差分为 $\Delta b(n)=b(n+1)-b(n)$。以下公式中省略自变量 $n$，记 $p=p_0(n)$ 和 $t=p_1(n)$，再令 $u_a=pH_n^a$。定义

$$
\begin{aligned}
b_1(n)={}&-u_2-u_1-pu_1,\\
b_2(n)={}&(2u_3-u_2-3u_1)(1-t)\\
&+(2u_2-2u_1)(1-t)t\\
&-2u_3+u_2+5u_1\\
&-(6u_2+2u_1)p-4u_1p^2.
\end{aligned}
$$

对每个下标，以下两条恒等式都成立

$$
\begin{aligned}
F_1&=M_{0,1}+M_{1,0}+M_{0,0}+\Delta b_1,\\
4F_2&=2M_{1,1}+2M_{0,1}+2M_{2,0}\\
&\quad+3M_{1,0}-2M_{0,0}+\Delta b_2.
\end{aligned}
$$

由 $H_{n+1}=H_n+p$ 可得 $H_{n+2}=H_n+p+t$ 和 $H_{n+3}=H_n+p+t+p_2(n)$。代入这三个等式并消去分母，即可核对这两条恒等式。计算差分时要注意，平移 $n\mapsto n+1$ 会使 $(p,t)$ 变为 $(t,p_2(n))$，其中 $t=p/(1+p)$，而 $p_2(n)=p/(1+2p)$。

两个初值 $b_1(0)$ 和 $b_2(0)$ 都为零。由于 $H_n^a/(n+1)\to0$ 对每个固定的 $a$ 都成立，两个序列也都趋于零。因此，两条差分各自求和后均为零。将其余各项求和，得到

$$
\begin{aligned}
S_1&=A_\infty(3)+\zeta(3)+\zeta(2),\\
4S_2&=2A_\infty(4)+2A_\infty(3)+2\zeta(4)\\
&\quad+3\zeta(3)-2\zeta(2).
\end{aligned}
$$

代入刚刚求得的两个 Euler 和的值，得到

$$
\begin{aligned}
S_1&=\zeta(2)+2\zeta(3),\\
S_2&=-\frac12\zeta(2)+\frac54\zeta(3)+\frac58\zeta(4).
\end{aligned}
$$

这就给出了原猜想要求的两条有理线性表示。定理一证毕。

## 部分分式法的逐项复核

本项目早期还曾用部分分式法推导归约公式，[英文证明](Furdui-review.en.md)也列出了这一路线的复核结果。平移极点时，调和数的下标也随之改变，会产生一个修正项。上面的有限差分证明避开了逐个处理单极点的步骤。

本节暂用正整数作为下标，记 $y_n=H_{n-1}$，考虑有理函数

$$
D(x,y)=\prod_{i=0}^q\frac{y+\sum_{t=0}^i (x+t)^{-1}}{x+i}.
$$

原级数的通项就是 $D(n,y_n)$。比较系数时，先把 $y$ 视为独立变量。为将下标为 $j\ge1$ 的极点平移一步，取 $g(n)=y_n^d/(n+j-1)^s$，其中 $s\ge1$。由于 $y_{n+1}=y_n+1/n$，有

$$
\begin{aligned}
\frac{y_n^d}{(n+j)^s}-\frac{y_n^d}{(n+j-1)^s}
&=\Delta g(n)\\
&\quad-\frac{(y_n+1/n)^d-y_n^d}{(n+j)^s}.
\end{aligned}
$$

| 复核项目 | 论证 |
| --- | --- |
| 原级数的收敛性 | 证明开头给出的含对数的上界对每个固定的 $q\ge1$ 都可求和。 |
| 局部主部的符号 | 在 $x=-j$ 处，其余分母因子的乘积为 $(-1)^j j!(q-j)!$。恰有 $j$ 个分子在此处正则，另外 $q+1-j$ 个分子都含有该极点。 |
| 平移时差分的方向 | 取 $\Delta g(n)=g(n+1)-g(n)$ 时，上式中的修正项前应当取负号。 |
| 上界是否严格降低 | 二项式展开后，新出现的分母为 $n^\ell(n+j)^s$，其中 $1\le\ell\le d$。由于 $j\ge1$，两个极点互异。分解为部分分式后，极点的阶数至多为 $\max(\ell,s)$，且 $d-\ell+\max(\ell,s)\lt d+s$。 |
| 单极点与发散级数 | 固定形式变量 $y$。原有理函数 $D(x,y)$ 和按 $(x,y)\mapsto(x+1,y+1/x)$ 构造的差分都为 $O(x^{-2})$（这里令 $x\to\infty$）。因此，合并后的 $1/x$ 项系数必须是关于 $y$ 的零多项式。如果先代入 $H_{n-1}$ 再比较系数，论证就不充分。 |
| 差分的边界项 | 上端的边界项为 $O((1+\log n)^d/n)$，趋于零。下端的边界项是有理数，即使非零也可归入权重零。 |
| 不同权重之间的抵消 | 仅凭 $\pi$ 与奇数点 ζ 值的代数独立性，无法在投影时舍去较低权重的部分。第 4 步还用到了 Hoffman 基定理所保证的直和性。 |
| 偶权重时的重数 | 当 $q=4$ 时，权重为 $w=6$，此时 $\zeta(3)^2$ 在卷积和中只出现一次。它通过 Euler 和对 $S_4$ 贡献的系数为 $-1/(2\cdot4!)=-1/48$。第 4 步的代入法无需把各项配对计数。 |
| 多个级数同时参与的关系 | 在系数非零的级数中选取最大的下标 $q$。即使关系式中还含有参数大于 $q+2$ 的单重 ζ 值，它们也会被投影消去。 |

## 端到端 Lean 验证

### 最终定理

[EndToEnd.lean](lean/EndToEnd.lean) 将上游已证定理接入本地证明。以下定理都位于 `HarmonicReduction.EndToEnd` 命名空间下。

| 定理 | 数学陈述 |
| --- | --- |
| `furdui` | 对每个 $q\ge1$，原猜想要求的有理线性表示成立当且仅当 $q=1$ 或 $q=2$。 |
| `outside` | 对 $q\ge3$，原级数收敛，其和不属于常数 $1$ 和所有不小于 $2$ 的整数点处的单重 ζ 值的有理线性包。 |
| `joint_alg` | 存在实数序列 $x_i=S_{i+3}$，其中 $i\ge0$，使得 $1$、全部 $\zeta(i+2)$ 和全部 $x_i$ 在 $\overline{\mathbb Q}$ 上联合线性独立。 |
| `joint_rat` | 同一个带指标的数族在 $\mathbb Q$ 上线性独立。 |

存在量词体现了级数的收敛性。每个 $x_i$ 都由相应级数的部分和极限唯一确定。[指标类型](lean/Family.lean#L11-L19)用不同的标签区分常数、单重 ζ 值和调和数乘积级数。即使两个指标对应同一个数，形式化陈述也会保留这两个指标，因而不会漏掉由两值相等产生的非平凡线性关系。

### 用 mathlib 的标准定义陈述结果

[Statements.lean](lean/Statements.lean) 将 `S q` 定义为用 mathlib 的调和数函数 `harmonic` 写成的无穷和。下标为 `n` 的通项以 $H_{n+1}/(n+1)$ 为第一个因子，共有 $q+1$ 个因子。以下五条定理位于 `HarmonicReduction.Statements` 命名空间下。

- [`hasSum`](lean/Statements.lean#L39) 利用通项非负，将部分和收敛转为 `HasSum` 陈述。
- [`classification`](lean/Statements.lean#L47) 将属于线性包的条件写成含有 $q+1$ 个有理系数的有限和等式。这里取 `riemannZeta` 在整数点 $k\ge2$ 处的实部。这些值的虚部为零，见 [`ZetaBridge.zeta_eq`](lean/ZetaBridge.lean)。
- [`joint`](lean/Statements.lean#L79) 将存在量词给出的 $x_i$ 换成 $S_{i+3}$。
- [`outside_alg`](lean/Statements.lean#L92) 推出级数的和不属于常数 $1$ 和全部单重 ζ 值在代数数域上的线性包。
- [`transcendental`](lean/Statements.lean#L104) 利用反证法。假如 $S_q$ 是代数数，则 $S_q=S_q\cdot1$ 已经给出了上一步在 $\mathbb C$ 中排除的线性表示。

### 上游如何接入

[OpenAI 的 Lean 源码](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/HoffmanBasis.lean)中的三条定理通过 [MIT 存档的证明导出文件](https://math.mit.edu/~drew/leopoldt/#HoffmanBasis)接入。重放程序先核对了 [SHA-256 校验值](THIRD_PARTY.md#upstream-proof)，再由 Lean 4.34.1 内核逐条检查在本地 mathlib 环境基础上新增的 20,661 个声明。合并模块时，[重放工具](lean/replay/Replay.lean)为新增的私有名称及其引用统一添加前缀，同时保留公开定理的名称。

1. [ZetaBridge.lean](lean/ZetaBridge.lean) 证明本地级数 `Z i` 嵌入复数域后等于 $\zeta(i+2)$。证明用 mathlib 的伯努利数公式和级数的正性得到偶数点公式中的正有理系数。所需的代数独立性来自 `algebraicIndependent_pi_oddZeta`。
2. [TupleSum.lean](lean/TupleSum.lean) 把严格递增的元组拆成最大元素和一个以该元素为严格上界的较短元组。这一双射和非负项的可求和性保证了重新分组的合法性，从而将嵌套和与[上游多重 ζ 值定义](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/Hoffman/Defs.lean)对应起来，同时核对权重和末指数条件。
3. [BasisBridge.lean](lean/BasisBridge.lean) 利用 `hoffman_basis_rat` 得到所有 Hoffman 字对应数值的联合线性独立性和按权重的张成性。对复数等式取实部，就能把有理线性包中的表示转回实数域。这里还证明了空字的值为 $1$。
4. [Family.lean](lean/Family.lean) 允许在一般的系数域 $K$ 和包含它的域 $V$ 中进行论证。证明 `joint_alg` 时取 $K=\overline{\mathbb Q}$ 和 $V=\mathbb C$。将实数嵌入 $\mathbb C$ 后，所需的两项独立性分别由 `hoffman_basis_alg` 和 `algebraicIndependent_pi_oddZeta` 提供。

[归约定理](lean/Extension.lean#L12-L20)、[Euler 和公式](lean/Euler.lean)和[低权重 Euler 和的求值](lean/LowWeights.lean)本身都不使用上游独立性定理。[分类定理](lean/Hoffman.lean)和[全族定理](lean/Family.lean)也可以单独作为带有明确假设的条件定理使用。调用 `EndToEnd.lean` 中的四条最终定理时，无需另行提供这些假设。

### 复验记录的范围

[PowerShell 复验记录](lean/end-to-end.txt)覆盖截至 `EndToEnd.lean` 的 17 个模块。[完整复验记录](verification.txt)还包括 `Statements.lean`，共重放 18 个模块。三条上游定理、四条端到端定理和五条使用 mathlib 标准定义的定理，其公理报告都只列出 `propext`、`Classical.choice` 和 `Quot.sound`。

复验使用固定版本的 Lean 标准库和已编译的 mathlib 依赖，重放了已发布的证明项，未从源码重编整个 OpenAI 仓库。内核检查的对象是形式化陈述及其证明。判断数学成果的优先权还需另行考察文献。详见[中文复验说明](README.md#完整复验)、[模块指南](lean/README.md)和[第三方来源](THIRD_PARTY.md)。
