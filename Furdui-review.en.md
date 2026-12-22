# The exact range of the Furdui–Sîntămărian conjecture

[中文证明](Furdui-review.md) · **English proof** · [Overview](README.en.md) · [Lean statements](lean/Statements.lean) · [Verification log](verification.txt) · [References](THIRD_PARTY.md#mathematical-references)

> **AI 协作声明 · AI disclosure**
>
> 本项目的数学推导、Lean 形式化、复验脚本和文档主要由 AI 完成。仓库维护者发起了这项工作并决定将成果存档，不主张独立完成了数学证明。形式化证明由 Lean 内核检查。
>
> AI produced most of the mathematical derivations, Lean formalization, verification scripts, and documentation for this project. The repository maintainer initiated the work and chose to archive the results. The maintainer does not claim to have developed the mathematical proof independently. The Lean kernel checked the formal proofs.

## Problem and results

Let $H_0=0$ and $H_n=\sum_{j=1}^n 1/j$. For every positive integer $q$, define

$$
S_q=\sum_{n=1}^{\infty}\prod_{i=0}^{q}\frac{H_{n+i}}{n+i}.
$$

There are $q+1$ factors. For fixed $q\ge1$ the summand is $O_q((1+\log n)^{q+1}/n^{q+1})$, so the series converges absolutely.

[Furdui and Sîntămărian, p. 38](https://ssmr.ro/gazeta/gma/2023/gma1-2-2023-continut.pdf#page=38) conjectured in 2023 that $S_q$ always belongs to the rational span of $\zeta(2),\ldots,\zeta(q+2)$. They wrote $k$ for our $q$ and gave the evaluations for two and three factors. [Chen and Nguyen, Theorem 1](https://math.colgate.edu/~integers/aap6/aap6.pdf#page=9) evaluated the four-factor sum and identified it as a potential counterexample. Their formula contains the term $-\zeta(2)\zeta(3)/6$. The issue is whether that product can itself be written as a rational linear combination of the allowed values.

**Theorem 1 (classification).** For $q\ge1$,

$$
S_q\in\mathrm{span}_{\mathbb Q}\lbrace\zeta(2),\ldots,\zeta(q+2)\rbrace
\quad\Longleftrightarrow\quad q\in\lbrace 1,2\rbrace.
$$

**Theorem 2 (joint linear independence).** The indexed family

$$
1,\quad \zeta(2),\zeta(3),\ldots,\quad S_3,S_4,\ldots
$$

is linearly independent over the field $\overline{\mathbb Q}$ of algebraic numbers. All linear combinations here have finite support. In particular,

$$
q\ge3\quad\Longrightarrow\quad
S_q\notin\mathrm{span}_{\overline{\mathbb Q}}
\lbrace 1,\zeta(2),\zeta(3),\ldots\rbrace.
$$

This rules out the proposed rational representation for every $q\ge3$. It also proves that each such $S_q$ is transcendental, since an algebraic value would be an algebraic multiple of $1$.

**Plan of the proof.** [Finite differences](#the-finite-difference-reduction) isolate one Euler sum in $q!S_q$ and bound the weights of all remaining terms. [Two independence theorems](#the-independence-argument) then show that the Euler sum cannot cancel in a proposed linear relation. We [derive Euler's identity and evaluate the two small cases](#eulers-identity-and-the-small-cases) using finite sums. The final sections [check a second derivation](#checks-on-the-partial-fraction-argument) and [relate the proof to Lean](#lean-verification).

## The finite-difference reduction

We use the increasing-index convention for multiple zeta values. For positive exponents $s_1,\ldots,s_t$ with $s_t\ge2$, set

$$
\zeta(s_1,\ldots,s_t)
=\sum_{1\le m_1\lt\cdots\lt m_t}
\frac{1}{m_1^{s_1}\cdots m_t^{s_t}}.
$$

The **weight** is $s_1+\cdots+s_t$. Write $\mathcal Z_v$ for the rational span of all such values of weight $v$, with $\mathcal Z_0=\mathbb Q$ from the empty word and $\mathcal Z_1=0$. In this section a bound on weight means membership in a sum of these spaces. We do not yet need the sum to be direct.

As in [Reduction.lean](lean/Reduction.lean) and [Series.lean](lean/Series.lean), index sequences by $n\ge0$ and perform all operations pointwise. For $j\ge0$, set

$$
p_j(n)=\frac{1}{n+j+1},\qquad h_j(n)=H_{n+j}.
$$

The two identities we use are

$$
h_{i+1}=h_i+p_i,\qquad p_i-p_j=(j-i)p_i p_j.
$$

### 1. Sums of the remainder terms

For a nonnegative integer $b$, let $L_b$ be the rational vector space spanned by the following sequences.

1. $p_0^{r+2}h_0^d$ with $r,d\ge0$ and $r+d+2\le b$.
2. $p_jh_j^a h_{j+1}^c-p_0h_0^a h_1^c$ with $j,a,c\ge0$, with no bound on the degrees.

The first type sums to an element of $\mathcal Z_{r+d+2}$. Expand $H_n^d$ as a sum over $d$ indices between $1$ and $n$. Group terms by the ordering of the indices, adding the exponents of equal indices. The final index $n+1$ is strictly larger than all the others and carries exponent $r+2\ge2$. Thus each group yields a convergent multiple zeta value of the stated weight. For $d=0$ the sum is simply $\zeta(r+2)$.

The second type is $f(n+j)-f(n)$, where $f(n)=p_0(n)h_0(n)^a h_1(n)^c$ tends to zero. Taking finite sums first gives

$$
\begin{aligned}
\sum_{n=0}^{N-1}\big(f(n+j)-f(n)\big)
&=\sum_{i=0}^{j-1} f(N+i)-\sum_{i=0}^{j-1}f(i)\\
&\longrightarrow -\sum_{i=0}^{j-1}f(i)\in\mathbb Q.
\end{aligned}
$$

Each endpoint value is rational. The two series of translates can diverge individually, so it matters that we sum their difference. Consequently every sequence in $L_b$ has convergent partial sums with limit in $\sum_{v=0}^{b}\mathcal Z_v$. Also $L_b\subseteq L_{b+1}$ directly from the definition.

### 2. A product with one denominator

Let $W=h_{i_1}\cdots h_{i_d}$, allowing repeated indices and the empty product. Fix $j$ and let $a$ count the factors whose indices satisfy $i_t\le j$. We claim that

$$
p_jW-p_0h_0^a h_1^{d-a}\in L_d. \qquad\text{(A)}
$$

We induct on $d$. The case $d=0$ is a generator of the second type. Suppose (A) holds for every product of length $d$. Expanding $h_1=h_0+p_0$ gives

$$
p_jW-p_0h_0^d\in L_{d+1}.
$$

Indeed, each extra term from the expansion is a multiple of $p_0^{\ell+1}h_0^{d-\ell}$ for some $1\le\ell\le d$. It is a generator of the first type with weight $d+1$. Subtract the last inclusion for indices $j$ and $t$. When $j\ne t$, divide by $t-j$ and use the identity for $p_j-p_t$ to get

$$
p_jp_t W\in L_{d+1}. \qquad\text{(B)}
$$

Now take a product of length $d+1$ multiplied by $p_j$. Replace each $h_i$ in turn by $h_j$ if $i\le j$ and by $h_{j+1}$ if $i\gt j$. The first replacement uses $h_j-h_i=\sum_{t=i}^{j-1}p_t$. The second uses $h_i-h_{j+1}=\sum_{t=j+1}^{i-1}p_t$. Both sums avoid $t=j$. After multiplication by $p_j$ and the other $d$ factors, (B) places each change in $L_{d+1}$. A generator of the second type now shifts $p_jh_j^a h_{j+1}^{d+1-a}$ back to index zero. This proves (A) for length $d+1$.

### 3. Consecutive denominators

Fix $N$ and put $W_N=h_1\cdots h_N$ and $B_{a,k}=p_a\cdots p_{a+k}$. For $a,k\ge0$ with $a+k\le N$ we have

$$
k!\cdot B_{a,k} W_N-p_0^{k+1}h_0^a h_1^{N-a-k}\in L_N.
\qquad\text{(C)}
$$

For $k=0$ this is (A), since precisely $a$ indices among $1,\ldots,N$ are at most $a$. For the induction step assume $a+k+1\le N$. Factoring out the common terms and applying the identity for $p_a-p_{a+k+1}$ gives

$$
(k+1)B_{a,k+1}=B_{a,k}-B_{a+1,k}.
$$

Subtract the two instances of (C) at order $k$ starting at $a$ and $a+1$. The difference of the second terms is

$$
p_0^{k+1}h_0^a h_1^{N-a-k-1}(h_1-h_0)
=p_0^{k+2}h_0^a h_1^{N-a-k-1}.
$$

This gives (C) at order $k+1$ with the same bound $N$. Set $N=q+1$, $a=0$ and $k=q$. Then $B_{0,q}W_{q+1}$ is the summand of $S_q$ with starting index $n+1$, and the second term is $H_{n+1}/(n+1)^{q+1}$. Summing and writing $m=n+1$ proves the reduction

$$
\boxed{q!\cdot S_q=\sum_{m=1}^{\infty}\frac{H_m}{m^{q+1}}+R_q},
\qquad R_q\in\sum_{v=0}^{q+1}\mathcal Z_v.
$$

This is the content of [`leading`](lean/Reduction.lean#L279) followed by [`reduction`](lean/Extension.lean#L12-L20), where `reduction k` corresponds to $q=k+1$. No independence result enters this calculation.

## The independence argument

The next two steps use results from OpenAI, [*Algebraic independence of odd zeta values*, Section 1](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/paper.pdf). See also the [scope of the upstream formalization](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md#scope).

- **Hoffman basis.** The multiple zeta values whose indices are words in $2$ and $3$ span each $\mathcal Z_v$ over $\mathbb Q$ when restricted to words of weight $v$. The entire family of these values, including the empty word of value $1$, is linearly independent over $\overline{\mathbb Q}$. Hence the spaces spanned by the different weights over $\overline{\mathbb Q}$ form a direct sum. On that sum we can project onto any one weight by retaining precisely the corresponding Hoffman words.
- **Algebraic independence.** The numbers $\pi,\zeta(3),\zeta(5),\ldots$ are algebraically independent over $\overline{\mathbb Q}$. A polynomial with algebraic coefficients that vanishes at these numbers must therefore be the zero polynomial.

The first result separates the Euler sum from the remainder. The second distinguishes this Euler sum from an ordinary zeta value of the same weight.

### 4. The component of highest weight

For each integer $w\ge3$ write

$$
U_w=\sum_{m=1}^{\infty}\frac{H_m}{m^{w-1}}
=\zeta(1,w-1)+\zeta(w).
$$

The second equality follows from $H_m=H_{m-1}+1/m$ with the increasing-index convention. Thus $U_w\in\mathcal Z_w$.

Now fix $q\ge3$ and set $w=q+2\ge5$. Projecting the reduction onto weight $w$ annihilates $R_q$ and leaves $U_w$ on the right. If $S_q$ were a finite linear combination of $1$ and ordinary zeta values with algebraic coefficients, this projection would force $U_w$ to be an algebraic multiple of $\zeta(w)$.

[Euler's identity, equation (3) in the Chen–Nguyen preprint](https://arxiv.org/pdf/2507.19502#page=1), gives

$$
2U_w=(w+1)\zeta(w)-\sum_{r=2}^{w-2}\zeta(r)\zeta(w-r).
$$

We [prove the identity below](#eulers-identity-and-the-small-cases). If $U_w=c\zeta(w)$ with $c\in\overline{\mathbb Q}$, the convolution on the right would equal $(w+1-2c)\zeta(w)$. Replace every even zeta value by $\zeta(2i)=c_i\pi^{2i}$, where $c_i$ is a positive rational number. The asserted equality would give a polynomial identity in a variable for $\pi$ and one variable for each odd zeta value involved, by algebraic independence.

- **Odd $w$.** Set the variable for $\zeta(w)$ to zero and all other variables to one. All terms of the convolution are nonnegative. The term with $r=2$ is strictly positive since $w-2$ is odd and at least $3$.
- **Even $w$.** Set the variable for $\pi$ to zero and all odd zeta variables to one. Again every term is nonnegative. The term with $r=3$ equals one since $w-3$ is odd and at least $3$. This includes $w=6$, when the term is a square.

In both cases the proposed multiple of $\zeta(w)$ vanishes while the convolution is positive. The substitutions are evaluations of a formal polynomial identity. The actual values of the zeta function stay fixed. We conclude that $U_w$ cannot be an algebraic multiple of $\zeta(w)$.

### 5. A relation involving several series

Suppose that for finite sets $I\subseteq\lbrace 2,3,\ldots\rbrace$ and $J\subseteq\lbrace 3,4,\ldots\rbrace$ there is a relation over $\overline{\mathbb Q}$ of the form

$$
a_0+\sum_{k\in I}a_k\zeta(k)+\sum_{j\in J}b_j S_j=0.
$$

If any $b_j$ is nonzero, take the largest such index $q$. Project onto weight $w=q+2$. For $3\le j\lt q$ all the components of $S_j$ have weight at most $j+2\lt w$. Among the ordinary zeta values only $\zeta(w)$ can survive, even if $I$ contains larger indices. With $a_w=0$ when $w\notin I$, we obtain

$$
a_w\zeta(w)+\frac{b_q}{q!}U_w=0.
$$

Since $b_q\ne0$, this contradicts Step 4. Thus all $b_j$ vanish. The remaining terms $1$ and $\zeta(k)$ are nonzero and have distinct weights, so every other coefficient vanishes as well. This proves Theorem 2 and the negative direction of Theorem 1.

[Family.lean](lean/Family.lean) assigns the constant position $0$, the value $\zeta(w)$ position $2w$, and the sum $S_q$ position $2(q+2)+1$. Taking the largest position with nonzero coefficient covers both cases in a single argument.

## Euler's identity and the small cases

We now prove the identity used in Step 4 and the two evaluations needed for the converse in Theorem 1. This section is independent of the upstream theorems.

### A finite form of Euler's identity

Write $Z_N(s)=\sum_{m=1}^N m^{-s}$ and $A_N(w)=\sum_{m=1}^N H_{m-1}/m^{w-1}$. For integers $w\ge3$ and $N\ge1$, [Euler.lean](lean/Euler.lean) proves the finite identity

$$
\begin{aligned}
\sum_{r=2}^{w-2}Z_N(r)Z_N(w-r)
&=(w-1)Z_N(w)-2A_N(w)-2E_N(w),\\
E_N(w)&=\sum_{m=1}^N\frac{H_N-H_{N-m}}{m^{w-1}}.
\end{aligned}
$$

To see this, expand the products and split the square $1\le m,n\le N$ into the diagonal and two triangles. The diagonal contributes $(w-3)Z_N(w)$. The two triangles have equal sums by the symmetry $r\mapsto w-r$. For $n\gt m$ a finite geometric sum gives

$$
\begin{aligned}
\sum_{r=2}^{w-2}\frac{1}{n^r m^{w-r}}
&=\frac{1}{m^{w-1}}\left(\frac{1}{n-m}-\frac{1}{n}\right)\\
&\quad-\frac{1}{n^{w-1}}\left(\frac{1}{n-m}+\frac{1}{m}\right).
\end{aligned}
$$

For the first term, sum over $n=m+1,\ldots,N$. The parentheses sum to $H_m-(H_N-H_{N-m})$. For the second, sum over $m=1,\ldots,n-1$. The parentheses sum to $2H_{n-1}$. Thus one triangle contributes

$$
A_N(w)+Z_N(w)-E_N(w)-2A_N(w)
=Z_N(w)-A_N(w)-E_N(w).
$$

Doubling this expression and adding the diagonal proves the claimed identity. Since $H_N-H_{N-m}\le m/(N+1-m)$ and $w\ge3$,

$$
0\le E_N(w)\le\sum_{m=1}^N\frac{1}{m(N+1-m)}
=\frac{2H_N}{N+1}\longrightarrow0.
$$

Let $A_\infty(w)$ denote the limit of $A_N(w)$. Passing to the limit and using $U_w=A_\infty(w)+\zeta(w)$ gives precisely Euler's identity in Step 4. For $w=3$ the convolution is empty, so $A_\infty(3)=\zeta(3)$.

### The weight-four sum

Following [LowWeights.lean](lean/LowWeights.lean), compare the square $Z_N(2)^2$ with its triangular truncation

$$
T_N=\sum_{a=1}^{N-1}\sum_{b=1}^{N-a}\frac{1}{a^2b^2}.
$$

For each pair we have

$$
\frac{1}{a^2b^2}
=\frac{a^{-2}+b^{-2}}{(a+b)^2}
+\frac{2(a^{-1}+b^{-1})}{(a+b)^3}.
$$

Grouping by $m=a+b$ gives $T_N=2\sum_{m=1}^N Z_{m-1}(2)/m^2+4A_N(4)$, with $Z_0(2)=0$. Splitting the square along its diagonal gives the same first term plus $Z_N(4)$. The omitted pairs satisfy $1\le a,b\le N$ and $b\gt N-a$. On these pairs, $b^{-2}\le b^{-1}$ bounds the omitted sum by $\sum_{a=1}^N(H_N-H_{N-a})/a^2=E_N(3)$. Hence

$$
0\le Z_N(2)^2-T_N=Z_N(4)-4A_N(4)\le E_N(3).
$$

Taking limits yields $A_\infty(4)=\zeta(4)/4$.

### Two and three factors

For completeness, here are the two telescoping identities from [Small.lean](lean/Small.lean). Continue to use zero-based indexing and put

$$
F_q(n)=\prod_{i=0}^{q}\big(p_i(n)h_{i+1}(n)\big),\qquad
M_{r,d}(n)=\frac{H_n^d}{(n+1)^{r+2}}.
$$

Thus $S_q=\sum_{n\ge0} F_q(n)$. Write $\Delta b(n)=b(n+1)-b(n)$. In the next formulas suppress $n$ and let $p=p_0(n)$, $t=p_1(n)$ and $u_a=pH_n^a$. Define

$$
\begin{aligned}
b_1(n)={}&-u_2-u_1-pu_1,\\
b_2(n)={}&(2u_3-u_2-3u_1)(1-t)\\
&+(2u_2-2u_1)(1-t)t\\
&-2u_3+u_2+5u_1\\
&-(6u_2+2u_1)p-4u_1p^2.
\end{aligned}
$$

Then the pointwise identities are

$$
\begin{aligned}
F_1&=M_{0,1}+M_{1,0}+M_{0,0}+\Delta b_1,\\
4F_2&=2M_{1,1}+2M_{0,1}+2M_{2,0}\\
&\quad+3M_{1,0}-2M_{0,0}+\Delta b_2.
\end{aligned}
$$

One can check both by substituting $H_{n+1}=H_n+p$, $H_{n+2}=H_n+p+t$ and $H_{n+3}=H_n+p+t+p_2(n)$, then clearing denominators. Under the shift $n\mapsto n+1$, the pair $(p,t)$ becomes $(t,p_2(n))$, with $t=p/(1+p)$ and $p_2(n)=p/(1+2p)$.

Both $b_1(0)$ and $b_2(0)$ vanish. Since $H_n^a/(n+1)\to0$ for fixed $a$, both sequences tend to zero. Each difference therefore sums to zero. Summing the other terms gives

$$
\begin{aligned}
S_1&=A_\infty(3)+\zeta(3)+\zeta(2),\\
4S_2&=2A_\infty(4)+2A_\infty(3)+2\zeta(4)\\
&\quad+3\zeta(3)-2\zeta(2).
\end{aligned}
$$

Substituting the evaluations just proved yields

$$
\begin{aligned}
S_1&=\zeta(2)+2\zeta(3),\\
S_2&=-\frac12\zeta(2)+\frac54\zeta(3)+\frac58\zeta(4).
\end{aligned}
$$

These are the two required rational representations. This completes the proof of Theorem 1.

## Checks on the partial-fraction argument

The [Chinese review](Furdui-review.md) also examines an earlier partial-fraction argument for the reduction in this project. We record the checks here because shifting a pole past a harmonic number introduces a correction term. The finite-difference proof above avoids the need to handle individual simple poles.

To fix notation for this section only, use positive indices, put $y_n=H_{n-1}$, and consider the rational function

$$
D(x,y)=\prod_{i=0}^q\frac{y+\sum_{t=0}^i (x+t)^{-1}}{x+i}.
$$

The original summand is $D(n,y_n)$. Keep $y$ as an independent variable when comparing coefficients. To shift a pole with $j\ge1$ one step, let $g(n)=y_n^d/(n+j-1)^s$ with $s\ge1$. Since $y_{n+1}=y_n+1/n$,

$$
\begin{aligned}
\frac{y_n^d}{(n+j)^s}-\frac{y_n^d}{(n+j-1)^s}
&=\Delta g(n)\\
&\quad-\frac{(y_n+1/n)^d-y_n^d}{(n+j)^s}.
\end{aligned}
$$

| Point to check | Justification |
| --- | --- |
| Convergence of the original series | The logarithmic estimate at the start of the proof is summable for every fixed $q\ge1$. |
| Sign of the principal part | At $x=-j$, the other denominator factors multiply to $(-1)^j j!(q-j)!$. Exactly $j$ numerators are regular there and the remaining $q+1-j$ contain the pole. |
| Direction of the shift | With $\Delta g(n)=g(n+1)-g(n)$, the correction in the displayed identity has a minus sign. |
| Strict decrease in the bound | After the binomial expansion the new denominators are $n^\ell(n+j)^s$ for $1\le\ell\le d$. The poles are distinct since $j\ge1$. Partial fractions give a largest pole order of at most $\max(\ell,s)$, and $d-\ell+\max(\ell,s)\lt d+s$. |
| Simple poles and divergent series | For fixed formal $y$, both $D(x,y)$ and the differences formed using the shift $(x,y)\mapsto(x+1,y+1/x)$ are $O(x^{-2})$ as $x\to\infty$. Thus the combined coefficient of $1/x$ must vanish as a polynomial in $y$. Substituting $H_{n-1}$ before this coefficient comparison would leave a gap. |
| Boundary contributions | For these shifts the upper endpoint is $O((1+\log n)^d/n)$ and tends to zero. The lower endpoint is rational and belongs to weight zero even when it is nonzero. |
| Cancellation across weights | Algebraic independence of $\pi$ and the odd zeta values alone does not justify discarding the lower weights. Step 4 uses the direct sum supplied by the Hoffman basis. |
| Multiplicity at even weight | For $q=4$ and $w=6$, the term $\zeta(3)^2$ occurs once in the convolution. Its coefficient in $S_4$ from the Euler sum is $-1/(2\cdot4!)=-1/48$. The substitutions in Step 4 avoid any need to count the terms in pairs. |
| Several series in one relation | Select the largest $q$ among the series with nonzero coefficients. The projection also kills any ordinary zeta values at integers larger than $q+2$. |

## Lean verification

### The end-to-end theorems

[EndToEnd.lean](lean/EndToEnd.lean) supplies the upstream proofs to the local theorems. The following names belong to the namespace `HarmonicReduction.EndToEnd`.

| Theorem | Statement |
| --- | --- |
| `furdui` | For every $q\ge1$ the requested rational representation holds exactly when $q=1$ or $q=2$. |
| `outside` | For $q\ge3$ the series converges and its sum lies outside the rational span of $1$ and all ordinary zeta values at integers at least $2$. |
| `joint_alg` | There is a real sequence $x_i=S_{i+3}$ for $i\ge0$ such that $1$, all $\zeta(i+2)$ and all $x_i$ are jointly linearly independent over $\overline{\mathbb Q}$. |
| `joint_rat` | The same indexed family is linearly independent over $\mathbb Q$. |

The existential quantifier records convergence. The partial sums determine each $x_i$ uniquely. The [index type](lean/Family.lean#L11-L19) gives distinct tags to the constant, ordinary zeta values and product series. This keeps each index in the statement even if two values were to coincide, so equality of two entries would itself contradict independence.

### Statements using mathlib definitions

[Statements.lean](lean/Statements.lean) defines `S q` as the infinite sum built from mathlib's `harmonic`. Term `n` starts at $H_{n+1}/(n+1)$ and contains $q+1$ factors. The five theorems below are in `HarmonicReduction.Statements`.

- [`hasSum`](lean/Statements.lean#L39) uses nonnegativity to turn convergence of the partial sums into a `HasSum` statement.
- [`classification`](lean/Statements.lean#L47) writes span membership as a finite sum with $q+1$ rational coefficients. It uses the real parts of `riemannZeta` at integers $k\ge2$. These values have zero imaginary part by [`ZetaBridge.zeta_eq`](lean/ZetaBridge.lean).
- [`joint`](lean/Statements.lean#L79) replaces the existentially specified $x_i$ by $S_{i+3}$.
- [`outside_alg`](lean/Statements.lean#L92) deduces nonmembership in the span of $1$ and all ordinary zeta values over the algebraic numbers.
- [`transcendental`](lean/Statements.lean#L104) uses the fact that an algebraic $S_q$ would already have the forbidden representation $S_q=S_q\cdot1$ in $\mathbb C$.

### How the upstream results enter

The three theorems in [OpenAI's Lean source](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/HoffmanBasis.lean) come from the [proof export archived at MIT](https://math.mit.edu/~drew/leopoldt/#HoffmanBasis). The replay procedure first verified the [SHA-256 digests](THIRD_PARTY.md#upstream-proof). The Lean 4.34.1 kernel then checked the 20,661 declarations added to the local mathlib environment. When merging modules, the [replay tool](lean/replay/Replay.lean) prefixes new private names and their references consistently and keeps the public theorem names.

1. [ZetaBridge.lean](lean/ZetaBridge.lean) identifies the complex image of the local series `Z i` with $\zeta(i+2)$. The proof uses mathlib's Bernoulli number formula and positivity of the series to obtain the positive rational coefficients at even arguments. The theorem `algebraicIndependent_pi_oddZeta` supplies algebraic independence.
2. [TupleSum.lean](lean/TupleSum.lean) separates a strictly increasing tuple into its largest entry and a shorter tuple bounded by that entry. The bijection and summability of the nonnegative terms justify regrouping. This matches the nested sums with the [upstream definition of a multiple zeta value](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/MixedTate/Hoffman/Defs.lean), including the weight and the condition on the last exponent.
3. [BasisBridge.lean](lean/BasisBridge.lean) uses `hoffman_basis_rat` for joint independence of the Hoffman words and spanning in each weight. Taking real parts transfers rational span membership from complex to real values. The proof also identifies the value of the empty word with $1$.
4. [Family.lean](lean/Family.lean) works over a general coefficient field $K$ inside an ambient field $V$. For `joint_alg` the specialization is $K=\overline{\mathbb Q}$ and $V=\mathbb C$. After embedding the real numbers in $\mathbb C$, the required independence statements come from `hoffman_basis_alg` and `algebraicIndependent_pi_oddZeta`.

The [reduction](lean/Extension.lean#L12-L20), [Euler identity](lean/Euler.lean) and [small Euler sums](lean/LowWeights.lean) use no upstream independence input. The [classification](lean/Hoffman.lean) and [family theorem](lean/Family.lean) are also available separately with explicit hypotheses. The four theorems in `EndToEnd.lean` require no such parameters from the caller.

### Scope of the recorded checks

The [PowerShell log](lean/end-to-end.txt) records the replay of 17 modules through `EndToEnd.lean`. The [full log](verification.txt) includes `Statements.lean` and the replay of 18 modules. The axiom reports for the three upstream theorems, the four end-to-end theorems and the five mathlib statements list only `propext`, `Classical.choice` and `Quot.sound`.

The checks used the pinned Lean standard library and compiled mathlib dependencies. They replayed the published proof terms without rebuilding the full OpenAI repository. The kernel checks the formal statements and their proofs. Questions of mathematical priority require separate historical evidence. See the [English reproduction guide](README.en.md#reproduce-the-full-check), [module guide in Chinese](lean/README.md) and [third-party sources](THIRD_PARTY.md).
