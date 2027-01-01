---
title: "Universal occupancy laws for random Latin walks without replacement"
date: "January 2027"
geometry: margin=1in
fontsize: 11pt
mainfont: DejaVu Serif
mathfont: DejaVu Math TeX Gyre
monofont: DejaVu Sans Mono
colorlinks: true
linkcolor: blue
urlcolor: blue
---

## Abstract

We consider an arbitrary predetermined sequence of Latin squares on a common set of $n$ states and $n$ colors. Starting at any fixed state, use each color exactly once in a uniformly random order. We prove that the empirical distribution of local visit counts converges uniformly over time to the Poisson occupancy law with the corresponding time parameter. The normalized range converges uniformly in time in mean square to $1-e^{-m/n}$, extending the expectation-level finite abelian group result to arbitrary finite groups. At full time the maximum local visit count is asymptotic in probability to $\log n/\log\log n$. For any fixed number of deterministic time bins, including interleaved and empty bins, the empirical distribution of site-count vectors converges to the product Poisson law with actual bin proportions as means. All three principal conclusions are uniform over the deterministic schedules. The arguments depend on row and column bijectivity rather than associativity or commutativity. The exact principal finite-sum contracts are machine-checked in Lean 4 with Mathlib.

## 1. Model and statement

For each positive integer $n$, let $\mathcal S$ and $\mathcal C$ be finite sets of $n$ states and $n$ colors. Let $F_t:\mathcal S\times\mathcal C\to\mathcal S$, $1\le t\le n$, be any predetermined family of Latin squares: $F_t(s,\cdot)$ and $F_t(\cdot,c)$ are bijective for every $s,c$. The tables may vary with both $n$ and $t$ but must be fixed before sampling the color ordering.

Start from any predetermined $s_0$. Sample a uniform permutation $(c_1,\ldots,c_n)$ of all colors and put $s_t=F_t(s_{t-1},c_t)$. Count only positive times; $s_0$ is not visited unless the walk returns to it. Let

$$
L_m(v)=\sum_{t=1}^m\mathbf 1_{\{s_t=v\}},\qquad
H_m(j)=\frac1n|\{v\in\mathcal S:L_m(v)=j\}|,\qquad
N_m=n(1-H_m(0)).
$$

Here $H_m$ is the empirical probability law on $\mathbb Z_{\ge0}$ and $N_m$ is the range size. For probability laws use $d_{\rm TV}(P,Q)=\sup_A|P(A)-Q(A)|$.

**Theorem 1 (uniform occupancy law; Lean checked).** Uniformly over all such tables and starting states as $n\to\infty$,

$$
\mathbb E\left[\max_{0\le m\le n}
d_{\rm TV}\bigl(H_m,\operatorname{Pois}(m/n)\bigr)\right]\longrightarrow0.
$$

In particular this maximum tends to zero in probability. Also

$$
\max_{0\le m\le n}\left|\frac{N_m}{n}-(1-e^{-m/n})\right|
\longrightarrow0\quad\text{in }L^2.
$$

**Auxiliary site limit (paper argument).** For every fixed $0<\alpha<1$, every fixed integer $b\ge1$, and $m=\lfloor\alpha n\rfloor$, the visit counts at any $b$ distinct prescribed states converge jointly to independent Poisson variables of mean $\alpha$, uniformly over choices of these states, tables and starting states.

**Corollary (finite groups; Lean checked).** Set $F_t(s,c)=sc$ in any finite group of order $n$, with $s_0=e$. Then $N_n/n\to1-e^{-1}$ in $L^2$, without a commutativity assumption.

The auxiliary site limit is deliberately restricted to $\alpha<1$. In an abelian group the final prefix sum is deterministic, so a prescribed target depending on the group can be visited with probability one at time $n$. This is not a contradiction to the empirical theorem.

## 2. A four-color bridge via elementary variance

Fix a starting time, a start $u$ and a target $v$. Consider the set of ordered triples of colors that send $u$ to $v$ under the corresponding three consecutive transitions. Any two of the three colors determine the remaining color uniquely. Indeed, the known transitions preceding the missing color fix a state, the known later transitions can be inverted as state permutations, and the missing color is determined by row bijectivity. Consequently there are exactly $n^2$ valid triples, and for each color fixed in any one position there are exactly $n$ valid triples. At most $3n$ valid triples have a repeated color: for each possible equality of two positions, choosing their common color determines the remaining one.

Let $A$ be a uniform $M$-subset of $\mathcal C$, where $M\ge\delta n$ for some fixed $\delta>0$. Write $T_{u,v}(A)$ for the number of valid ordered triples with all colors in $A$. For distinct-color triples the inclusion probability is $(M)_3/(n)_3$, and the repeated-color triples contribute at most $3n$. Here $(a)_k=a(a-1)\cdots(a-k+1)$. Thus

$$
\mathbb E T_{u,v}(A)=M^3/n+O(n)
\tag{1}
$$

uniformly in the tables, time and endpoints.

**Variance by negative correlation.** If two disjoint prescribed color sets $U,V$ have sizes $a,b$, respectively, the indicators of $U\subseteq A$ and $V\subseteq A$ have nonpositive covariance. If the joint inclusion is impossible this is immediate. Otherwise,

$$
\Pr(V\subseteq A\mid U\subseteq A)=\prod_{\ell=0}^{b-1}
\frac{M-a-\ell}{n-a-\ell}\le
\prod_{\ell=0}^{b-1}\frac{M-\ell}{n-\ell}
=\Pr(V\subseteq A).
$$

Each inequality follows by cross-multiplication from $a(n-M)\ge0$. Apply this to the supports of any two valid triples defining $T_{u,v}$. A given triple shares a color with at most $9n$ valid triples: it has at most three distinct colors and a given color occurs in at most $3n$ valid triples, as established above. Expand the variance as the sum of covariances over ordered pairs of triples. Disjoint supports contribute nonpositively and each overlapping pair contributes at most 1. Since there are $n^2$ valid triples,

$$
\operatorname{Var}(T_{u,v})\le9n^3.
\tag{2}
$$

Let $q_{u,v}(A)=T_{u,v}(A)/M^3$, the three-step bridge probability when all colors are iid uniform draws from $A$. By (1), (2) and Cauchy–Schwarz,

$$
\mathbb E\left|q_{u,v}(A)-\frac1n\right|=O_\delta(n^{-3/2})
\tag{3}
$$

for every fixed $u,v$.

The estimate (3) alone would not justify a bound for an initial state chosen depending on the exposed colors, or on $A$. Rather than taking a union bound over all starts, use one extra hidden color. Consider four consecutive transitions with prescribed target $v$, and write $p_{s,v}(A)$ for their joint success probability under iid uniform colors from $A$, starting from any $s$ (which may depend on all the exposed data). The first transition maps the $M$ allowed colors bijectively to $M$ distinct states $F(s,A)$. Apply (3) to the final three transitions:

$$
\left|p_{s,v}(A)-\frac1n\right|
\le \frac1M\sum_{x\in F(s,A)}\left|q_{x,v}(A)-\frac1n\right|
\le\frac1M\sum_{x\in\mathcal S}\left|q_{x,v}(A)-\frac1n\right|.
$$

The final bound is independent of the possibly data-dependent start. Taking expectation and using (3) gives

$$
\mathbb E\left|p_{s,v}(A)-\frac1n\right|=O_\delta(n^{-3/2}).
\tag{4}
$$

Pointwise, $0\le p_{s,v}(A)\le1/M$, since after choosing the first three colors the final color that hits $v$ is unique. No bounded-differences concentration theorem or good-reservoir union bound is needed.

The distinction from the earlier three-hidden-slot proof is that (4) controls an average bridge error, not a simultaneously good reservoir. Three slots remain useful for the triple count itself. Two slots cannot satisfy a uniform bridge law: in an elementary abelian 2-group a return to the initial point after two steps requires equal colors.

## 3. Joint hits at a fixed collection of times

Fix $0<\alpha<1$, let $m=\lfloor\alpha n\rfloor$, and fix $r\ge1$. Put $t_0=0$ and choose times $1\le t_1<\cdots<t_r\le m$ and any specified target word $v_1,\ldots,v_r\in\mathcal S$. We prove, uniformly in targets and tables, the estimates

$$
\Pr(s_{t_i}=v_i\text{ for every }i)=
\begin{cases}
n^{-r}(1+O_{\alpha,r}(n^{-1/2})),&t_i-t_{i-1}\ge4\ \forall i,\\
O_{\alpha,r}(n^{-r}),&\text{all time tuples}.
\end{cases}
\tag{5}
$$

### 3.1 Long intervals

Suppose every gap is at least four. Hide the last four color slots of each observation interval $(t_{i-1},t_i]$, and also hide the entire suffix $(t_r,n]$; expose all other slots. The remaining set $A$ is a uniform subset of size $M=n-t_r+4r\ge(1-\alpha)n$. Conditional on the exposure, the $4r$ hidden colors in the observed intervals form a uniform ordered sample without replacement from $A$.

First replace these hidden draws by iid uniform colors in $A$. Set $v_0=s_0$. For each interval, the prescribed starting state is $v_{i-1}$, and the exposed colors up until its last four slots take that state to a known endpoint $u_i$ (which may be correlated with the reservoir). Under the joint hit event the last four colors must take $u_i$ to $v_i$. These $r$ tests are on disjoint hidden blocks and are independent in the iid experiment, conditional on the exposure. The event that all tests succeed is exactly the event that the original walk hits all specified targets: success implies the correct starts successively, and actual joint hits imply each test.

Let $p_i=p_{u_i,v_i}(A)$. All $p_i$ are in $[0,1/M]$, and (4) gives $\mathbb E|p_i-1/n|=O_\alpha(n^{-3/2})$. By the telescoping product identity,

$$
\left|\prod_{i=1}^r p_i-n^{-r}\right|\le M^{-(r-1)}
\sum_{i=1}^r|p_i-1/n|.
$$

Taking expectation over the exposure, the unconditional joint iid success probability is $n^{-r}+O_{\alpha,r}(n^{-r-1/2})$.

Now condition on the event $J$ that the $4r$ sampled colors are distinct. This conditioning restores exactly the law of the without-replacement hidden colors. Its conditional probability $(M)_{4r}/M^{4r}=1-O_r(1/M)$ is a deterministic function of the exposed-set size. It would be insufficient merely to bound $\Pr(J^c)$, since the joint success event is itself rare. Instead, fix a pair of slots whose colors coincide. Each block of four still contains at least one slot outside this pair. Choose one pivot per block outside the pair and condition on all nonpivot colors. The duplicate event is then determined; each bridge success forces its independent pivot to one color (which may or may not lie in $A$). Thus

$$
\Pr(\text{all tests succeed and a specified pair coincide}\mid A,\text{exposure})
\le M^{-r-1}.
$$

Summing over at most $\binom{4r}{2}$ duplicate pairs gives $O_r(M^{-r-1})=O_{\alpha,r}(n^{-r-1})$. Dividing by the probability of $J$ preserves the $n^{-r}(1+O_{\alpha,r}(n^{-1/2}))$ estimate. Since $M$ is deterministic, the same denominator applies when averaging over exposures. This proves the long-gap part of (5).

### 3.2 Arbitrary intervals

For any time tuple of distinct positive times, hide just the last color of each interval and the suffix after $t_r$. The same one-pivot argument applies: the exposed prefix of each interval starts at its prescribed previous target, and one row of a Latin square fixes the last color uniquely. There are at least $(1-\alpha)n$ available colors. Thus joint success has probability $O_{\alpha,r}(n^{-r})$, as claimed. The number of $r$-tuples with any gap shorter than four is $O_r(n^{r-1})$, including the first gap from time 0.

## 4. Joint visit counts on a truncated interval

Fix $b$ distinct states $v_1,\ldots,v_b$. For nonnegative integers $a_1,\ldots,a_b$ with total $r$, expand

$$
\mathbb E\prod_{i=1}^b (L_m(v_i))_{a_i}.
$$

Terms with a time chosen for two different states are zero. The other terms consist of $(m)_r$ assignments of distinct times to the labeled slots, each corresponding to the ordered time tuple and prescribed target word in (5). The $O_r(n^{r-1})$ short-gap time tuples times at most $r!$ assignments contribute $O_{\alpha,r}(1/n)$, and all other terms have probability $n^{-r}(1+o(1))$ uniformly. Since $(m)_r/n^r\to\alpha^r$, the mixed factorial moments converge to $\alpha^r$, those of $b$ independent Poisson($\alpha$) variables.

For completeness, these moment estimates imply distributional convergence without an unproved moment-determinacy assumption. First-moment bounds give tightness of the nonnegative integer vectors, and higher factorial-moment bounds give uniform integrability of each fixed polynomial moment. Thus every subsequential limit has all the stated factorial moments. For nonnegative $z_i$, expand $\prod(1+z_i)^{X_i}$ as a sum of nonnegative terms. Monotone convergence and the moments give its expectation as $\exp(\alpha\sum z_i)$, the moment generating function in these coordinates of independent Poisson variables, determining the law. This proves the auxiliary site limit. Uniformity follows by applying the estimates to an arbitrary allegedly failing sequence of tables, starting states, and target tuples.

## 5. Empirical histogram, full length and the entire trajectory

Write $\pi_\alpha(j)=e^{-\alpha}\alpha^j/j!$. At each fixed $j$, the one-target and two-distinct-target limits from the auxiliary site limit give, uniformly,

$$
\mathbb EH_m(j)\to\pi_\alpha(j),\qquad
\mathbb E H_m(j)^2\to\pi_\alpha(j)^2.
$$

For the second formula, diagonal terms cost at most $1/n$; the distinct sites have asymptotically independent local counts. Thus $H_m(j)\to\pi_\alpha(j)$ in $L^2$. For any $J\ge0$, since the empirical mean is $m/n\le1$,

$$
\sum_{j>J}H_m(j)\le\frac1{J+1},
\qquad
\sum_{j>J}\pi_\alpha(j)\le\frac1{J+1}.
$$

The finite collection of $L^2$ convergences and these deterministic tail bounds imply $\mathbb E d_{\rm TV}(H_{\lfloor\alpha n\rfloor},\operatorname{Pois}(\alpha))\to0$ for every fixed $\alpha<1$.

Each additional step moves mass $1/n$ from a single histogram cell to its successor, so $d_{\rm TV}(H_m,H_{m'})\le|m-m'|/n$. Also $d_{\rm TV}(\operatorname{Pois}(a),\operatorname{Pois}(b))\le|a-b|$ by independent Poisson addition. On a fixed mesh of $[0,1]$ including 0 but ending just below 1, compare every time to its nearest preceding mesh point. The maximum error is bounded by the sum of the finitely many mesh errors plus twice the mesh spacing and $O(1/n)$. Their expectations tend to zero, and then the mesh spacing can be taken to zero. This proves Theorem 1, including the terminal boundary. The normalized range is $1-H_m(0)$, so its uniform error is bounded by the histogram TV maximum; the error is bounded by 1, which upgrades the convergence in expectation to $L^2$.

Notice that the terminal-boundary interpolation concerns the empirical histogram, not the visit law of an arbitrary fixed site.

## 6. Two further occupancy laws

The following two results concern the same full-permutation model defined in Section 1. In each case the empirical count includes the terminal visit, and every schedule is fixed before sampling the permutation.

**Theorem 2 (maximum load).** Let $M_n=\max_{v\in S} L_n(v)$ and $h_n=\log n/\log\log n$ (real natural logarithms, for sufficiently large $n$). Then for every $\varepsilon,\delta>0$ there exists $N>2$ such that for every $n\ge N$ and every deterministic Latin schedule and starting state,

$$
\Pr\left(\left|M_n/h_n-1\right|>\varepsilon\right)\le\delta.
$$

Thus $M_n/h_n\to1$ in probability, uniformly over the schedules. This asserts the sharp leading constant; it does not assert a second-order extreme-value distribution or convergence of the normalized maximum in $L^1$ or $L^2$.

**Theorem 3 (finite time-bin occupancy).** Fix an integer $d\ge1$. Partition the positive times into any deterministic bins $B_1,\ldots,B_d$, permitting empty and interleaved bins, and let $\lambda_i=|B_i|/n$. The partition may depend on $n$ and on the fixed schedule but is fixed before the random ordering. Put

$$
\begin{aligned}
X_v(i)&=\#\{t\in B_i:s_t=v\},\\
P_{n,B}(x)&=\frac1n\#\{v\in S:X_v=x\},\\
Q_{n,B}(x)&=\prod_{i=1}^d e^{-\lambda_i}\frac{\lambda_i^{x_i}}{x_i!}.
\end{aligned}
$$

For every $\varepsilon>0$ there exists $N>0$ depending only on $d$ and $\varepsilon$ such that for every $n\ge N$, every schedule, and every such partition,

$$
\mathbb E\left[\sum_{x\in\{0,\ldots,n\}^d}
\max\{P_{n,B}(x)-Q_{n,B}(x),0\}\right]\le\varepsilon.
$$

This is the **literal** Lean contract. It is mathematically equivalent to

$$
\mathbb E\left[d_{\rm TV}\left(P_{n,B},\bigotimes_i\operatorname{Pois}(\lambda_i)\right)\right]\le\varepsilon.
$$

Indeed, both laws are normalized, $P_{n,B}$ has support in the displayed finite box, and outside it $P_{n,B}-Q_{n,B}\le0$. The sum of positive excesses therefore equals the supremum of absolute event-probability differences, attained on $\{x:P_{n,B}(x)>Q_{n,B}(x)\}$. Unlike the base scalar histogram theorem, this vector event-supremum identity has not separately been exported as a Lean theorem. The checked conclusion uses the exact positive-excess expression, not an approximation that discards the Poisson tail.

The result concerns the **empirical** law over all sites, and compares against a moving product law even when the bin proportions have no limit. For interval partitions it describes the increments of a typical site's local counting process at any fixed finite set of times. It does not identify the full-time law of every prescribed site, establish a process-space Wasserstein theorem, or allow $d$ to grow with $n$.

Both results use canonical $\mathrm{Fin}\,n$ state/color sets in Lean. Relabeling arbitrary finite sets by independent bijections preserves all relevant counts and the full ordering law (as in the base manuscript). The exact stronger declarations use canonical labels; the corresponding separately named relabeled or finite-group stronger corollaries have not been exported. At the mathematical level, group multiplication with start identity is an immediate specialization, without commutativity.

## 7. Proof of Theorem 2: maximum load

### 7.1 The lower tail: enough heavily visited sites already by half time

Work first at $m=\lfloor n/2\rfloor$. The four-slot exposure argument of the base manuscript gives uniform quantitative moment bounds for the **actual** walk. For fixed sites and chosen moment orders, the proof counts distinct labeled time allocations and splits them by whether an initial or consecutive observation gap has length less than four. The remaining suffix has linear size. The four-slot bridge and the rare-event duplicate correction yield explicit errors as functions of $n$ and the *total* order; these are not merely limits for each fixed order.

For target $k>0$, define the nonnegative witness $Z=\sum_v\binom{L_m(v)}{k}$. The event $Z=0$ is exactly the absence of a site with at least $k$ visits at half time; the corresponding full-time absence is a subset. Put $p_k=2^{-k}/k!$, the $\operatorname{Pois}(1/2)$ binomial moment. The one-site witness mean is compared with $p_k$ and the distinct-site cross moment with $p_k^2$. The same-site diagonal is controlled by

$$
\binom{x}{k}^2\le 16^k\bigl(\binom{x}{k}+\binom{x}{2k}\bigr).
$$

The second-moment estimate bounds the failure probability using the squared deviation of $Z$ from $np_k$. In the formal proof the scalar errors for orders $k$ and $2k$ are explicitly controlled relative to $p_k$ and $p_k^2$. More precisely, write $E_n(R)=335R^2 4^R/\sqrt n$. Subject to $k\ge1$, $n>12+4(4\cdot2k)^2$ and the lower-order cutoff (implied by this one), and $E_n(2k)\le1$, the proved bound is

$$
\Pr(M_n<k)\le \frac{4(32k)^k}{n}+3E_n(2k).
$$

Here every constant is independent of the schedule, start and target sites. The cutoffs and the constants can be traced in `ExtremeLowerMoments`, `ExtremeLowerSecondMoment`, `ExtremeLowerFinite`, `ExtremeLowerFull` and `ExtremeLowerTwoTerms`.

Now set $c=\min(\varepsilon/4,1/8)>0$ and $k=\lfloor(1-2c)h_n\rfloor$. For sufficiently large $n$, $k\ge(1-\varepsilon)h_n$ and the cutoffs hold. Let $T=\log n$ and $y=\log T$. Since $k\le(1-2c)T/y$, eventually $k\log(32k)\le(1-c)T$, and $(2k)^2 4^{2k}\le\exp(T/4)$. Consequently

$$
\Pr(M_n<(1-\varepsilon)h_n)
\le 4e^{-cT}+1005e^{-T/4}\longrightarrow0.
$$

The proof makes these eventually valid inequalities explicit in the Lean declaration `lowerClaim` (module `ExtremeLowerLimit`). In particular, the growing $k$ is justified by the variable-order bound, not by an interchange of fixed-order limits.

### 7.2 The upper tail: split the endpoint and use two tilts

For a fixed target $v$, after exposing $k$ colors, the row bijection makes at most one of the $n-k$ remaining colors hit $v$ next. The weighted version of this fact is proved by swaps of the unexposed positions in the uniform full-ordering space. For $q\ge1$ and $m\le n$ it gives

$$
\mathbb E[q^{L_m(v)}]\le
\prod_{j=0}^{m-1}\left(1+\frac{q-1}{n-j}\right).
$$

This bound allows dependence of the next hit on the whole prefix; no independence assumption is used. Directly using it at $m=n$ would give a bound too weak for the desired leading constant.

Retain a short terminal reserve of $r$ colors. Reverse the last $r$ steps by inverting each column permutation and reversing time and the color ordering. The reverse-state start is the random forward terminal state. To avoid incorrectly conditioning on that start, bound the reverse contribution by a union over all $n^2$ deterministic start-target pairs and use the permutation reversal bijection. For a forward budget $b$ and reversed budget $\ell$, the exact endpoint correction gives the event containment

$$
\{M_n>b+\ell+1\}\subset
\{\exists v:L_{n-r}(v)>b\}\cup
\{\exists x,v:L^{\rm rev,x}_r(v)>\ell\}.
$$

The extra one handles the terminal visit; neither endpoint is silently dropped. Apply the generating function bound and exponential Markov inequality with $q$ and $u$, respectively. For $0<r<n$ and $q,u\ge1$,

$$
\Pr(M_n>b+\ell+1)\le
n\frac{\exp((q-1)\log(n/r))}{q^{b+1}}+
n^2\frac{\exp((u-1)r/(n-r))}{u^{\ell+1}}.
$$

The first harmonic sum is bounded by $\log(n/r)$, the reverse one by $r/(n-r)$. These finite bounds are verified in `ExtremeUpper`, `ExtremeUpperHazard`, and `ExtremeUpperEnvelope`.

Choose $c=\min(\varepsilon/8,1/8)>0$, $K=4/c$, $T=\log n$, $y=\log T$. Let

$$
q=e^{(1-c)y},\quad u=e^{Ky},\quad r=\lceil e^{T-Ky}\rceil,\quad
b=\lfloor(1+4c)h_n\rfloor,\quad \ell=\lfloor ch_n\rfloor.
$$

Eventually $Ky\le ce^{cy}$, $r\le n/2$, and $b+\ell+1\le(1+\varepsilon)h_n$. Substitution bounds the first exponential term by $e^{-cT}$, the second by $e^{4-2T}$. Thus the probability of $M_n>(1+\varepsilon)h_n$ tends to zero uniformly. This is the explicit choice in `ExtremeUpperLimit.upperClaim`. Finally `ExtremeMain.extremeClaim` uses the attained maximum, the positivity of $h_n$ beyond a common cutoff, and the union bound with failure budgets $\delta/2$ for the two tails. The proof establishes Theorem 2.

## 8. Proof of Theorem 3: finite time bins

### 8.1 Masked hit probabilities at a rational interior time

Fix rational $0<\alpha<1$, let $m=\lfloor\alpha n\rfloor$, and restrict all bins to times $1,\ldots,m$. Use *prefix* rates $\lambda'_j=|B_j\cap[1,m]|/n$; the denominator remains the full $n$. Fix distinct marked sites $v_i$, $i\in I$, and nonnegative integers $a_{ij}$, with total order $R=\sum_{i,j}a_{ij}$. A binomial-moment expansion labels $R$ required visits, each with its designated site and bin, and sums joint hits over injective allocations $e$ of those labels to positive times. Noninjective allocations are excluded by disjointness of sites and the deterministic partition. The exact identity is

$$
\mathbb E\prod_{i,j}\binom{X_{v_i}(j)}{a_{ij}}
=\frac{1}{\prod_{i,j}a_{ij}!}
\sum_{e:\,\mathrm{Fits}(B,e)}\Pr(\text{all labeled hits}).
$$

Here all $X$ refer to the prefix, and the deterministic mask $\mathrm{Fits}$ allows only assignments to the designated bins. The uniform hit estimates from the base proof imply the *summed* absolute error

$$
\sum_{e:\,\text{injective}}\left|\Pr(\text{all labeled hits})-n^{-R}\right|\to0
$$

at each fixed $R$, uniformly over targets and schedules. The short-gap part has $O_R(n^{R-1})$ allocations with bounded $n^R$-scaled probability; the separated part has uniform relative error tending to zero. Applying any deterministic mask cannot increase this bound. In particular no lower bound on the size of a bin is needed.

The count $U$ of unrestricted allocations fitting the bin labels is the product of their bin sizes, with multiplicity. The number of compatible injective allocations differs from $U$ by at most the number of noninjective allocations into the prefix. After division by $n^R$, the proved error bound is $R^2/n$. This gives the uniform mixed binomial-moment estimate with target

$$
\prod_{i,j}\frac{(\lambda'_j)^{a_{ij}}}{a_{ij}!},
$$

including the $R=0$ case. See `FiniteBins.binned_ordered_moment`, `FiniteBinsHitSum.uniform_hit_l1`, `FiniteBinsCounting.fitSet_rate_error`, and `FiniteBinsInterior.uniform_moment`.

### 8.2 Invert joint moments and concentrate empirical cells

To invert these moments the development avoids an unproved moment-determinacy principle. For nonnegative weights $w$ on a finite sample space, the count-$j$ indicator is a weighted absence event: take $W=w\binom Xj$ and $Y=\max(X-j,0)$. Then

$$
\mathbb E[W\,\mathbf1_{\{Y=0\}}]=\mathbb E[w\,\mathbf1_{\{X=j\}}],
\qquad
\binom{X}{j}\binom{X-j}{k}=\binom{j+k}{j}\binom{X}{j+k}.
$$

The finite Bonferroni bounds for the absence event, and the convergent exponential series, give the limiting weighted Poisson atom. Because the weights need not have total mass one, this one-dimensional inversion can be repeated over coordinates while leaving the other binomial factors nonnegative. `FiniteBinsAtoms.vector_atom_limit` proves the resulting arbitrary finite-vector atom law, allowing zero limiting means.

The varying rate vectors lie in the compact cube $[0,1]^d$. If uniformity about the actual rates failed for some fixed vector atom, a bad sequence of schedules, marked sites and bin assignments would have a subsequence with convergent rate vectors. The mixed moments and atom inversion imply the correct product Poisson atom on this subsequence. Continuity of the Poisson masses gives the same limit for the moving target and contradicts the fixed discrepancy. This is `FiniteBinsInterior.uniform_marked_atom`; it applies to arbitrary fixed numbers of sites and bins at rational interior densities.

For a fixed count vector $x$ put $p=\prod_j\operatorname{Pois}(\lambda'_j)(\{x_j\})$ and let $P(x)$ be the empirical prefix mass. One-site atom estimates control $\mathbb E[P(x)]-p$, and two-distinct-site joint atom estimates control $\mathbb E[P(x)^2]-p^2$ except for the diagonal contribution of size at most $1/n$. For example if the atom errors are $\le\eta$ and $1/n\le\eta$, the proved cell MSE is $\le4\eta$. Cauchy–Schwarz then yields $\mathbb E|P(x)-p|\to0$ uniformly. The two-site probabilities use the **same** ordering, not independent copies of the walk (`FiniteBinsEmpirical`, `FiniteBinsInteriorCell`).

### 8.3 Restore the terminal suffix before truncating the vector law

Fix a full bin assignment $B$ and compare its counts with the prefix without changing the schedule or ordering. At most $n-m$ sites have any additional suffix visit, so every empirical cell changes by at most $\rho=(n-m)/n$ pathwise. Each Poisson rate changes by at most $\rho$, and the scalar bound on the difference of Poisson atom probabilities implies a product-atom difference of at most $d\rho$ by telescoping the product. Thus full-time cell error is bounded by prefix cell error plus $(1+d)\rho$. This is the explicit bound in `FiniteBinsSuffix` and `FiniteBinsMain.endpoint_cell_abs`. Choose $\alpha=(k+1)/(k+2)$ with $k$ fixed sufficiently large depending on $d$ and the desired error, then $n\ge k+2$ ensures $\rho\le2/(k+2)$. The uniform interior result now gives full-time cell convergence. There is no terminal fixed-site Poisson assumption.

Finally, outside $[0,J]^d$ a site has at least $J+1$ total visits, since one of its coordinate counts exceeds $J$. The aggregate number of visits over all sites is exactly $n$. Therefore full-time empirical tail mass outside this box is at most $1/(J+1)$ for *each* ordering. The positive-excess sum on the tail is bounded by this empirical mass, irrespective of the Poisson tail. The head contains at most $(J+1)^d$ cells. Choose $J$ first so the tail bound is at most $\varepsilon/2$, then use the finitely many uniform full-time cell bounds, each with tolerance $\varepsilon/[2(J+1)^d]$. This proves the displayed finite-sum claim, uniformly in all bins, as in `FiniteBinsTail.binTV_truncate` and `FiniteBinsMain.empirical_product_poisson`.

## 9. Related work and scope

The original Lev conjecture concerns the expected number of distinct nonempty prefix sums in a random ordering of a finite abelian group [1]. An earlier formal proof of that expectation-level limit is available in [2]. Beker [3, Theorems 1.1–1.2] proves the abelian range mean-square law and estimates for block sums. Brăşoveanu [4, Lemma 2 and Sections 4–6; 5, Proposition 6] obtains substantially finer estimates for abelian permutations, including fluctuations of the range. Those techniques can apply to schedules conjugate by time-dependent label changes to a common abelian addition law. The present results do not require such a representation: a constant multiplication table of a nonabelian group is already outside that subclass. Indeed, for color maps $T_c(s)=F_t(s,c)$, an abelian relabeling would make the normalized maps $T_{c_0}^{-1}T_c$ simultaneously conjugate to commuting translations; nonabelian right translations need not commute.

Poisson occupancy, higher-order coincidences, and the maximum-load scale are classical for independent allocations [6–8]. He and Ottolini [9] study higher-order birthdays without replacement from a deck with fixed card types; in contrast, a Latin walk's state is obtained recursively and is not the card's fixed type. Alon and Lubetzky [10] establish related occupancy and extreme laws for nonbacktracking walks on high-girth regular graphs, rather than a single globally depleted color permutation. Christofides and Markström [11] study expansion of graphs constructed from random Latin-square symbols. These related results do not by themselves supply the joint-hit estimates for the arbitrary schedules defined here. Our contribution is the uniform validity of the three occupancy limits under the Latin transition condition and one global sampling-without-replacement constraint. No priority assertion about the classical constants or the earlier abelian results is made.

## 10. Formal verification

The exact exported Lean contracts appear in `MainTheorem.lean`, `ExtremeMain.lean`, and `FiniteBinsMain.lean` under the project's Latin source hierarchy. The complete source closure and pinned dependency manifest accompany this paper. The scalar TV event-supremum equivalence is machine-checked; for finite bins the literal checked expression is the positive-excess sum, and its equivalence to ordinary TV follows from probability normalization as explained above. The auxiliary fixed-site statement at arbitrary real interior density is a paper argument, not a separately exported checked declaration. Neither endpoint fixed-site Poisson laws, growing-dimensional bins, second-order maximum laws nor quantitative rates beyond the stated proof estimates are claimed as main results. See the repository's README and AUDIT.md for exact declaration names and replay instructions.

**License.** The manuscript is distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## References

1. V. F. Lev, European Journal of Combinatorics 27 (2006), 635–643.  
   [doi:10.1016/j.ejc.2005.03.003](https://doi.org/10.1016/j.ejc.2005.03.003).
2. Formal proof of the Lev expectation limit. [Zenodo 25393381](https://doi.org/10.5281/zenodo.25393381); [Lean source](https://github.com/onemunanoyo/lev-conjecture-lean).
3. Beker. [arXiv:2612.41925v1](https://arxiv.org/abs/2612.41925v1).
4. Brăşoveanu. [arXiv:2612.33393v1](https://arxiv.org/abs/2612.33393v1).
5. Brăşoveanu. [arXiv:2612.43290v1](https://arxiv.org/abs/2612.43290v1).
6. N. Henze (1998). [doi:10.1016/S0167-7152(98)00076-5](https://doi.org/10.1016/S0167-7152(98)00076-5).
7. M. Camarri, k-fold birthday problem. [Berkeley Technical Report 524](https://statistics.berkeley.edu/tech-reports/524).
8. A. Ottolini, Oscillations for order statistics of some discrete processes. [arXiv:2010.09071](https://arxiv.org/abs/2010.09071).
9. He and Ottolini, Card guessing and the birthday problem for sampling without replacement, Annals of Applied Probability 33 (2023). [arXiv:2108.07355](https://arxiv.org/abs/2108.07355).
10. N. Alon and E. Lubetzky. [arXiv:0705.0867](https://arxiv.org/abs/0705.0867).
11. D. Christofides and K. Markström. [doi:10.1002/rsa.20390](https://doi.org/10.1002/rsa.20390).
