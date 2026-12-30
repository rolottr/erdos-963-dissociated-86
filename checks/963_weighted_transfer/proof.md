# Weighted affine sampling for the large ranks of Erdős #963(ii)

**Status.** Provisional argument and deterministic arithmetic checks, awaiting independent mathematical review. No Lean certificate for this argument. The intermediate range remains open.

**Proposed conclusion, conditional on the analysis below.** For every integer $d\ge d_0=2^{60}+8=$ <!-- const:d0 -->1152921504606846984<!-- /const -->, every set of at least $2^d$ positive reals contains $d+1$ dissociated elements. Consequently the requested floor bound holds for every $n\ge 2^{2^{60}+9}$.

**Credit.** This uses Chris Ozols / cozuya, [PALOMAR-2026-12-15-000061](https://palomar-registry.org/entry?id=PALOMAR-2026-12-15-000061&version=1), in particular the [balanced code theorem](https://github.com/cozuya/erdos-963-dissociated/blob/4923e223540a4ec386074d3cae4d6358477c321e/Astra963/Moduli.lean) `Astra963.good_of_cube`, the all-size bound `Astra963.erdos963_positive`, and the common-center, affine, binary and top-interval ideas in [the proof outline](https://github.com/cozuya/erdos-963-dissociated/blob/4923e223540a4ec386074d3cae4d6358477c321e/PROOF.md) §§2.1–2.4, 2.8. The proposed change prices relative distance from a random input center and phase error jointly, assigning separate dyadic congruences to the lower choices. This lets the wider and narrower tolerances vary with each modulus.

## A sampling inequality

Fix $h>2^{60}$ integral. Write $K=\lceil\log_2 h\rceil$. Let $U$ be a nonempty finite set of positive integers in $(u/h,u]$ for some $u>0$, and $N=|U|$. Prescribe finitely many lists, each asking for one input and an integer representative in a particular residue class $a$ modulo $L\ge2$. The lists can use the same pool $U$. Let $M$ be a common multiple of the moduli. Take independent uniform $s,v\in[0,M)$ and $z$ uniform in $U$, independent of the phases. For one list set
$$
 C=\min\left(1,\min_{x\in U}\max\left( |x/z-1|,\ \operatorname{dist}(sx+v,a+L\mathbb Z)\right)\right).
$$

For $0<w<1$ partition $(u/h,u]$ into $J\le\lceil K/w\rceil\le(K+1)/w$ cells of ratio at most $1+w$, with the left endpoint excluded. Indeed $1+w\ge 2^w$ by convexity, so this many intervals suffice. In the cell containing $z$, all $m$ labels meet the relative-distance constraint. Their phase hits have probability $2w/L$ and are pairwise independent. For distinct integers $x,y$, the variable $(x-y)s$ modulo $L$ is uniform, and $sy+v$ modulo $L$ is uniform even conditional on $s$. Adding the first variable to the second gives the other phase.

The count $Z$ of hits in the cell thus has mean $\lambda=2wm/L$ and variance at most $\lambda$. Cauchy–Schwarz applied to $Z\mathbf1_{Z>0}$ gives $\Pr(Z=0)\le1/(1+\lambda)$. With cell sizes $m_j$, concavity of $x/(1+2wx/L)$ gives
$$
 \Pr(C>w)\le \frac1N\sum_{j=1}^J\frac{m_j}{1+2wm_j/L}
 \le\frac1{1+2wN/(JL)}
 \le\frac1{1+2w^2 N/((K+1)L)}.
$$
Integrating the tail over $(0,1)$ and extending the last integral to infinity gives
$$
 \mathbb E C \le \frac{\pi}{2\sqrt2}\sqrt{(K+1)L/N}.
$$
Consequently if $N>(\pi^2/8)(K+1)(\sum_i\sqrt{L_i})^2$, some common $(s,v,z)$ has $\sum_i C_i<1$. Each price is then uncapped. Choose minimizing labels $x_i$ and nearest permitted integer representatives $b_i$. For every ternary relation $\sum_i e_i x_i=0$ we have
$$
 |\sum_i e_i|\le\sum_i |1-x_i/z|<1,\qquad
 |\sum_i e_i b_i|\le\sum_i |b_i-sx_i-v|<1,
$$
where the second inequality uses $\sum_i e_i=0$ from integrality in the first. Both integer sums vanish. No independence across lists is required.

## Congruence separation

Set $t=2K+6$, $r=h-t$ and $D=$ <!-- const:multiplier -->130<!-- /const --> $(K+1)(t+1)$. Then $D^3\le r$. Indeed at $K=$ <!-- const:K -->61<!-- /const --> one has $D^3+t\le2^{K-1}$. On incrementing $K$, each linear factor grows by at most $63/62$, and $(63/62)^6<2$. The inequality persists, while $h>2^{K-1}$.

Use cozuya's `good_of_cube` to take $q\ge1$ with $Dq\le2\cdot2^r$ and residues $c_j$ for $1\le j\le r$ such that a balanced ternary word $e$ with $\sum e_j c_j\equiv0\pmod q$ is zero. Put $Q=(t+1)q$. Use the following $h$ lists.

* For $i=0,\ldots,t-1$ prescribe $Q2^i$ modulo $Q2^{i+1}$.
* For each upper index $j$ prescribe $(t+1)c_j+1$ modulo $Q$.

In any relation the sum of the upper coefficients is a multiple of $t+1$ by the representative equation. Total balance bounds its absolute value by $t$, so it vanishes. Reducing the representative equation modulo $Q$ now gives the balanced-code congruence, killing all upper coefficients. After dividing the remaining equation by $Q$, a first nonzero lower term would have unique smallest 2-adic valuation. This proves dissociation, including distinctness of the chosen inputs since a repetition would itself be a relation.

The sum of square roots of the moduli is at most
$$
 \sqrt Q\big((2+\sqrt2)2^{t/2}+r\big)\le \sqrt{Q2^t}(2+\sqrt2+1/8),
$$
using $r\le h\le 2^K$. The upper bound $(22/7)^2(2+99/70+1/8)^2/8=$ <!-- const:factor -->118831801/7683200<!-- /const --> is less than 16. Here $\sqrt2<99/70$ and $22/7-\pi=\int_0^1 x^4(1-x)^4/(1+x^2)\,dx>0$.
Hence if $U$ admits no dissociated $h$-tuple, then
$$
 |U|\le16(K+1)Q2^t\le \frac{32(K+1)(t+1)}{D}2^h = b2^h,
$$
where $b=$ <!-- const:U -->16/65<!-- /const -->.

## Passing to all sizes above the cutoff

Write $F_h$ for the largest size of a positive integer set without a dissociated $h$-subset. This is finite by cozuya's uniform bound $F_h<8\cdot 2^{h-1}$. For a nonempty such set with maximum $u$, its labels at most $u/h$ contain no dissociated $(h-1)$-subset, since their selected sum would be strictly smaller than $u$ and one could add $u$. Applying the preceding bound to the rest gives $F_h\le b2^h+F_{h-1}$ for $h\ge H=2^{60}+1$.

Starting from $F_{H-1}<2^{H+1}$ and summing the geometric series gives
$$
 F_h/2^h<2b+(2-b)2^{H-h}.
$$
At $h-H=$ <!-- const:burn -->8<!-- /const --> the right side is $4153/8320<1/2$ and it decreases thereafter. Take $h=d+1$.

For positive real inputs use `dirichlet_labels` and `lift_label` from the local Lean file [Selection963.lean](../../lean/Selection963.lean). They send a finite positive set injectively to positive integers preserving equal subset sums, so any dissociated selection pulls back. For $n$ arbitrary reals take the larger sign class, discarding zero and negating if needed. If $h=\lfloor\log_2 n\rfloor\ge d_0+1$, this supplies at least $2^{h-1}$ positive reals, as required.

The verifier checks constants, induction ratios, cells, small finite-grid phase examples and small model codes. The infinite sampling argument above and the cited theorems are outside its scope.

## Why improving the balanced modulus alone cannot close this gap

Consider precisely the sufficient test
$N>(\pi^2/8)(K+1)(\sum_i\sqrt{L_i})^2$ above with the same lists, arbitrary $t,r\ge1$, $t+r=h$. Even an optimal balanced modulus must distinguish all subsets of size $\lfloor r/2\rfloor$ of the upper code. Thus
$$
q\ge {r\choose \lfloor r/2\rfloor}\ge 2^r/(2\sqrt r).
$$
For the second inequality, check $r=1,2$ and step by two. The central binomial coefficient grows by $4(r+1)/(r+2)$ for even $r$, and by $4(r+2)/(r+3)$ for odd $r$. Both ratios are at least $4\sqrt{r/(r+2)}$, by squaring.

Divide the right side of the sufficient test by the full target pool size $2^{h-1}$. It is at least
$$
\frac{9(K+1)(t+1)}{8\sqrt{2^K}}
\left((2+\sqrt2)(1-2^{-t/2})+\max(1,2^{K-1}+1-t)2^{-t/2}\right)^2 .
$$
For every $1\le K\le$ <!-- const:barrier -->29<!-- /const --> this exceeds one. The verifier checks $1\le t<\min(2^K,100)$ using $7/5<\sqrt2<99/70$ and handles all $t\ge100$ by replacing the parenthesis by 3 and $t+1$ by 101. Thus even a full pool cannot pass this particular sufficient test through $h=2^{29}$. A sharper sampling argument or different lists could change the conclusion.
