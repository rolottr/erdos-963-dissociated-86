# Descending greedy selection and a conditional cofactor bound

Write $d(S)$ for the maximum size of a subset with all subset sums distinct. Equivalently no nonzero signed relation (coefficients $0,\pm1$) holds on that subset. The supremum defining $f$ is a maximum since zero qualifies and $k\le n$. Taking absolute values and removing zero preserves $d$, because a witness uses at most one element of each opposite pair and signs may be flipped. The resulting positive set has size $m\ge\lfloor n/2\rfloor$. Conversely a positive set of size $m$ gives $2m$ reals by adjoining negatives. Thus for all positive sets of rank $d$, part (ii) asks for $m<2^d$ and the positive variant for $m<2^{d+1}$. These strict inequalities also cover the empty set. At $n=1$ the rank of $\{0\}$ is zero. At $n=4$ the set $\{\pm1,\pm2\}$ has rank two.

## 1. Counting rejected terms in decreasing order

Say that a set has the odd-length restriction at $h$ if no signed relation with an odd number of nonzero coefficients uses at most $h+1$ terms. Positive odd integers have this property for every $h$.

Suppose $d(A)\le h$ and $A$ has this restriction. Scan the positive numbers in strictly decreasing order, retaining an element if it preserves dissociation. Every rejected $x$ is a signed sum of earlier retained elements, by moving its coefficient to the other side of a relation. Choose one representation per rejection. Its support has odd size $s\le h$ since adjoining $x$ gives a relation of length $s+1$. Also $s\ge3$, and **the magnitude of the signed sum is strictly smaller than every element of its support**.

Fix one support of size $s=2r+1$. Identify each sign choice with its positive positions and include its complement too. Two comparable distinct choices change the signed sum by at least twice the minimum weight, so this family is an antichain. The two choices of each rejection are distinct and no two rejections use the same pair. The members of size at most $r$ form an intersecting antichain, since disjointness would give containment in a complement. The empty set is infeasible.

Move the lowest occupied level $j<r$ up to its full upper shadow. No upper-level member already present contains a new member, since it would have contained an old one. Intersection persists, and double counting incidences gives a factor at least $(s-j)/(j+1)\ge1$ in the number moved. Iterate to level $r$. In each cyclic order the $r$-arcs whose start positions differ by $r$ are disjoint. This step generates a single cycle of length $2r+1$, so at most $r$ arcs belong to an intersecting family. Averaging over cyclic orders gives the bound $r\binom{s}{r}/s=\binom{s-1}{r-1}$. Consequently
$$
 |A|\le U_h=h+\sum_{3\le s\le h,\ s\ {\rm odd}}
       \binom hs\binom{s-1}{(s-3)/2}.
$$
This holds even if the greedy set has size less than $h$, by monotonicity.

## 2. Passing from one valuation to the whole set

A finite positive real set admits a positive distinct integer model preserving all its relations. Take a rational basis for its rational span, approximate the basis values by rationals closely enough to preserve the strict order and positivity of the finite list, then clear denominators. Every signed relation among the original terms persists, so the model has rank at most the original rank. Divide out the common gcd.

Partition the model by $2$-adic valuation, listing nonempty classes in increasing order. In class number $i$ starting at zero, divide out its common power of two to obtain odds. Any dissociated subset of that class can be extended by one term from each earlier class, since a relation using an earlier term would have a unique least valuation. Thus the rank there is at most $d-i$ and there are at most $d$ classes. In particular $m\le\sum_{j=1}^d U_j$.

| $d$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---:|---:|---:|---:|---:|---:|---:|
| $U_d$ | 1 | 2 | 4 | 8 | 19 | 50 | <!-- const:ODD7 -->141<!-- /const --> |
| Cumulative | 1 | 3 | 7 | 15 | 34 | 84 | <!-- const:RANK7 -->225<!-- /const --> |

Thus rank at most seven cannot occur at $m=256$ and the smaller ranks each satisfy their required thresholds through rank seven for the positive variant. Rank at least eight suffices up to $m=511$. Likewise ranks through four satisfy the signed threshold, and rank five suffices up to $n=63$. At $d=5$ the cumulative estimate 34 already exceeds 31. At $d=8$ it gives $225+408=633>511$. The counting argument alone stops here.

## 3. Short independent equations at a first obstruction

Fix $c=1$ for part (ii) or $c=2$ for the positive variant. Consider the sufficient assertion $P_c(h)$ that every positive set of rank at most $h$ with the odd-length restriction at $h$ has size at most $c\,2^{h-1}$, for $h\ge1$. If all such assertions hold then the valuation argument gives $m\le c(2^d-1)<c\,2^d$. Failure of the original target forces some $P_c(h)$ to fail. The converse is not claimed.

Take the first failing $h$ and trim to $c\,2^{h-1}+1$ terms. The rank is exactly $h$ by minimality (and $h>1$ by the table). Fix **any** maximum dissociated subset $B=(b_1,\ldots,b_h)$. Represent each $x$ by a chosen ternary row $v_x$ with $v_x B^\top=x$, using unit rows for the basis itself. Maximality supplies these representations, and every row has odd weight.

For $0\le t\le h-2$, form the binary span $K_t$ of reductions modulo two of integer rows $w$ with
$$
 wB^\top=0,\qquad \|w\|_\infty\le t+3,\qquad \sum w_i\equiv0\pmod2.
$$
Then **$\dim K_t\ge t+1$**. Otherwise extend $K_t$ to a $t$-space inside the even-weight hyperplane and take the quotient by that space. Parity descends, so the labels $[v_x]$ occupy at most $2^{h-t-1}$ odd classes. Some class $C$ exceeds $c2^t$. It inherits the odd-length restriction at $t+1$, so $P_c(t+1)$ gives a dissociated $(t+2)$-subset $Y$ there.

The common odd label is nonzero. Complete it to a quotient basis with $h-t-1$ images of unit rows and take the corresponding $b_i$. These terms are outside $Y$. Any signed relation on the resulting $h+1$ terms is even in length. Expanding it as a row on $B$ gives height at most $t+2+1$ and even coordinate sum. Its label vanishes by construction, so independence forces every appended basis coefficient to vanish modulo two, hence exactly. Dissociation of $Y$ now forces the relation trivial. This contradicts rank $h$.

By nesting, select $h-1$ rows successively with heights at most $3,4,\dots,h+1$, independent modulo two. Their binary kernel is the line of all ones. The signed maximal minors therefore give a vector of **odd, nonzero** integers in the real kernel, which also has dimension one. Orient and divide by the gcd to recover $B$ up to a common positive scale. All other terms are integral and odd on that scale, since their rows have odd weight. The normalization is independent of $B$ because it has gcd one on the whole set. Hadamard's inequality bounds every basis element by
$$
 D_h=\left\lfloor (h-1)^{(h-1)/2}(h+1)!/2\right\rfloor .
$$
Here the product of the row height bounds is $(h+1)!/2$ and deleting one column leaves row norms at most $\sqrt{h-1}$ times their heights.

**Bound for every term.** Start with that term and extend by inclusion to a maximal dissociated set of size $\ell\le h$. There are at least two elements since any two distinct positives are dissociated. The same proof works with $\ell$ columns. In detail let $g=h-\ell$ and $0\le t\le\ell-2$. Use even-sum annihilating rows of height at most $g+t+3$. If the binary dimension is at most $t$, an odd class in the quotient of dimension $\ell-t$ has more than $c2^{g+t}$ terms. Apply $P_c(g+t+1)$ there and append $\ell-t-1$ unit representatives to the resulting $g+t+2$ members, giving the same contradiction on $h+1$ terms. Thus the minor bound is
$$
  (\ell-1)^{(\ell-1)/2}(h+1)!/(g+2)!\le (h-1)^{(h-1)/2}(h+1)!/2.
$$
Every term is therefore at most $D_h$ in the common primitive normalization. Only even-sum rows enter the proof. Other short equations on the original real basis need not have even sum.

## 4. Concrete remaining cases

| Target | First rank still possible for $P_c$ failure | Required odds | Largest possible odd | Greedy constraints at this rank |
|---|---:|---:|---:|---|
| Part (ii) | 5 | 17 | <!-- const:D5 -->5760<!-- /const --> minus 1 | Five retained, at least eight distinct triple supports and at least two full-support rejections |
| Positive | 7 | 129 | <!-- const:D7 -->4354560<!-- /const --> minus 1 | Seven retained, at least 23 triple, 72 five-term and 3 seven-term rejections |

The last column follows by subtracting the capacities of the other supports. At rank five the 17th term would need at least 12 rejections among ten triple and four full-support slots. For a triple $a>b>c'>0$ only $|a-b-c'|$ can be strictly below $c'$. Thus enumerating eight occupied triples requires only 45 choices of supports. For each, substitute those eight forms into the requirement that every six terms have a signed relation and intersect the resulting hyperplanes with the short-row conditions above. Rank seven similarly forces at least nine of the 21 five-element supports to attain their maximum four rejections. Neither enumeration is completed here. A proof for all remaining ranks or an actual counterexample is still needed. The short-row reduction removes irrational parameters and bounds the search at each first failing rank. It gives no uniform exclusion of those ranks.

## 5. Deterministic evidence

The verifier checks <!-- const:CUTS -->5934<!-- /const --> branch nodes, <!-- const:FAMILIES -->25<!-- /const --> structured witnesses and <!-- const:PARITY -->201<!-- /const --> small odd dissociated bases. It also checks the cyclic arc bound through support seven, exact shell counts and cofactor arithmetic. The parity sample checks only the even-weight constraint and a two-term calibration. It cannot certify the universal proof in section 3.

For (k,N) equal to (5,21), (6,36), (7,67) and (8,130), the trees exclude subsets of [1,N] of size 2^(k−1) without a dissociated k-subset. Each node lists such a k-subset in the current domain. To avoid it, at least one of its members must be removed. The verifier checks the subset sums and visits every resulting child down to the target size. These checks cover only the stated domains. See [the replay code](verify_963.py) for the twenty-five explicit structured tests.
