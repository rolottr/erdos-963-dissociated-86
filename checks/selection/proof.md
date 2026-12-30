# Finite checks for the positive selection problem

The computed maximum sizes at ranks zero through three are <!-- const:maxima -->0, 1, 3, 6<!-- /const -->. Each initial interval attains the stated value. This reproduces the small cases reported in [A401005](https://oeis.org/A401005) and [the seven-point paper](https://zenodo.org/records/23396928).

For the upper tests take one extra point in increasing order and use the first point and successive gaps as strictly positive variables. Each bad subset must realize one of the enumerated nonzero ternary relations, up to simultaneous negation. Discard equations with coefficients of one sign and reduce the rest by exact elimination against earlier equations. A zero row satisfies the disjunction. An empty disjunction or a reduced equation of one sign among the earlier equations excludes the branch. Otherwise branch on all options in a shortest remaining disjunction. An unresolved leaf fails the check. Enlarging the input cannot decrease its maximum dissociated cardinality.

The signed-set and power-of-two tests are sanity checks. No independent review is claimed.

## The circle test

For d from two to four, take 2^(d−1) increasing points in (0,m/2]. A ternary relation on any d positions modulo m equals j m with |j| < d/2, by strict ordering. Write m as twice the last point plus a slack variable. Test positive slack and zero slack separately. The same disjunction procedure now handles all possible wrap counts. For d=1 a single nonzero point works. The circle lemma at d implies the positive selection at d by taking the maximum m as a pivot, folding the other points by sign modulo m (each class has at most two members), choosing one original per selected class and adjoining m. This finite test does not establish a uniform lemma.

## Two failed strengthenings

A complete depth-25 binary trie with uniformly spaced prices i/(2N), 1 ≤ i ≤ N = 2^25, need not have a full path costing less than one. In lexicographic leaf order assign the 16 quantile blocks in order 0,15,14,13,1,…,12. Each price strictly exceeds its block rank divided by 32. Inside each block every full path takes 22 labels, one per sibling and the final leaf. Merge two child summaries (minimum, cost) by taking the smaller minimum and the cheaper path plus its opposite minimum. The rounded root cost in units of 1/32 is <!-- const:trie -->32<!-- /const -->. This abstract obstruction makes no assertion about realizable arithmetic tries.

Consider the maximum-pivot example {5,6,7,8,9,11,13,14}. For each integer multiplier modulo 14, group all nonzero absolute residue lifts below 14 by 2-adic valuation. Even allowing both lifts, the three cheapest different valuations cost at least 14. Below 14 the two lifts of a single residue cannot both be used since they sum to 14. The verifier also tests an alternative pivot.

## Parity

For every nonempty subset of [1,10], repeatedly halve all labels while they are all even. Check that the even subcollection extends by one, that the odd subcollection of size s has rank at least 1 + ceil(log₂ s), and that the odd labels below its maximum remain distinct up to sign modulo that maximum. The finite odd-rank check is exploratory. The general conditional reduction is in Selection963.lean.

## Relations in a first odd counterexample

Suppose d is the first failing positive odd rank, so some $2^{d-1}+1$ distinct positive odds have no dissociated $(d+1)$-subset. Assume $d\ge 2$. For **any** nonconstant binary coloring, a larger class has more than $2^{d-2}$ points and therefore contains d dissociated elements. Adjoin a point of the opposite color. Every collision on these $d+1$ points must involve that exceptional point after cancellation. Since the labels are odd, the remaining support has odd size. Thus every collision changes the parity of the color sum. The verifier checks the colored selection property on small inputs.

Choose one nonzero ternary relation per $(d+1)$-subset. Over the field of two elements their common nullspace consists exactly of constant colors, hence their matrix has rank $|P|-1$. In particular the matrix has the same rank over the rationals, since the nonzero integer label vector lies in its kernel. This is stronger than merely specifying the labels up to a common scale.

For a finite bound fix a maximal dissociated subset B **containing the maximum**, of size $e\le d$. Every input is a ternary combination of B, or it could be adjoined. Take the identity representation on B. The resulting integer representation matrix W is injective on column vectors even modulo two. Multiplying the relation matrix on the right by W gives a matrix of rank $e-1$ modulo two. Indeed its kernel consists of constants because every representation has odd support. Select $e-1$ independent rows modulo two. Their integer cofactor vector spans the rational kernel, and the primitive label vector on B equals that cofactor vector up to division by the gcd and choice of sign. The gcd on B matches the gcd on all inputs. After primitive normalization the maximum label is bounded by
$$
 \left((d+1)\sqrt{d-1}\right)^{d-1}
$$
by Hadamard, since each entry is bounded by $d+1$. The search among primitive odd labels is finite but still prohibitive. The rank and determinant argument is a mathematical reduction, not a computation of the maximum at large d.

## Failure of matching by support

For positive odd labels of maximum dissociated size d, one might try choosing a dissociated basis B so each label has a ternary representation on B with its own distinct support. Every support would have odd size, yielding the desired bound of $2^{d-1}$.

Take $A=\{1,13,25,27,29,35,45\}$. Every five-element subset has 32 subset sums and every six-element subset has 63. Consequently $d=5$. A basis smaller than five cannot represent every label, since adjoining an outside label still gives a dissociated set. For any basis of five, either outside label requires all five basis elements in every representation, as a missing element would give a relation on at most five labels. The two outside labels therefore require the same support. This only rules out the proposed matching. The set has seven elements, well below the odd threshold of seventeen.
