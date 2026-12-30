# Endpoint rank and two other obstructions

For positive odd A, a proof of $|A|\le 2^{d-1}$ at every maximum dissociated cardinality $d\ge1$ would settle the odd selection premise. All three examples below obstruct sufficient strategies. They satisfy the desired cardinality bound.

## Endpoint rank

Fix a dissociated d-subset B and write S for its subset sums, T for its total. Complementation acts freely on S by $s\mapsto T-s$. The row
$$
 f_y(s)=\mathbf1_{s+y\in S}-\mathbf1_{s-y\in S}
$$
is antisymmetric under complementation. Thus full row rank for $y\in A$ over the rationals, for even one such B, would suffice by dimension. A weaker matching test assigns each y a distinct complementary pair where at least one of the two indicators is one. Every member of B is incident to every pair in that weaker test, so its Hall inequality on all labels would itself be the sought cardinality statement.

Consider the example
$$
 A=\{1,3,5,9,11,13,15,17,19,23,29,31,33,35,39,43,47,51,53,55,57\}.
$$
Its maximum dissociated cardinality is six, and its unique maximum-sum six-basis is $B=\{23,39,47,53,55,57\}$. The rank is <!-- const:rank -->20<!-- /const -->. In fact
$$
 f_{13}-f_{17}+f_{29}-f_{33}-f_{53}+f_{57}=0.
$$
The single exchange <!-- const:swap -->23 to 1<!-- /const --> gives full rank. The verifier checks all seven-subsets, the optimality and uniqueness of B, the displayed null vector, and both matrix ranks by exact integer elimination. This leaves open the existence of some full-rank maximum basis on general inputs.

## Two-color induction

A partition into two color classes each lacking a dissociated d-subset would give the desired bound by induction for $d\ge2$. Consider the odd set with all positive odds through 39 and the extra labels 45, 49, 51, 55, 57. It has maximum dissociated cardinality six and no such partition. The verifier enumerates the independent subsets in each color as the labels are assigned in decreasing order. Each subset stores its cardinality and a bit for each subset sum. A new label extends it exactly when the shifted bitset is disjoint. Prune a color as soon as the extension reaches six. The first label is fixed by symmetry. The exhaustive test visits <!-- const:nodes -->21176<!-- /const --> partial colorings.

## Repeated residue classes

A stronger sufficient goal for d is to find $d+1$ dissociated odd residues modulo $2^L$ in any family of more than $2^{d-1}$ odd classes up to sign, for every $L\ge d+2$. Taking L sufficiently large would give the integer result. After projection to half the modulus, a class x lifted in two ways would give an extra element if it belonged to a projected dissociated d-subset and twice x lay outside the signed span of the other chosen residues. The relation using both lifts with opposite coefficients contributes half the original modulus and cannot vanish. A relation with equal coefficients would have to represent twice x downstairs.

For the smaller example, take $\{1,5,7,11,15\}$ modulo 32. The projected three classes 1, 5, 7 modulo 16 are dissociated. Both doubled classes fail the test, since $2=7-5$ and $10\equiv1-7\pmod {16}$. Still 1, 15, 5, 7 are dissociated modulo 32. The true lifting problem retains the upper binary digit.

## Exact lift criterion and a prescribed-pivot obstruction

Let M be a power of two at least eight, and let B be a dissociated d-subset of odd classes modulo M with pivot x. Use both x and x+M modulo 2M, up to sign. Write the other selected lifts as $b+Mu_b$ where $u_b$ is a bit. The lifted set is dissociated **if and only if** all the following binary equations hold. For each ternary e indexed by the nonpivot elements with $2x+\sum e_b b\equiv0\pmod M$, impose
$$
 \sum e_b u_b\equiv(2x+\sum e_b b)/M\pmod2.
$$
Indeed, project a nontrivial relation modulo M. If the combined pivot coefficient has absolute value at most one, all projected coefficients must vanish. A nontrivial pair of opposite pivot coefficients contributes M upstairs, which cannot vanish. Thus after global sign reversal both pivot coefficients are +1. Such a relation vanishes modulo 2M precisely when the corresponding displayed equation fails.

With every other bit free and d at most four, the equations are solvable. Each support has size two by parity and $2x\ne0$ modulo M. Normalize by the unit x. Choose signs representing all other classes by distinct positive odd numbers below M/2. Such sign changes just reparametrize the bits. A pair summing with signs to −2 must be consecutive odd numbers, since the unsigned sum is strictly between 2 and M−2. Thus each eligible pair has only one choice of signs and the equations are indexed by edges of a path. Assign one bit freely in each connected component and propagate along its edges.

At d=5, take $M=64$, the projected basis $\{1,3,5,13,29\}$ and the prescribed pivot 13. In order 1, 3, 5, 29 the words $(1,-1,1,-1)$ and $(1,1,1,1)$ give identical binary left sides but opposite right sides. The verifier checks the projected basis, the two conflicting rows and all sixteen lifts. This obstruction only concerns a prescribed pivot on a given basis. It leaves the adaptive choice of the basis and pivot unresolved.
