# A rank-seven obstruction to splitting after one deletion

Take the first 45 positive odd integers and adjoin 105 and 107. The resulting set A has <!-- const:size -->47<!-- /const --> elements and maximum dissociated cardinality seven. Removing **one** label cannot partition the remaining labels into two classes each of rank at most six. Removing **two** suffices. This refutes the proposed deletion lemma from [the rank-four check](../963_odd_strict/proof.md). It neither disproves the numerical recurrence for the extremal sizes nor threatens the bound of 64 at rank seven.

## Exhaustion

The verifier compiles [split.cpp](split.cpp) with a C++17 compiler after checking its source digest. It first verifies that the fixed ordering is the required set. Enumerate all increasing index sequences whose subset sums are pairwise distinct. An extension by x is allowed exactly when the current subset sums and their translates by x are disjoint. The 1024-bit array holds every sum because even eight labels total at most 856. Each shift has one or zero whole words and a nonzero remainder since the labels are odd. Any extension to eight rejects the claim. The <!-- const:edges -->775247<!-- /const --> independent sevens become forbidden monochromatic edges.

Fix the first 22 labels in the listed order in the program. For each prefix subset R, compute the mask of labels x for which some edge containing x has its other six elements in R. Initialize masks at those six-element subsets and propagate each mask to all supersets one bit at a time. This gives exactly the desired extension test.

Enumerate whether the removed label is one of these 22 or outside the prefix. Enumerate all red and blue partitions of the surviving prefix, keeping one of each complementary pair by color symmetry. An existing monochromatic edge excludes the partition. Any label outside the prefix forbidden in both colors must be the deleted label. Test every remaining possible location for the deletion. Assign the opposite color wherever one color is forbidden.

Complete these partial assignments recursively. A monochromatic seven excludes a branch. If six members of a seven are red, the seventh cannot be red, and similarly for blue. A surviving point excluded from both colors closes the branch. Apply every forced assignment. If none are available, branch on both colors of one free point. A full valid coloring would fail the verifier. This visits <!-- const:calls -->28131<!-- /const --> completion states, including the initial calls.

A valid control removes 105 and 107 and takes the classes below and above 46. Both C++ and Python check it. For the planted failure, Python adds 45 to the upper class, creating an independent seven. The gate receipt uses the C++ enumeration for that upper bound.
