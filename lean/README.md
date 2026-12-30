# Lean scope

The [selection module](Selection963.lean) imports Mathlib. The [bridge](Bridge963.lean) imports the pinned Formal Conjectures problem and uses the types of its open research declarations. The proofs do not apply those declarations. The audit checks the transitive axiom dependencies of all 29 public theorems.

* `real_iff_positive`, `pos_iff_select` and `equivalence` give the two-way strict positive reduction. `weaker` derives the positive-only floor version conditionally.
* `of_circle_at` uses independence modulo a pivot. `of_odd_at` transfers equal subset sums to integer labels, removes common powers of two and extends an even selection by an odd element. Its premise at level k asks for k+2 dissociated elements from more than $2^k$ positive odds.
* `odd_zero` through `odd_three` and `part_ii_below_64` are unconditional. For the nine-odd case the proof branches over four-term collisions on chosen five-subsets and closes incompatible systems by integer arithmetic. The stronger eight-odd exclusion is a separate [computational check](../checks/963_odd_strict/proof.md).
* `color_rigidity` uses the preceding odd case. `part_ii_of_endpoint` requires an independent family of endpoint rows on some dissociated basis. The [examples](../checks/963_endpoints/proof.md) rule out particular choices.
* `part_ii_of_slices` assumes `Seed H` and `UpperSlice h` for every h above H. The [sampling note](../checks/963_weighted_transfer/proof.md) uses H for the first slice, one more than the Lean seed index. The implication is formalized. Its hypotheses at the proposed cutoff remain external.

Run `./verify.sh` from the repository root. Each module is replayed in a separate leanchecker process. The source and axiom checks cover the local modules. The upstream library includes open conjecture statements.
