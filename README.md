# Erdős #963 · Dissociated subsets of real sets

**v0.2.0 · Partial results**
Nicolas Fernando Martini <nmartini.dev@gmail.com>

A set is dissociated when its subset sums are all distinct. Write $d(A)$ for the largest size of a dissociated subset of $A$ and $f(n)$ for the minimum of $d(A)$ over all sets of $n$ reals. The question whether $f(n)\ge\lfloor\log_2 n\rfloor$ at every positive integer remains open.

## What changed

The new computations concern **positive odd integers**. The all-real problem reduces to a strict inequality for positive sets, and a sufficient condition for that inequality is $|A|\le 2^{d(A)-1}$ for every nonempty odd set. This explains the focus on odd labels.

| Result | Evidence |
|---|---|
| The largest odd set of rank at most four has **seven** elements. Any sixteen distinct positive odds whose eighth smallest is at most 41 contain a dissociated six. | [Integer elimination and 9,053 five-element bases](checks/963_odd_strict/proof.md) |
| The first 45 positive odds together with 105 and 107 have rank seven. To partition the set into two classes of rank at most six, exactly **two deletions** are necessary and sufficient. | [Exhaustion of 775,247 dissociated sevens and the coloring search](checks/963_odd_split/proof.md) |
| A 25-element rank-six set resists splitting without deletion. A maximum-sum basis can give a deficient endpoint matrix. A prescribed pivot can obstruct every lift. | [Exact ranks, partitions and residues](checks/963_endpoints/proof.md) |
| Finite tests separate a support-matching condition, weighted endpoint ranks and interval estimates from the desired general inequalities. | [Selection checks](checks/selection/proof.md) and [campaign 23 calculations](checks/compute/proof.md) |

These obstructions concern particular proof strategies. They do not disprove the conjecture. The [Lean proofs](lean/README.md) establish the known range $1\le n\le63$, an equivalence with the strict positive formulation and conditional reductions. [Prior work](PRIOR_WORK.md) includes an external Lean receipt for six dissociated elements from 64 reals, covering the next interval through **127**. This release adds no new all-real lower-bound range and leaves the 86-element witness unchanged.

The [greedy argument](checks/greedy/proof.md) and [scaling checks](checks/scaling/proof.md) include finite branch certificates and a count for the weaker positive-only version through size 511. The [weighted transfer note](checks/963_weighted_transfer/proof.md) proposes a large-rank estimate subject to mathematical review. Its arithmetic and the [additional model calculations](checks/models/proof.md) do not certify new thresholds. Lean proves the recurrence with explicit hypotheses.

## Reproduce v0.2.0

On 64-bit Linux with Python 3.11+, GNU coreutils, Git, g++ with C++20 support and elan installed, run

```sh
./verify.sh
```

The first run downloads pinned Lean 4.36.0 dependencies and the Mathlib cache. The script checks SHA256SUMS, runs the legacy Python tests, regenerates nine sets of constants in temporary directories, compares receipt digests and marked values, exercises planted faults and restored controls, and checks both exhaustive C++ searches including the witnesses they print. It rebuilds the two local Lean modules from clean build output, replays each separately and checks the axioms of every exported theorem. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. For only the finite tests run `python3 checks/replay.py`.

## The v0.1.0 upper bound

This repository exhibits an explicit **86-element** set of positive integers with **no 8-element dissociated subset**, yielding a 173-element set of integers proving
$$f(n) \le 7 \qquad \text{for all } n \le 173.$$
This extends the earlier verified upper bound $f(n) \le 7$ for $n \le 171$ from an 85-element set (`backlands420/erdos-963-examples`, VERIFIED Dec 2026) and the interval bound $f(n) \le 7$ for $n \le 167$ from $\{1, \dots, 83\}$. Erdős Problem #963 remains open; this finite upper bound does not contradict $f(n) \ge \lfloor \log_2 n \rfloor$ (since $\lfloor \log_2 173 \rfloor = 7$).

### The explicit witness ($|S_{86}| = 86 \implies |R_{173}| = 173$)

$$S_{86} = \bigl(\{1, 2, \dots, 83\} \setminus \{80\}\bigr) \cup \{86, 87, 88, 91\}.$$

Deleting the single element `80` from the Conway–Guy/Bohman maximal interval $\{1, \dots, 83\}$ unlocks four mutually compatible extensions `{86, 87, 88, 91}` (net gain $+3$ over the interval, $+1$ over the prior 85-element record).

**Symmetrization to 173 integers.** Set $R_{173} = S_{86} \cup (-S_{86}) \cup \{0\}$ ($|R_{173}| = 173$). Any dissociated subset $T \subseteq R_{173}$ cannot contain $0$ (else $0 + \sum A = \sum A$) and cannot contain both $x$ and $-x$ (else $x + (-x) = 0$). Since distinctness of all $2^{|T|}$ subset sums is equivalent to having no nonzero $\varepsilon \in \{-1, 0, 1\}^T$ with $\sum_{t \in T} \varepsilon_t t = 0$, replacing every negative $t \in T$ by $|t|$ yields a dissociated subset $\{|t| : t \in T\} \subseteq S_{86}$ of the same cardinality. Hence $R_{173}$ has no 8-element dissociated subset, so $f(n) \le 7$ for all $n \le 173$.

### Independent exhaustive verification (original measurements)

Two completely independent C++20 verifiers checked `S_86`, the prior 85-element baseline (`backlands420`), `{1..83}`, and three planted negative controls (`S_86 U {80}`, `S_86 U {84}`, `{1..84}`) with **zero** reliance on Conway–Guy / Bohman lower bounds (using only the elementary pigeonhole inequality $\sum_{x \in T} x \ge 2^8 - 1 = 255$):

| Set | Size | Engine A (descending word-bitset DFS) | Engine B (2-thread ascending explicit-sum-list byte-array DFS) |
|---|---:|---|---|
| **`S_86` (v0.1.0)** | **86** | **`has_8 = 0`** (`121,157,504` nodes, `12.94s`) | **`has_8 = 0`** (`144,631,160` nodes, `10.39s`) |
| `S_86 U {80}` (neg. control) | 87 | `has_8 = 1` (`[39,61,72,76,78,80,83,88]`) | `has_8 = 1` (`[20,40,74,77,79,80,81,88]`) |
| `S_86 U {84}` (neg. control) | 87 | `has_8 = 1` (`[42,63,71,77,84,86,88,91]`) | `has_8 = 1` (`[11,42,64,81,84,86,87,88]`) |
| `backlands85` (prior baseline) | 85 | `has_8 = 0` (`110,028,991` nodes, `11.68s`) | `has_8 = 0` (`132,660,523` nodes, `9.48s`) |
| `{1..83}` (interval baseline) | 83 | `has_8 = 0` (`81,985,683` nodes, `8.58s`) | `has_8 = 0` (`103,573,484` nodes, `7.05s`) |
| `{1..84}` (neg. control) | 84 | `has_8 = 1` (`[40,60,71,77,80,82,83,84]`) | `has_8 = 1` (`[20,40,71,77,80,82,83,84]`) |

The interval benchmark is related to [OEIS A005318](https://oeis.org/A005318). See [prior work](PRIOR_WORK.md) for additional bounds, interpretations and dates.
