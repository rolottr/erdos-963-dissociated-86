# Erdős Problem #963 — 86 Positive Integers with No 8 Dissociated Elements ($f(n) \le 7$ for $n \le 173$)

**Partial finite computational result.** For $n \ge 1$, let $f(n)$ be the largest integer $k$ such that every set of $n$ real numbers contains a $k$-element **dissociated** subset (one whose $2^k$ subset sums are all distinct). Erdős Problem #963 asks whether $f(n) \ge \lfloor \log_2 n \rfloor$.

This repository exhibits an explicit **86-element** set of positive integers with **no 8-element dissociated subset**, yielding a 173-element set of integers proving
$$f(n) \le 7 \qquad \text{for all } n \le 173.$$
This strictly improves the prior verified upper bound $f(n) \le 7$ for $n \le 171$ from an 85-element set (`backlands420/erdos-963-examples`, VERIFIED Dec 2026) and the interval bound $f(n) \le 7$ for $n \le 167$ from $\{1, \dots, 83\}$. Erdős Problem #963 remains open; this finite upper bound does not contradict $f(n) \ge \lfloor \log_2 n \rfloor$ (since $\lfloor \log_2 173 \rfloor = 7$).

## The Explicit Witness ($|S_{86}| = 86 \implies |R_{173}| = 173$)

$$S_{86} = \bigl(\{1, 2, \dots, 83\} \setminus \{80\}\bigr) \cup \{86, 87, 88, 91\}.$$

Deleting the single element `80` from the Conway–Guy/Bohman maximal interval $\{1, \dots, 83\}$ unlocks four mutually compatible extensions `{86, 87, 88, 91}` (net gain $+3$ over the interval, $+1$ over the prior 85-element record).

**Symmetrization to 173 integers.** Set $R_{173} = S_{86} \cup (-S_{86}) \cup \{0\}$ ($|R_{173}| = 173$). Any dissociated subset $T \subseteq R_{173}$ cannot contain $0$ (else $0 + \sum A = \sum A$) and cannot contain both $x$ and $-x$ (else $x + (-x) = 0$). Since distinctness of all $2^{|T|}$ subset sums is equivalent to having no nonzero $\varepsilon \in \{-1, 0, 1\}^T$ with $\sum_{t \in T} \varepsilon_t t = 0$, replacing every negative $t \in T$ by $|t|$ yields a dissociated subset $\{|t| : t \in T\} \subseteq S_{86}$ of the same cardinality. Hence $R_{173}$ has no 8-element dissociated subset, so $f(n) \le 7$ for all $n \le 173$.

## Zero-Assumption Dual Independent Exhaustive Verification

Two completely independent C++20 verifiers checked `S_86`, the prior 85-element baseline (`backlands420`), `{1..83}`, and three planted negative controls (`S_86 U {80}`, `S_86 U {84}`, `{1..84}`) with **zero** reliance on Conway–Guy / Bohman lower bounds (using only the elementary pigeonhole inequality $\sum_{x \in T} x \ge 2^8 - 1 = 255$):

| Set | Size | Engine A (descending word-bitset DFS) | Engine B (2-thread ascending explicit-sum-list byte-array DFS) |
|---|---:|---|---|
| **`S_86` (new record)** | **86** | **`has_8 = 0`** (`121,157,504` nodes, `12.94s`) | **`has_8 = 0`** (`144,631,160` nodes, `10.39s`) |
| `S_86 U {80}` (neg. control) | 87 | `has_8 = 1` (`[39,61,72,76,78,80,83,88]`) | `has_8 = 1` (`[20,40,74,77,79,80,81,88]`) |
| `S_86 U {84}` (neg. control) | 87 | `has_8 = 1` (`[42,63,71,77,84,86,88,91]`) | `has_8 = 1` (`[11,42,64,81,84,86,87,88]`) |
| `backlands85` (prior baseline) | 85 | `has_8 = 0` (`110,028,991` nodes, `11.68s`) | `has_8 = 0` (`132,660,523` nodes, `9.48s`) |
| `{1..83}` (interval baseline) | 83 | `has_8 = 0` (`81,985,683` nodes, `8.58s`) | `has_8 = 0` (`103,573,484` nodes, `7.05s`) |
| `{1..84}` (neg. control) | 84 | `has_8 = 1` (`[40,60,71,77,80,82,83,84]`) | `has_8 = 1` (`[20,40,71,77,80,82,83,84]`) |

## Reproduce & Verify

Fast deterministic verification (Python 3.9+ stdlib only, `< 4s` — proves $a(1)\dots a(7)$ from scratch, verifies `a(1)..a(6)`, the `k=7` baseline (`45` elements), all 6 `k=8` negative-control witnesses directly from definition, and dual-engine C++ records, checks all 6 negative-control 8-dissociated witnesses directly from definition, and runs planted-fault negative controls):
```sh
python3 verify.py
python3 verify.py --self-test
```

Full zero-assumption C++20 dual exhaustive verification (`~25s` total):
```sh
g++ -O3 -march=native -std=c++20 engine_a.cpp -o engine_a && ./engine_a
g++ -O3 -march=native -pthread -std=c++20 engine_b.cpp -o engine_b && ./engine_b
```

## Acknowledgments
Builds on and validates against `backlands420/erdos-963-examples` (Dec 2026) and OEIS `A005318` (Conway–Guy / Bohman distinct-subset-sum bounds).
