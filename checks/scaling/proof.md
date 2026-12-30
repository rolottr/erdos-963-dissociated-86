# Greedy counts and finite examples

Let $N(r,4)$ be the least size forcing an $r$-subset of positive distinct reals with no signed relation on exactly four terms. Greedily retain terms in decreasing order while keeping this property. A rejected term is a signed sum of three larger retained terms. For $a>b>c>0$ only $|a-b-c|$ can be positive and smaller than $c$. Thus $r-1$ retained terms can account for at most $\binom{r-1}{3}$ rejections. For $r=5$ this gives $N(5,4)\le 9$. The [verifier](verify_963_r1.py) checks that the eight labels 1, 2, 3, 4, 5, 6, 8, 9 have no such five-subset, giving equality at <!-- const:n54_exact -->9<!-- /const -->. This test concerns four-term relations alone.

The verifier also checks examples attaining the fixed-support capacities, parity edge cases and the [greedy formulas](../greedy/proof.md). Their cumulative bounds give <!-- const:m_v2_d5 -->34<!-- /const --> at rank five and <!-- const:m_v2_d8 -->633<!-- /const --> at rank eight. They fall short of the desired bounds of 31 for the strict positive reduction and 511 for the weaker positive variant, respectively. Neither calculation provides a counterexample to the problem.

<details>
<summary>Additional values checked against the manifest</summary>

| Quantity | Value |
|---|---:|
| `a12_max_4free` | <!-- const:a12_max_4free -->5<!-- /const --> |
| `a8_max_4free` | <!-- const:a8_max_4free -->4<!-- /const --> |
| `antichain_half_s3` | <!-- const:antichain_half_s3 -->1<!-- /const --> |
| `antichain_half_s5` | <!-- const:antichain_half_s5 -->4<!-- /const --> |
| `antichain_half_s7` | <!-- const:antichain_half_s7 -->15<!-- /const --> |
| `antichain_half_s9` | <!-- const:antichain_half_s9 -->56<!-- /const --> |
| `cofactor_h5` | <!-- const:cofactor_h5 -->5760<!-- /const --> |
| `cofactor_h7` | <!-- const:cofactor_h7 -->4354560<!-- /const --> |
| `ext_odd_d3` | <!-- const:ext_odd_d3 -->4<!-- /const --> |
| `ext_odd_d4` | <!-- const:ext_odd_d4 -->7<!-- /const --> |
| `ext_odd_d5` | <!-- const:ext_odd_d5 -->14<!-- /const --> |
| `ext_pos_d3` | <!-- const:ext_pos_d3 -->6<!-- /const --> |
| `ext_pos_d4` | <!-- const:ext_pos_d4 -->13<!-- /const --> |
| `ext_pos_d5` | <!-- const:ext_pos_d5 -->24<!-- /const --> |
| `ext_signed_d3` | <!-- const:ext_signed_d3 -->13<!-- /const --> |
| `ext_signed_d4` | <!-- const:ext_signed_d4 -->27<!-- /const --> |
| `f_odd_d12` | <!-- const:f_odd_d12 -->30120<!-- /const --> |
| `f_odd_d4` | <!-- const:f_odd_d4 -->8<!-- /const --> |
| `f_odd_d5` | <!-- const:f_odd_d5 -->19<!-- /const --> |
| `f_odd_d6` | <!-- const:f_odd_d6 -->50<!-- /const --> |
| `f_odd_d7` | <!-- const:f_odd_d7 -->141<!-- /const --> |
| `f_odd_d8` | <!-- const:f_odd_d8 -->408<!-- /const --> |
| `m_v2_d12` | <!-- const:m_v2_d12 -->45708<!-- /const --> |
| `m_v2_d4` | <!-- const:m_v2_d4 -->15<!-- /const --> |
| `m_v2_d6` | <!-- const:m_v2_d6 -->84<!-- /const --> |
| `m_v2_d7` | <!-- const:m_v2_d7 -->225<!-- /const --> |
| `n64_greedy_ub` | <!-- const:n64_greedy_ub -->16<!-- /const --> |
| `n74_greedy_ub` | <!-- const:n74_greedy_ub -->27<!-- /const --> |
| `n84_greedy_ub` | <!-- const:n84_greedy_ub -->43<!-- /const --> |
| `ratio_f14_f13` | <!-- const:ratio_f14_f13 -->2.9356<!-- /const --> |

</details>
