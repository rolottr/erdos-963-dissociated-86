# Exact finite checks

[The verifier](verify_963_compute.py) tests dissociation by tracking the set of attainable subset sums. A new label is allowed exactly when translating by it gives a disjoint set. The positive witnesses at ranks 1–5 have sizes 1, 3, 6, 13 and 24. The odd witnesses at ranks 1–6 have sizes 1, 2, 4, 7, 14 and <!-- const:gmax_odd_d6 -->25<!-- /const -->. Each input attains its rank and excludes the next. These checks alone give lower bounds on extremal sizes.

For the interval experiment take $t$ uniform on $[0,M]$. A hit for label $x$ means $|tx-q_x|\le p/2$ for some integer in the prescribed residue class modulo $M$. The program intersects the intervals exactly, separating hits with $q_xy=q_yx$ from the others. It tests <!-- const:joint_unb_cases -->264<!-- /const --> cases with $M=1$ and <!-- const:joint_same_cases -->504<!-- /const --> cases with equal residues. With $M=2$, labels 3 and 27, residues 0 and 1, and $p=1/4$, the nonparallel joint probability divided by the product of the marginals is <!-- const:joint_cross_bucket_ratio -->16/9<!-- /const -->. Thus the product bound fails for different residues.

The maximum pivot 14 and the modulus 41 give separate failures of a sufficient test based on small representatives of distinct 2-adic valuations. In the latter test even allowing the two signed lifts of each nonzero residue gives minimum total absolute cost 45, exceeding 41. Yet 1, 3, 9 and 14 are dissociated modulo 41. See the [support](../selection/proof.md) and [lifting](../963_endpoints/proof.md) examples.

For the endpoint matrix in the [rank test](../963_endpoints/proof.md), weight the two indicators by the weights of their respective neighboring sums, symmetric under complementation. On the first seven odds the basis 1, 5, 9, 11 gives rank 6, increasing to 7 with the specified weights. The maximum-sum example increases from 20 to 21. For the set 7, 11, 15, 27, 35, 47, 51, 55, full rank occurs on <!-- const:rankf_sym8_unwt_pass -->16<!-- /const --> of 24 bases before weighting and all <!-- const:rankf_sym8_wt_pass -->24<!-- /const --> after weighting. Three isolated four-cycle matrices have rank three. These examples do not give a basis-selection theorem.

The final calculations evaluate a particular ideal Poisson model inspired by Ozols, two cofactor estimates and the [weighted transfer](../963_weighted_transfer/proof.md) constants. The model price exceeds 6/5 by a rational lower sum. It does not bound the actual sampling process. The cofactor estimate can use an even support bound $2\lfloor(d+1)/2\rfloor$ because a relation among odds has even support.

<details>
<summary>Additional values checked against the manifest</summary>

| Quantity | Value |
|---|---:|
| `gmax_d1` | <!-- const:gmax_d1 -->1<!-- /const --> |
| `gmax_d2` | <!-- const:gmax_d2 -->3<!-- /const --> |
| `gmax_d3` | <!-- const:gmax_d3 -->6<!-- /const --> |
| `gmax_d4` | <!-- const:gmax_d4 -->13<!-- /const --> |
| `gmax_d5` | <!-- const:gmax_d5 -->24<!-- /const --> |
| `gmax_odd_d1` | <!-- const:gmax_odd_d1 -->1<!-- /const --> |
| `gmax_odd_d2` | <!-- const:gmax_odd_d2 -->2<!-- /const --> |
| `gmax_odd_d3` | <!-- const:gmax_odd_d3 -->4<!-- /const --> |
| `gmax_odd_d4` | <!-- const:gmax_odd_d4 -->7<!-- /const --> |
| `gmax_odd_d5` | <!-- const:gmax_odd_d5 -->14<!-- /const --> |
| `prime41_min_cost_num` | <!-- const:prime41_min_cost_num -->45<!-- /const --> |
| `prime41_min_cost_den` | <!-- const:prime41_min_cost_den -->41<!-- /const --> |
| `hall_counterex_size` | <!-- const:hall_counterex_size -->7<!-- /const --> |
| `rankf_odd_d4_bad_rk` | <!-- const:rankf_odd_d4_bad_rk -->6<!-- /const --> |
| `rankf_p1_d6_maxsum_rk` | <!-- const:rankf_p1_d6_maxsum_rk -->20<!-- /const --> |
| `rankf_sym8_total_bases` | <!-- const:rankf_sym8_total_bases -->24<!-- /const --> |
| `cozuya_c1_ideal_poisson_lb_float` | <!-- const:cozuya_c1_ideal_poisson_lb_float -->1.2343<!-- /const --> |
| `cozuya_c1_ideal_poisson_exceeds` | <!-- const:cozuya_c1_ideal_poisson_exceeds -->6/5<!-- /const --> |
| `rigidity_d4_max` | <!-- const:rigidity_d4_max -->332<!-- /const --> |
| `rigidity_d5_max` | <!-- const:rigidity_d5_max -->20736<!-- /const --> |
| `transfer_d0` | <!-- const:transfer_d0 -->1152921504606846984<!-- /const --> |
| `transfer_final_ratio` | <!-- const:transfer_final_ratio -->4153/8320<!-- /const --> |

</details>
