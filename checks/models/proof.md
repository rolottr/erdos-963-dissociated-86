# Arithmetic for candidate sampling estimates

The [verifier](verify_963.py) evaluates the Abel sum in its single-block model with an explicit tail bound. Each root upper bound is checked by integer powering. For $(\alpha,C)=(283/200,1),(2,2),(2,37/20)$ the computed bounds are less than one. The first is approximately <!-- const:I_HALF_DYADIC_UPPER -->0.994958<!-- /const -->.

It also tests a two-rounding cost model, checking quadratic majorants with rational arithmetic. The reported sum is approximately <!-- const:SEC28_BOT_BUDGET -->0.965833<!-- /const -->. The last budget test samples selected exponents using the Alexeev and Ozols modulus estimates. The base exponents, sampled corners and differences in the manifest are model parameters and diagnostics. There is no proof here that the sampling model implies a theorem on arbitrary sets, or that those samples cover all exponents. No improved universal threshold is claimed. See [prior work](../../PRIOR_WORK.md).

The final subset-sum tests reproduce the small positive cases and the known 13- and 24-element examples.

<details>
<summary>Additional values checked against the manifest</summary>

| Quantity | Value |
|---|---:|
| `EXP_DIFFERENCE_BITS_ERDOS1B` | <!-- const:EXP_DIFFERENCE_BITS_ERDOS1B -->131<!-- /const --> |
| `EXP_DIFFERENCE_BITS_OZOLS` | <!-- const:EXP_DIFFERENCE_BITS_OZOLS -->129<!-- /const --> |
| `I_DYADIC_C185_UPPER` | <!-- const:I_DYADIC_C185_UPPER -->0.996900<!-- /const --> |
| `I_DYADIC_C2_UPPER` | <!-- const:I_DYADIC_C2_UPPER -->0.937919<!-- /const --> |
| `KRAFT_SETS_CHECKED` | <!-- const:KRAFT_SETS_CHECKED -->4<!-- /const --> |
| `PARTS_II_ERDOS1B_EXP` | <!-- const:PARTS_II_ERDOS1B_EXP -->32<!-- /const --> |
| `PARTS_II_ERDOS1B_H0` | <!-- const:PARTS_II_ERDOS1B_H0 -->4,294,967,296<!-- /const --> |
| `PARTS_II_ERDOS1B_MAX_BUDGET` | <!-- const:PARTS_II_ERDOS1B_MAX_BUDGET -->0.99325<!-- /const --> |
| `PARTS_II_ERDOS1B_MIN_CEFF` | <!-- const:PARTS_II_ERDOS1B_MIN_CEFF -->10.229<!-- /const --> |
| `PARTS_II_OZOLS_EXP` | <!-- const:PARTS_II_OZOLS_EXP -->34<!-- /const --> |
| `PARTS_II_OZOLS_H0` | <!-- const:PARTS_II_OZOLS_H0 -->17,179,869,184<!-- /const --> |
| `SEC28_EARLY_COST` | <!-- const:SEC28_EARLY_COST -->0.466233<!-- /const --> |
| `SEC28_TERM_COST` | <!-- const:SEC28_TERM_COST -->0.499600<!-- /const --> |
| `TRACK1_S13_SIZE` | <!-- const:TRACK1_S13_SIZE -->13<!-- /const --> |
| `TRACK1_S24_SIZE` | <!-- const:TRACK1_S24_SIZE -->24<!-- /const --> |
| `VARIANTS_POS_ERDOS1B_EXP` | <!-- const:VARIANTS_POS_ERDOS1B_EXP -->29<!-- /const --> |
| `VARIANTS_POS_ERDOS1B_H0` | <!-- const:VARIANTS_POS_ERDOS1B_H0 -->536,870,912<!-- /const --> |
| `VARIANTS_POS_OZOLS_EXP` | <!-- const:VARIANTS_POS_OZOLS_EXP -->31<!-- /const --> |
| `VARIANTS_POS_OZOLS_H0` | <!-- const:VARIANTS_POS_OZOLS_H0 -->2,147,483,648<!-- /const --> |

</details>
