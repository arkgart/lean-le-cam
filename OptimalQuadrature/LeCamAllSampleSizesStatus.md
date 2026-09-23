# All sample sizes and numerical thresholds: checked status

The requested target is a fixed score radius **R = 1** and event/TV error
**at most 0.05**.

The previous end-to-end theorem remains valid on its certified balanced
diagonal design. It has **not** been strengthened here to an all-N continuum
theorem. No practical sample-size threshold is asserted.

## A proved obstruction in the current upper bound

The published moment constant is exactly

$$
 C_1=\frac{\pi}{2}\exp(89/4).
$$

Consequently, the score-discretization term alone is

$$
 \operatorname{continuumScoreError}(1,j)=\frac{6C_1^2}{2^j}.
$$

The new Lean theorem **five_percent_budget_requires_sextillion_blocks** proves

$$
 \operatorname{fullContinuumBudget}(1,j)\le 1/20
 \quad\Longrightarrow\quad 2^j>10^{21}.
$$

This is an obstruction to obtaining a practical threshold **from this
particular upper bound**. It is not a lower bound on the true statistical
distance and does not show that the statistical approximation requires
astronomical data.

The exact-rational audit sharpens the numerical obstruction:

| Quantity | Value, rounded for display |
|---|---:|
| C₁ | 7,230,562,748.505923 |
| 6 C₁² | 3.136862259604892 × 10²⁰ |
| Blocks required by the score term alone at 5% | > 6.273724519209783 × 10²¹ |
| First dyadic resolution passing the full published budget | j = 73 |
| Blocks at that resolution | 9,444,732,965,739,290,427,392 |
| Published budget at j = 73 | 0.04672633457456246 |

The blocks are not individual observations: each block still needs its
own large sample size from the existential finite-approximation schedule.
Thus j = 73 is **not** a practical N threshold.

Run:

    python3 scripts/lecam/threshold_audit.py --radius 1 --error 0.05 \
      --output OptimalQuadrature/LeCamThresholdAudit.json

The script uses exact rational alternating-series bounds for the Machin
formula for π and exact rational positive Taylor/geometric-tail bounds for
exp. Decimal rounding is used only for display. The Python audit is distinct
from the Lean proof; the coarser 10²¹ obstruction is checked in Lean.

## What is proved for every integer N

[LeCamArbitrarySampleDesign.lean](LeCamArbitrarySampleDesign.lean) constructs

$$
 n_i=\left\lfloor N/M\right\rfloor+
       \mathbf1\{i<N\bmod M\},\qquad M=m+1.
$$

Lean proves:

- the block sizes sum exactly to N;
- each size is floor(N/M) or floor(N/M)+1;
- every block is nonempty when N ≥ M;
- every conserved total K ≤ N has an actual binary configuration;
- the normalized block weights satisfy |nᵢ/N − 1/M| ≤ 1/N;
- with K = floor(N/2) and N ≥ 2, K/N lies in [1/3, 1/2].

Exact half occupancy is unavailable for odd N. The all-integer model must use
a convention such as K = floor(N/2); the feasibility of that convention is
proved here. This arithmetic does not establish statistical equivalence.

## Remaining mathematical work

The all-N extension must transport the unequal variance weights to the same
fixed continuum coordinates, account for the global fine-grid positions,
and verify the finite local-limit inequalities on an all-N schedule.

A practical numerical result additionally needs substantially sharper
likelihood/score-discretization constants. The current coefficient 6 C₁² is
already enough to make the published bound unusable, regardless of how the
sample-size schedule is filled in. The dimension-dependent factor in the
finite Gaussian estimate is another potential source of large constants.

Neither an existential schedule nor a numerical simulation can discharge
these proof obligations. The earlier balanced-design theorem and its scope
are documented in [LeCamFullContinuum.md](LeCamFullContinuum.md).


## Practical likelihood update

The central normalizer multiplier is now removed in
`conserved_tilted_global_sharp`, including both whitened randomization
directions. A separate exact partition-sum criterion certifies the
score-discretization error for individual conserved designs; radius-one
examples at N=64, 256, and 1024 already give less than 5% with four cells.
These are pointwise likelihood bounds, not full uniform continuum thresholds.
See [LeCamPracticalLikelihood.md](LeCamPracticalLikelihood.md) for the proofs,
numerical results, and interval-evaluator trust boundary.
