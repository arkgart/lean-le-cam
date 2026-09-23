> **Completed extension:** [LeCamFullContinuum.md](LeCamFullContinuum.md)
> now discharges the continuum-coordinate, uniform-tail, fine-site grouping,
> and schedule obligations discussed below, for the specified balanced
> diagonal design and fixed Lipschitz ball. This document records the earlier
> finite-assembly stage.

# Conserved scores, exact whitening, and statistical assembly

Import `OptimalQuadrature.LeCamWhitenedSequenceAssembly`, or the package entry
point `OptimalQuadrature.CertifiedLeCam`.

The finite-design connection is now proved for the actual conserved count law.
The infinite-sequence connection has explicit continuum mean and tail-energy
premises. **Uniform equivalence of the original fine-site binary experiment
with one fixed continuum experiment is still not established.**

## Actual score discretization

Let `n_i` be block sizes, `N = sum n_i`, `0 < K < N`, `p = K/N`,
`q = 1-p`, and `pq >= d > 0`. Under uniform sampling with exactly `K`
successes, let `C_i` denote the block counts and put

```
S_a(C) = sum_i a_i (C_i - n_i p) / sqrt(N p q).
M(A,d) = (pi/2) exp(4 A^2/d + 1/4 + 3 A/sqrt(d)).
```

For `|a_i|, |b_i| <= A` and `|a_i-b_i| <= eta`, `eta > 0`, Lean proves

```
E (S_a - S_b)^2 <= 2 M(1,d) eta^2
TV(P_a, P_b) <= M(A,d) eta (M(1,d) + 2 M(A,d)),
```

where `P_a` and `P_b` are the **normalized exponential tilts of the actual
conserved count law**. The constants do not depend on population or block
count. They are deliberately conservative, not asserted to be sharp.

The proof rescales the coefficient residual and uses the previously proved
population-uniform exponential moments. Reverse exponential moments control
the normalizer through `Z(S) Z(-S) >= 1`; no assumed covariance formula or
centering certificate is needed.

For the fixed bounded Lipschitz ball of radius `A > 0`, grid sampling at mesh
`1/j` gives `eta = A/j`. `conserved_lipschitz_grid_tv` proves this specialization;
`conserved_score_budget_tendsto` proves that the common budget tends to zero.
The estimates also apply to unit-size blocks, retaining individual binary
coordinates. Regrouping those fine coordinates into a particular sequence of
coarse block designs is a separate model identification step.

## Whitening the law and the likelihood

For positive variances `v_i`, write `V = sum v_i`. A bridge observation consists
of its first `m` coordinates, with the last coordinate recovered from the
zero-sum constraint. Restore independent `Z ~ N(0,V)` and set

```
Y_i = (zeroSumLift(x)_i + (v_i/V) Z) / sqrt(v_i).
```

This is the explicit measurable equivalence `bridgeWhitening`. Lean proves
its output law is independent standard Gaussians. For every exponential
bridge score `sum t_i x_i`, it proves the stronger exact law

```
Y_i independently ~ N(u_i, 1)
u_i = sqrt(v_i) (t_i - sum_j v_j t_j / V).
```

The transformation and auxiliary-noise distribution do not depend on `t`.
The added total direction carries zero signal:
`sum sqrt(v_i) u_i = 0`. The deterministic inverse `bridgeUnwhiten` recovers
the tilted bridge exactly. This is a distributional identity, not only a
covariance computation.

For normalized coefficients `t_i = a_i/sqrt(V)`, Lean also proves

```
sum u_i^2 = sum (v_i/V) (a_i - weightedMean(a))^2,
TV(G_a, G_b) <= eta/2          when max_i |a_i-b_i| <= eta.
```

`blockVariances_total` and `normalizedBridgeMean_block` identify this `V`
with the actual count normalization `N p q` for `v_i = n_i p q`.

## Finite final assembly

The forward kernel performs free-count jitter, subtraction of the known
count center, restoration of independent Gaussian total noise, and whitening.
The reverse map unwhitens, restores the count center, rounds, and decodes a
feasible count vector. A fixed feasible default handles points outside feasible
cells. `whitenedCountKernel_decode` proves exact reconstruction after the
forward kernel for every input count law.

`conserved_whitened_gaussian` combines the previously proved uniform tilted
local limit with these maps. It has **only the explicit finite numerical design
conditions** of `conserved_tilted_global`; no Gaussian approximation, coverage,
normalizer, tail, or whitening identity is assumed. Both statistical directions
have error at most its `uniformTiltError` budget.

`conserved_lipschitz_whitened_gaussian` also performs score discretization.
For the original count-score law and the Gaussian target for its grid score,
it proves forward error `delta + epsilon` and reverse error `epsilon + delta`,
uniformly for the chosen Lipschitz ball. Here `delta` is the score budget above
and `epsilon` is the explicit local-limit budget. The design inequalities and
`A/sqrt(Npq) <= B` are independent of the score.

`lawMeasure_bind_eventError` proves that the finite score TV estimate contracts
under arbitrary measure-valued Markov kernels, closing the finite-table to
continuous-measure interface.

## Infinite sequence connection and its boundary

`whitenedCount_gaussianSequence` reindexes the actual whitening output as a
finite prefix and invokes the constructed independent-noise filling kernel.
Its exact decoder is proved, not an input. `conserved_score_gaussianSequence`
additionally inserts the actual conserved score estimate, giving

```
forward error <= delta + epsilon + r/2
reverse error <= epsilon + delta.
```

These sequence theorems still require:

1. Identification of the chosen continuum sequence mean on the retained prefix
   with the actual whitened block means (`hmean`).
2. An omitted-coordinate energy bound `sum_tail u_i^2 <= r^2` (`htail`).
3. A local-limit density bound (`herr`), discharged for the conserved model by
   `conserved_tilted_global` under its explicit numerical design conditions.

For a full continuum equivalence, one must still choose compatible growing
coordinates and block designs, prove the uniform energy identification and
vanishing tails for the fixed Lipschitz class, and verify a joint or two-stage
schedule for the finite numerical regime. Whitening coordinates for different
block designs cannot simply be declared prefixes of the same infinite mean
sequence. No continuous random-path model is required for those remaining
steps.

## Source map

| Module | Contribution |
|---|---|
| `LeCamFiniteScoreStability` | Normalized finite likelihood bound without centering |
| `LeCamConservedScoreDiscretization` | Actual conserved score L2 and TV bounds; Lipschitz specialization |
| `LeCamBridgeWhitening` | Explicit measurable equivalence, exact tilted laws, conserved mode |
| `LeCamWhitenedScoreEnergy` | Weighted centered energy and Gaussian score-error bound |
| `LeCamWhitenedBlockAssembly` | Actual kernels, exact decode, numerical-regime two-way Gaussian theorem |
| `LeCamFiniteMeasureStability` | TV contraction from finite laws into arbitrary measurable spaces |
| `LeCamScoreGaussianAssembly` | Vanishing score budget and combined Lipschitz finite-design theorem |
| `LeCamWhitenedSequenceAssembly` | Actual count kernels connected to infinite Gaussian reconstruction |

All modules are included in `scripts/check_certified_lecam.py`, which compiles
the package and audits every named public declaration for transitive axioms.
