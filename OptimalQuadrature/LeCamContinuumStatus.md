# Uniform score discretization: proved results and remaining model connection

**Updated route:** the continuum comparison can be formulated directly in the
Dirichlet energy space, without a continuous random-path model. See
`LeCamDirichletEnergy.md` for the exact Gaussian affinity identity, the improved
residual-energy error bound, and the selected Lipschitz-ball rate `R/(2m)`.
The Gaussian bridge formulation below remains a valid alternative.

The selected parameter class is one **fixed bounded Lipschitz ball**:

\[
\mathcal G_R=\{g:[0,1]\to\mathbb R:
 |g(t)|\le R,\quad |g(t)-g(s)|\le R|t-s|\},\qquad R>0.
\]

Lean represents these as functions on the real line with the two bounds required
on `[0,1]`. Values outside that interval do not enter the estimates.

**The balanced-design conserved-binary-to-continuum theorem is now proved.**
See [LeCamFullContinuum.md](LeCamFullContinuum.md) and
`full_continuum_leCam_equivalence`. The proof uses actual individual-site
scores, exact regrouping and binary reconstruction, integral dyadic coordinates,
exact centered L2 energy, uniform Gaussian tails, and a verified existential
diagonal schedule at conservation fraction 1/2.

The older path-realization discussion below describes the alternative route
and its historical obligations. Those assumptions are not premises of the new
direct-energy theorem. Results for arbitrary conservation fractions or every
sample size are outside its stated scope.


The countable Gaussian sequence experiment and its explicit finite-coordinate
reconstruction are now constructed, with all-event residual-energy error and
a controlled-band cosecant repayment. The two-way discrete composition theorem
is proved, conditional on its finite comparison and energy premises. See
`LeCamGaussianSequenceRealization.md` for this path-free realization.
The older Gaussian score-law theorem below is retained as an alternative; its
score-law identities remain explicit inputs. No Brownian path construction is
required by the sequence route.

Import `OptimalQuadrature.CertifiedContinuumLeCam`, or the larger
`OptimalQuadrature.CertifiedLeCam`. All new results are included in the latter's
compiler and transitive axiom audit.

## Exact theorem

Write `g_m(t) = g(floor(m*t)/m)` and

\[
v(f)=\int_0^1 f^2-\left(\int_0^1 f\right)^2.
\]

The Lean variance definition uses the nonnegative part of this expression.
For square-integrable coefficients on the unit interval the expression is
nonnegative, as expected for a bridge score.

Let `μ` be a probability measure on a nonempty standard Borel space `Ω`,
`stat_m : Ω → Y` a measurable observation, `S_g` the full score, and `T_m,g`
a measurable score on the observation space. The theorem requires the three
Gaussian pushforward identities, for every `g` and positive `m`:

\[
 S_g\sim N(0,v(g)),\qquad
 T_{m,g}\circ\mathrm{stat}_m\sim N(0,v(g_m)),\qquad
 S_g-T_{m,g}\circ\mathrm{stat}_m\sim N(0,v(g-g_m)).
\]

The third identity is a joint-model requirement: separate Gaussian marginals
alone do not imply it. These identities must be established for the intended
path model and grid observation before applying the theorem to that model.

Define the normalized exponential laws

\[
 dP_g={e^{S_g}\over\int e^{S_g}\,d\mu}\,d\mu,\qquad
 dQ_{m,g}={e^{T_{m,g}}\over\int e^{T_{m,g}}\,d(\mu\circ\mathrm{stat}_m^{-1})}
       \,d(\mu\circ\mathrm{stat}_m^{-1}).
\]

`gaussian_grid_randomizations` proves, with a single reference conditional
kernel `K_m(y,·) = μ(· | stat_m=y)` independent of `g`,

\[
 \sup_{g\in\mathcal G_R}\sup_A
 |(P_g\circ\mathrm{stat}_m^{-1})(A)-Q_{m,g}(A)|
 \le {2e^{R^2}R\over m},
\]
\[
 \sup_{g\in\mathcal G_R}\sup_B
 |(Q_{m,g}K_m)(B)-P_g(B)|
 \le {2e^{R^2}R\over m}.
\]

Here the suprema express the theorem's universal quantifiers over scores and
measurable events. `EventError` is the all-measurable-event formulation of TV;
the new measure-level result does not use the finite-space `distance`
definition. `gaussian_grid_uniform_equivalence` proves convergence in both
directions with a threshold independent of the score and event.

## What is derived

1. `LipschitzScoreBall.grid_error` and `grid_square_integral_le` prove
   `|g-g_m| ≤ R/m` and `∫(g-g_m)² ≤ R²/m²`. The discrete variation of sampled
   coefficients is also at most `R`, connecting to the previous bridge-score
   summation-by-parts engine.
2. The Gaussian score-law identities imply the score mean-square bound and
   uniform exponential moments. The existing normalized-likelihood theorem
   then yields the stated rate.
3. `referenceReconstruction` is constructed using standard-Borel
   disintegration of the joint reference law of `(stat, id)`. It is a genuine
   Markov kernel. `referenceReconstruction_weighted` proves exact reconstruction
   for every nonnegative measurable weight depending only on the statistic.
4. `density_event_error` transfers the half-L1 likelihood estimate to every
   measurable event, with the factor one half justified by equality of total
   masses. `statistic_likelihood_randomizations` proves the general two-way
   transfer from score error, independently of Gaussian specialization.

The kernel is noncomputably constructed. An executable within-cell Brownian
bridge simulator and its identification with this conditional law are not
part of these results.

## What “borrow, compute, repay” can rigorously mean

`LeCamScoreCorrection` proves the exact score identity

\[
 S=(T+C)+\underbrace{(S-T-C)}_{\text{remaining error}}.
\]

`corrected_likelihood_bound` controls the normalized likelihood error from the
mean-square size of this remaining error, provided the stated exponential
moment hypotheses hold. An actual correction `C` must be measurable from the
available observation to give an implementable observation-based procedure;
the general correction lemma itself does not assert that property.

`likelihood_add_const` proves that a deterministic scalar score correction
cancels exactly upon normalization. A BGK barrier displacement changes a
path-dependent event; it is not equivalent to adding a scalar to a score.

`LeCamCosecantCorrection` proves the exact finite telescope

\[
 2^r\sin(x/2^r)\prod_{j=0}^{r-1}\cos(x/2^{j+1})=\sin x.
\]

It also proves `x/sin(x) > 1` for `0 < x < π`, and that this value cannot be a
probability average of a test bounded above by one. Thus an amplifying inverse
multiplier cannot simply be declared to be a statistical randomization.
This is a precise positivity limitation, not a claim that every possible
kernel construction using spectral information is impossible.

## A formal limitation of barrier-only control

`LeCamBarrierObstruction` uses two six-step paths

```
0  1  2  1  0  1  0
0  1  0  1  2  1  0
```

Each has three `+1` and three `−1` increments, minimum zero, maximum two, and
terminal value zero. On this **two-path sample space**, quadratic deterministic
scores `g(t)=±(9/2)log(3)t²` belong to the single ball `R=9|log(3)|`.
Their exponential tilts have probabilities `(3/4,1/4)` and `(1/4,3/4)`.

All payoffs of a deterministically shifted maximum agree. Nevertheless,
`barrierBlind_reconstruction_lower_bound` proves that every parameter-independent
kernel from the common statistic incurs TV error at least `1/4` for one of
these parameters. This disproves the inference from perfect barrier-payoff
agreement to full statistical equivalence. It is **not** a counterexample to
the proposed asymptotic conserved/Gaussian equivalence or a claim about the
uniform law on the entire six-step conservation fiber.

## Source scope

The supplied dissertation, printed pages 127–128, explicitly labels its
diffusion continuity correction as imported and the uniform spectral-edge
argument as open. The finite-conservation document, Remark C.2, distinguishes
the sampled-maximum expectation expansion from a uniform barrier-distribution
shift. Neither statement supplies a bound for all likelihoods or all events.

The original [Broadie–Glasserman–Kou theorem](https://www.columbia.edu/~mnb2/broadie/Assets/bgk_mf.pdf)
is a continuity correction for specified discretely monitored barrier-option
prices under its model assumptions. It does not establish a two-way
randomization bound for arbitrary path-score experiments.

## Remaining proof obligations

1. Identify the selected Lipschitz scores and conservation normalization with
   the constructed Gaussian sequence means and finite bridge whitening. The
   countable target and its projection/reconstruction kernels are now realized.
2. Connect the actual conserved covariance and uniform Lipschitz-score
   discretization to the measure-level likelihood interface. The exponential
   moment obstruction is now removed: `LeCamUniformConservedMoments` proves a
   sample-uniform budget for bounded normalized scores of the actual conserved
   count law, by retaining the tilted conditioning probability and bounding it
   with Fourier anti-concentration. The older penalty-based estimate remains
   available but is no longer the strongest moment result.
3. Verify a block schedule or a two-stage limit in the numerical regime of the
   existing finite-block comparison, then instantiate the now-proved
   `discrete_gaussianSequence_uniform_limit` composition theorem.

These obligations are recorded in `CertifiedLeCamVerification.json`. No BGK
remainder, spectral-edge estimate, Brownian score identity, or continuum
equivalence is introduced as an axiom.
