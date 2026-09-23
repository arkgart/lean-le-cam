# Sharp Gaussian continuum reconstruction

For radius `R > 0`, the parameter space is the existing `LipschitzScoreBall R`:
real scores on `[0,1]` with absolute value and Lipschitz constant at most `R`.
The target is the actual infinite Gaussian product with mean
`continuumScoreCoordinates hR g`; the conserved constant mode is zero.
At resolution `j`, the observation retains the first `M = dyadicDim j = 2^j`
coordinates. The same parameter-independent reconstruction kernel must work
for every score.

Write

\[
r_M=\frac{R}{\sqrt{12}\,M},\qquad
F(r)=\mathbb P\{-r/2<Z\le r/2\}=2\Phi(r/2)-1.
\]

## Exact error of the explicit kernel

`continuum_gaussianFill_exact` proves, for every real error budget `ε`,

\[
\bigl[\forall g,\ \operatorname{TV}(K_M G_{g,M},G_g)\le\varepsilon\bigr]
\quad\Longleftrightarrow\quad F(r_M)\le\varepsilon.
\]

Here `K_M` is the existing `gaussianFillKernel`, which preserves the observed
coordinates and fills the remainder with independent standard Gaussian noise.
The formal statement uses `EventError`, quantifying over **every measurable
event** of the infinite product space. This iff specifies the exact worst-case
error without depending on a choice of notation for a supremum of event errors.

## Minimax error over all reconstruction kernels

`continuumMinimaxError` is the infimum of achievable uniform real error budgets,
with an existential quantifier over **all Markov kernels** from this fixed finite
observation space to the infinite sequence space. It is not an infimum restricted
to Gaussian, linear, or noise-fill kernels.

`continuum_minimax_sandwich` proves

\[
\tfrac12 F(2r_M)\le\delta_M\le F(r_M).
\]

`continuum_minimax_asymptotic_constant` proves the actual filter limit

\[
\lim_{j\to\infty}2^j\delta_{2^j}=\frac{R}{\sqrt{24\pi}}.
\]

This establishes the sharp leading constant. It does **not** identify the exact
finite-resolution minimax error or assert that noise filling is exactly minimax
at each finite resolution.

## Proof components

* `LeCamSharpContinuumEnergy`: translated half-cell pairing improves the Haar
  detail bound; the energy ledger yields `R^2/(12*M^2)` on every finite subset of
  omitted coordinates.
* `LeCamSharpGaussianTV`: a likelihood-ratio threshold attains half the density
  L1 distance; Gaussian standardization gives the exact finite-dimensional
  error. Cylinder extension and summable energy give the exact infinite-product
  formula. `gaussianTVProfile_cdf` identifies the interval-mass profile with the
  standard-normal CDF expression.
* `LeCamSharpGaussianProfile`: explicit bounds
  `r*c*exp(-r^2/8) ≤ F(r) ≤ r*c`, where `c = 1/sqrt(2*pi)`, prove the asymptotic
  constant by squeezing.
* `LeCamSharpZigzag`: repeated folding constructs an actual continuous score
  with slope magnitude `R` in each cell, zero cell means, and energy exactly
  `R^2/(12*M^2)`. Both signs belong to the parameter class. Their retained laws
  agree; the full Gaussian laws differ by twice the omitted mean.
* `LeCamSharpContinuumMinimax`: assembles the upper bound, sharpness witness,
  all-kernel two-point lower bound, and minimax limit.

The lower bound uses equality of the **whole observed probability laws**, so
arbitrary randomized processing cannot distinguish the two signs. No assumption
that reconstruction preserves the retained coordinates is imposed on competing
kernels.

## Scope

These results concern the Gaussian continuum reconstruction stage. The
discrete conserved-binary-to-Gaussian approximation remains a separate error
term. The minimax theorem fixes the dyadic observation scheme; it does not
optimize the choice of measurements or claim a bound for every possible
`M`-dimensional observation. The count `M` includes the constant coordinate,
whose law is parameter-independent and which can be generated as fresh noise.

Lean checks the analytic statements, not floating-point evaluations of the CDF.
The proof permits only the project's standard axioms `propext`,
`Classical.choice`, and `Quot.sound`.
