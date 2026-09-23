# Actual Gaussian reconstruction and cosecant repayment

The Gaussian target is now a constructed probability measure on `ℝ^ℕ`:

\[
Q_u=\bigotimes_{k\ge0}N(u_k,1).
\]

No continuous-path model, hypothetical infinite-dimensional Gaussian density,
or assumed Gaussian score law is used to construct this target. The observation
is an infinite coordinate sequence; it is not asserted to have finite energy.
The energy condition concerns differences of deterministic means.

## Checked results

- `LeCamGaussianRealization`: actual finite-dimensional standard Gaussian energy
  models, the countable product `gaussianSequence`, all finite marginals,
  coordinate independence, and coordinate-translation identification.
- `LeCamFiniteGaussianShift`: completing the square identifies the normalized
  energy likelihood exactly with a product of shifted Gaussians.
- `LeCamCylinderExtension`: a common error bound on every finite-coordinate
  marginal implies the same bound for **every measurable event** of the product.
  The proof approximates measurable sets by the cylinder ring using the sum of
  the two finite measures; it does not assume cylinder convergence implies TV.
- `LeCamGaussianSequenceEnergy`: if every finite sum of `(u_k-v_k)^2` is at most
  `r²`, then `EventError Q_u Q_v (r/2)`. A summable-energy corollary is included.
- `LeCamGaussianSequenceKernel`: `gaussianFillKernel I` keeps observed coordinates
  in `I` and fills the complement with independent standard Gaussians. It is a
  Markov kernel independent of `u`, and its output law is exactly `Q_(1_I u)`.
  Projection to `I` is exact. Reconstruction costs at most `r/2` when the
  discarded energy is bounded by `r²`.
- `LeCamEventProduct`: adding independent noise and measurable postprocessing
  preserves all-event error. This proves contraction for the filling kernel.

In particular, the condition

\[
\sum_{k\in S}(k+1)^2u_k^2\le R^2\quad\text{for every finite }S
\]

gives reconstruction error `R/(2(N+1))` from coordinates `k<N`. Infinitely many
nonzero coefficients are allowed. If `u_k=(k+1)c_k`, this is a fourth-order bound
on `c`; identifying `c` with a domain's eigenfunction coefficients is still a
separate analytic step.

## Cosecant correction

`inverseSinc x` is `x/sin x` away from zero and one at zero. Lean proves

\[
|\operatorname{inverseSinc}(x)-1|\le x^2,\qquad |x|\le1.
\]

For retained modes `I`, define `v_k=u_k inverseSinc(hω_k)` and set other means
to zero. If `|hω_k|≤1` on `I` and

\[
\sum_{k\in I}\omega_k^4u_k^2\le C^2,
\]

then `cosecant_gaussian_repayment` proves

\[
\operatorname{TV}(Q_v,Q_{1_Iu})\le h^2 C/2.
\]

The correction acts on deterministic means. The probability kernel remains
ordinary coordinate assembly with independent Gaussian noise. This avoids
mistaking an amplifying inverse Fourier/Mellin multiplier for a Markov kernel.
The controlled-band condition is essential; no estimate across sine poles is
claimed. The additional fourth-order energy assumption is not deduced from a
bare Dirichlet-energy bound or the selected Lipschitz ball.

`corrected_finite_to_gaussianSequence` combines an explicit finite comparison
error `ε`, this correction, and a discarded-energy bound `r²`:

\[
\operatorname{TV}(P K_I,Q_u)\le\varepsilon+\frac{r+h^2C}{2}.
\]

Its finite comparison premise is visible in the theorem. It is not supplied as
an axiom or proved for the conserved count experiment by renaming its error.

## Borrow regularity only below the cutoff

`LeCamCosecantSpectralSchedule` removes the global fourth-order requirement
from the scheduled correction. On `|hω|≤1`, the squared correction residual
is bounded by `h² ω² u²`. Thus a second-order weighted energy bound suffices
on the retained band.

For `ω_k=k+1`, retain `k<N` and choose `h=1/(N+1)`. From the single condition

\[
\sum_{k\in S}(k+1)^2u_k^2\le R^2\quad\text{for every finite }S,
\]

Lean proves that the cosecant-corrected, truncated Gaussian law differs from
`Q_u` by at most **`R/(N+1)`**, uniformly over that entire class. Half of this
budget bounds the correction and half bounds omitted coordinates.
`cosecant_spectral_uniform_limit` proves convergence with a common threshold.

`finite_to_gaussianSequence_cosecant_schedule` gives the actual reconstruction
bound **`ε + R/(N+1)`** when the finite input law has a verified error `ε`
relative to the corrected finite Gaussian product. This is the precise finite
band interpretation of borrowing higher spectral regularity and repaying from
the original weighted energy. Identifying the selected continuum Lipschitz
scores with these coefficients remains a separate obligation.

## Two-way discrete assembly

`discrete_gaussianSequence_randomizations` takes a randomized finite encoder
`J` and measurable decoder `D` satisfying `(P J) D=P`, a finite Gaussian
comparison with error `ε`, and a discarded-energy bound `r²`. It proves:

- forward reconstruction `P J K_I` differs from `Q_u` by at most `ε+r/2`;
- reverse observation `Q_u` restricted to `I`, then decoded by `D`, differs
  from `P` by at most `ε`.

`discrete_gaussianSequence_uniform_limit` quantifies over a common parameter
class, allows the discrete observation space to change with sample size,
and proves uniform two-way convergence when the finite comparison errors
and discarded-energy radii tend to zero. The kernels and decoder are independent
of that parameter. Their actual choice and the uniform finite comparison remain
explicit inputs for this assembly theorem.

## What is still not complete

The full conserved-binary experiment on the selected bounded Lipschitz score
ball has **not** been instantiated in this theorem. Remaining work includes:

1. Identify that score class with compatible Gaussian coordinate means and
   finite bridge whitening, retaining the conservation normalization.
2. Prove the sample-uniform conserved-score exponential moments and coefficient
   discretization estimate. The existing moment bound divides by the
   conditioning mass and therefore carries a sample-size penalty.
3. Discharge the numerical hypotheses of the finite-block comparison along a
   common schedule and feed its bound into the assembly theorem.

The existing `PentagonKondratevSubtraction` results concern corner-operator
residuals and accept a Schwartz residual representation as data. They do not
prove that a conserved-count likelihood has such a residual. This implementation
proves a controlled-band cosecant repayment, not a Mellin contour-shift or BGK
uniform likelihood remainder theorem. Applying the Mellin results here still
requires the model-specific residual estimate.

All results are included in `CertifiedLeCam`, its clean compilation script,
source-hash report, and transitive axiom audit.
