# Gaussian comparison directly from Dirichlet energy

Continuous random paths are unnecessary for the Gaussian comparison theorem.
Use the energy space of **deterministic shifts** and a Gaussian linear-score
experiment. Observations may be coordinates or generalized functions. No
continuity or time parameter on the observation space enters the proof.

The new entry point is `OptimalQuadrature.CertifiedContinuumLeCam`.

## Model and exact identities

`GaussianEnergyModel H μ` consists of a linear score map `W` on a real inner
product space `H`, with

\[
 W(u)\sim N(0,\mathcal E(u)),\qquad \mathcal E(u)=\|u\|_H^2.
\]

Linearity implies the corresponding law for every difference and linear
combination. This describes an isonormal Gaussian experiment. Its normalized
likelihood is proved to be

\[
 L_u=\exp\{W(u)-\mathcal E(u)/2\}.
\]

The model's Gaussian-law field is explicit input, not a new axiom.
`LeCamGaussianRealization` now constructs every finite-dimensional standard
Gaussian model and the actual countable Gaussian sequence experiment.
`LeCamGaussianSequenceKernel` proves its projection and reconstruction laws.
The coordinate identification for the user's chosen Dirichlet space is still
required; see `LeCamGaussianSequenceRealization.md`.
In particular, it does not postulate a finite-energy Gaussian random element
with identity covariance in an infinite-dimensional `H`.

For a Dirichlet realization, `H` is the appropriate space of deterministic
potentials, with norm squared `∫ |∇u|²` after imposing boundary conditions or
quotienting zero-energy directions. The abstract Lean theorem applies once
that identification is supplied. A domain-specific Sobolev construction is
not hidden in the notation.

Lean proves the exact affinity and a statistical consequence:

\[
 \int\sqrt{L_uL_v}\,d\mu
       =e^{-\mathcal E(u-v)/8},\qquad
 \operatorname{TV}(P_u,P_v)\le r/2
       \quad\text{if }\mathcal E(u-v)\le r^2,\ r>0.
\]

`GaussianEnergyModel.affinity` proves the first identity.
`likelihoodError_le_energy_radius` proves the second using the square-root
likelihoods and their exact integrals. The error bound has no dimension factor
and no dependence on the total energy of `u` or `v`. The constant is a valid
upper bound, not a claim of optimality.

## Observation and reconstruction

Let `v_n(u)` be the resolved shift, and suppose its score depends measurably
only on an available observation `stat_n`. If

\[
 \sup_{u\in\Theta}\mathcal E(u-v_n(u))\le r_n^2,\qquad r_n\downarrow0,
\]

then `energy_randomizations_of_affinity` and
`uniform_energy_equivalence_of_affinity` prove two-way, uniform all-event
error at most `r_n/2`, tending to zero. Monotonicity of `r_n` is not required
by Lean, only positivity and convergence to zero.

The forward map is the observation. The reverse is the constructed reference
conditional kernel `μ(· | stat_n)`, independent of the parameter. Standard
Borel hypotheses ensure disintegration; these are measurable-space conditions,
not random-path regularity assumptions. The construction is noncomputable.

For the selected fixed bounded Lipschitz score ball, Lean proves the
deterministic coefficient estimate

\[
 \int_0^1|g(t)-g(\lfloor mt\rfloor/m)|^2\,dt\le R^2/m^2.
\]

`lipschitz_energy_randomizations` therefore gives **`R/(2m)`** in both
directions when this coefficient integral bounds the shift's residual energy
and the resolved score factors through the observation. Those two model
identifications remain explicit premises. This improves the earlier
`2 exp(R²) R/m` moment-based Gaussian estimate.

## Exact repayment and spectral truncation

If the resolved shift `v` is orthogonal to the residual `u−v`, Lean proves

\[
 \mathcal E(u)=\mathcal E(v)+\mathcal E(u-v),\qquad
 L_u=L_vL_{u-v}.
\]

This is the direct energy interpretation of borrowing a resolved Gaussian
calculation and repaying its unresolved contribution. It does not require a
BGK barrier-price correction. Statistical reconstruction still requires the
observable-score factorization and a uniform residual-energy estimate.

`LeCamSpectralEnergy` checks a concrete finite-support spectral calculation:

\[
 \sum_{k\ge0}(k+1)^4c_k^2\le R^2
 \quad\Longrightarrow\quad
 \sum_{k\ge N}(k+1)^2c_k^2\le {R^2\over(N+1)^2}.
\]

The bound is independent of the number of nonzero coefficients. Thus it
applies uniformly as the ambient finite dimension increases. The original lemma is for finitely supported sequences.
`gaussianSequence_spectral_randomizations` now proves the corresponding
statistical bound for arbitrary infinite sequences whose finite weighted
energy sums obey the common bound. Identification with a particular domain's eigenfunctions remains separate.

A bound on Dirichlet energy alone does **not** imply uniform decay of this
tail. The checked counterexample puts coefficient `1/(N+1)` in mode `N` and
zero elsewhere: its total energy and discarded energy are both one. This
distinguishes approximation of each fixed finite-energy shift from uniform
approximation over an entire infinite-dimensional energy ball. The additional
regularity in the selected Lipschitz ball is therefore substantive.

## Remaining connection to the conserved experiment

The Gaussian comparison is now an energy-space theorem; constructing continuous
Brownian paths is optional. To finish the intended conserved-to-continuum
equivalence, the remaining work is:

1. Identify the selected continuum score class with means in the constructed
   Gaussian sequence experiment and verify its compatible energy normalization.
   The target probability measure and coordinate reconstruction are now proved.
2. Establish sample-uniform conserved-score moments and approximation in the
   compatible energy normalization.
3. Instantiate the proved `discrete_gaussianSequence_uniform_limit` assembly
   with the conserved model, finite bridge whitening, and a valid block schedule
   or two-stage limit.

The new results do not claim that these model-specific steps are completed.
