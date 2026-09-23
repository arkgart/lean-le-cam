# Checked complex-analytic core for conserved-to-Gaussian comparison

Entry point: `OptimalQuadrature.CertifiedLeCam`.
Verification: `python3 scripts/check_certified_lecam.py`.

This addition proves a sample-uniform exponential-moment estimate for the
actual conserved count law and a concrete fractional-renormalization estimate
for the Bernoulli logarithm. It does not yet instantiate the final continuum
Le Cam theorem for the selected Lipschitz class.

## 1. Actual conserved scores: a uniform bound

Take blocks of sizes `n_i`, total `N=sum n_i`, and exactly `K` occupied sites,
with `0<K<N`. Set `p=K/N`, `q=1-p`. The existing `conservedCountLaw n K`
has its mass and normalization proved by counting binary configurations.

For block coefficients `t_i`, put

    S_t(k) = sum_i t_i (k_i-n_i p).

`conserved_exponential_moment_population_uniform` proves

    E exp(S_t) <= (pi/2) exp(E + 1/4 + 3b/2)

whenever `|t_i|<=b` and `sum_i n_i t_i^2<=E`.
The bound has no population-size factor and assumes no local-limit theorem.

`conserved_normalized_score_moment` specializes this to

    S_a(k) = sum_i a_i (k_i-n_i p)/sqrt(Npq).

If `|a_i|<=A`, `|u|<=T`, and `pq>=d>0`, it proves

    E exp(u S_a)
      <= (pi/2) exp((TA)^2/d + 1/4 + 3TA/(2 sqrt d)).

This holds for every feasible interior population, every block partition, and
every bounded coefficient profile. There is no small-tilt restriction and no
asymptotic hypothesis. The constants are looser than the earlier handwritten
proposal: the formal proof uses a global `exp(t^2)` Bernoulli bound and the
elementary variance stability factor `exp(-3b)`.

The proof retains the numerator conditioning probability. With

    Z_i = p exp(q t_i) + q exp(-p t_i),
    r_i = p exp(q t_i)/Z_i,
    s_i = q exp(-p t_i)/Z_i,

the exact identity is

    E exp(S_t) = (product_i Z_i^n_i)
                 * independentFiberMass(n,K,r,s)/conditioningMass(n,K,p,q).

Here `r_i+s_i=1`, with both strictly positive. The fiber mass is the actual
sum of independent binomial masses over all feasible conserved counts.

For `V=sum_i n_i r_i(1-r_i)`, the exact chord identity and the global Fourier
bound yield

    |product_i (1-r_i+r_i exp(i theta))^n_i|
      <= exp(-2 V theta^2/pi^2),             |theta|<=pi,
    independentFiberMass <= sqrt(pi/(2V/pi^2))/(2pi).

The finite weighted-lattice Fourier inversion, product/binomial factorization,
and equality between the conserved fiber and fixed-total count box are all
proved. The coefficient bound controls the whole Fourier interval. Variance
stability gives `V>=exp(-3b)Npq`, which cancels the square-root population factor
in the existing reciprocal-conditioning estimate.

## 2. Actual complex logarithm and controlled three-jet

Define

    psi_p(z) = log(1+p(exp(z)-1))-pz,
    J_p(z) = p(1-p)z^2/2 + p(1-p)(1-2p)z^3/6.

For `0<=p<=1` and `|z|<=1/8`, Lean proves that the logarithm's argument is in
the complex slit plane and

    exp(psi_p(z)+pz) = 1-p+p exp(z),
    |psi_p(z)-J_p(z)| <= 32 |z|^4.

The remainder is derived from mathlib's exponential and logarithmic series
estimates, with explicit polynomial coefficient matching and norm bounds.
It is not a field of an assumed analytic-realization structure.

## 3. Fractional iteration with an instantiated error estimate

The concrete operator

    (T_s f)(z) = exp(s) f(exp(-s/2)z)

has `T_0=I`, `T_(s+t)=T_s T_t`, and exact monomial action

    T_s(c z^k) = exp(s-ks/2)c z^k.

On a fixed disk, for nonnegative time, a fourth-order remainder contracts by
`exp(-s)`. More strongly, the actual Bernoulli logarithm satisfies

    |T_s psi_p(z)
       - [p(1-p)z^2/2
          + exp(-s/2)p(1-p)(1-2p)z^3/6]|
      <= 32 exp(-s)|z|^4

whenever `|exp(-s/2)z|<=1/8`. This permits a window of radius `exp(s/2)/8`.
At `p=1/2`, the cubic term vanishes, and the retained polynomial is `z^2/8`.
The interpretation `s=log N` gives the usual cubic `N^(-1/2)` scaling and
fourth-order `N^(-1)` scaling. These are exponent estimates, not a claimed
`N^(-1)` total-variation rate for jittered lattice distributions.

The fractional operators act on complex functions. No positivity or Markov
property is asserted for fractional exponentiation, negative heat time,
Richardson extrapolation, or inverse-sinc multipliers.

## Source map

| Module | Checked contribution |
| --- | --- |
| `LeCamTiltedConditioning` | Exact tilted conservation identity |
| `LeCamBernoulliChord` | Chord identity and full-interval product majorant |
| `LeCamFourierCoefficient` | Finite lattice Fourier extraction and coefficient bound |
| `LeCamBinomialFourier` | Actual independent binomial blocks and feasible-fiber identification |
| `LeCamTiltVariance` | Positive tilted parameters, global exponential bound, variance stability |
| `LeCamUniformConservedMoments` | Population-uniform exponential budgets and normalized-score corollary |
| `LeCamFractionalRenormalization` | Explicit semigroup, coefficient action, remainder contraction |
| `LeCamBernoulliLogJet` | Actual logarithm branch, concrete cubic jet, remainder, and renormalized bound |

## Remaining continuum obligations

The moment obstruction, actual conserved-score discretization, and finite
Gaussian whitening are now resolved. The full tilted law, exact decoder, and
finite numerical-regime assembly are checked; see
[LeCamScoreWhiteningAssembly.md](LeCamScoreWhiteningAssembly.md).
Remaining are a compatible continuum coefficient system with uniform omitted
energy, fine-site regrouping into the selected growing block designs, and a
joint or two-stage schedule satisfying the finite numerical regime. No final
continuum equivalence is asserted.
