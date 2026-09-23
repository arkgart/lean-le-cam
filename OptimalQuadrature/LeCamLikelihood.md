# Uniform normalized likelihood error: proved estimate and remaining model inputs

**Proved:** a measure-level, normalization-aware likelihood bound, uniform
convergence from score coupling, and an exact bridge-score representation of the
existing conserved binary experiment. The Gaussian-side moment budget and
exact normalizer are now derived from an actual `gaussianReal` score law.

**Not proved:** that the conserved binary experiment and a Gaussian bridge
satisfy the required coupling, variance identification, and conserved-law
exponential-moment estimates. Therefore the
requested model-specific uniform likelihood bound tending to zero is still
open. The results below remove the analytic conversion step, not the obligation
to construct and control the actual coupling.

## Main proved estimate

On any probability space, let S and T be real, integrable, centered scores.
Assume exp(2S) and exp(2T) are integrable and

```
E exp(2S) ≤ M,    E exp(2T) ≤ M,
E (S−T)² ≤ r²,   r > 0,
```

with the squared difference also integrable. Define the actual normalized
likelihoods

```
L_S = exp(S) / E exp(S),    L_T = exp(T) / E exp(T).
```

`likelihoodError_le_of_score_l2` proves

```
(1/2) E |L_S − L_T| ≤ 2 sqrt(M) r.
```

`normalizer_error_le` also proves

```
|E exp(S) − E exp(T)| ≤ 2 sqrt(M) r.
```

No hypothesis supplies a likelihood approximation or a normalizer
approximation. Both estimates are derived. The scores need not be bounded,
and the probability space need not be finite.

The proof has four steps, all checked:

1. From exp(s) ≥ 1+s and centering, both normalizers are at least one.
2. The scalar inequality
   `|exp(s)−exp(t)| ≤ |s−t| (exp(s)+exp(t))` holds for all real s,t.
3. Young's inequality with a = r/(2 sqrt(M)) bounds the expectation by
   `r²/(2a) + 2aM = 2 sqrt(M) r`. The moment assumptions imply M ≥ 1,
   so this choice is legitimate.
4. Normalization increases L1 error by at most a factor two. The half-L1
   convention cancels that factor.

The code also proves integrability and unit integral of L_S and L_T, so
nonintegrable Bochner-integral defaults cannot make these statements vacuous.

## Uniformity and explicit vanishing rates

`UniformScoreCoupling` permits a different coupling probability space at each
n. Its moment bound M and score error r_n are shared by every parameter θ.
The probability measure at a fixed n is independent of θ.

`uniform_likelihood_tendsto_zero` proves the genuine uniform quantifiers:

```
for every ε > 0, there exists N such that
for every n ≥ N and every θ,
    (1/2) E |L_(S_nθ) − L_(T_nθ)| < ε.
```

The premise is r_n → 0, in addition to the explicit score and moment bounds.
Lean separately verifies the limits of both

```
r_n = C / sqrt(n+1)
r_n = C (log(n+1)+1) / sqrt(n+1).
```

The corresponding likelihood bounds and uniform convergence corollaries are
`rootRate_uniform_likelihood` and `logRootRate_uniform_likelihood`. These rate
conversions do **not** establish that the conserved/Gaussian coupling has either
rate.

## From bridge paths to scores

For grid coefficients g and a path z, define

```
S_g(z) = Σ_(i<n) g_i (z_(i+1) − z_i).
V_n(g) = Σ_(i<n) |g_(i+1) − g_i|.
```

Summation by parts gives the exact identity

```
S_g(z) = g_n z_n − g_0 z_0 − Σ_(i<n) (g_(i+1)−g_i) z_(i+1).
```

Consequently, if z,w agree at both endpoints and all their grid-point
differences are bounded by D, then

```
|S_g(z) − S_g(w)| ≤ V_n(g) D.
```

`uniformScoreCoupling_of_bridge` proves that a common path coupling with
`E D_n² ≤ r_n²` and `V_n(g) ≤ R` gives uniform score error at most `R r_n`.
Combined with the likelihood theorem, the resulting bound is

```
(1/2) E |L_(S_g(z_n)) − L_(S_g(w_n))| ≤ 2 R sqrt(M) r_n.
```

The same coupling works throughout the parameter class. A concrete sufficient
condition for the variation hypothesis is `|g_(i+1)−g_i| ≤ R/n`, also proved.
This is a discrete variation condition; this module does not assert it for an
unspecified Sobolev or Hölder ball.

## Connection to the actual conserved binary law

For a binary configuration x with Σ x_i = K, define

```
z_m = Σ_(i<m) (x_i − K/N) / scale.
```

`binaryBridge_endpoints` proves z_0 = z_N = 0 when N > 0. Moreover,

```
S_g(z) = (Σ_(i<N) g_i x_i)/scale − (K/N)(Σ_(i<N) g_i)/scale.
```

The second term is independent of x. The theorem
`conservedBinaryExperiment_eq_bridgeScore` proves that exponentiating and
normalizing this bridge score gives **exactly** the existing
`conservedBinaryExperiment`, not a new proxy model.

The functions here are centered by subtracting K/N at each coordinate. To use
`CenteredExpScore` for the reference law, its mean-zero and moment properties
must still be proved under that law. The algebraic centering identity alone is
not such a probabilistic proof.

## Gaussian moments from the law

`LeCamGaussianLikelihood.lean` proves that a score whose pushforward law is
`gaussianReal 0 v` has normalizer exp(v/2), likelihood exp(T−v/2), and centered
exponential-score budget exp(2V) whenever v ≤ V. It derives integrability too.
`uniform_likelihood_tendsto_zero_against_gaussian` then proves the explicit
bound 2 exp(V) r_n and uniform convergence, assuming the conserved-side budget
and an actual coupled score error r_n tending to zero.

The finite conditional-reconstruction route using discriminant-HSIC and
log-Vandermonde curvature is described in `LeCamDiscriminantGaussian.md`.
It constructs finite quotient kernels; it is not yet the path-space coupling.

## What would finish the requested Gaussian application

The remaining requirements are substantive:

1. Construct a common reference coupling whose first marginal is the uniform
   fixed-count binary law and whose second marginal is a Brownian bridge.
2. Prove a vanishing bound for the coupled path residual and its integrability.
   Weak convergence of a scalar binomial law is insufficient for this step.
3. Prove the uniform centered-score exponential-moment bounds for the declared
   parameter class and count regime.
4. Identify the continuum Gaussian likelihood and control the difference
   between its score and the grid bridge score. The current grid-score theorem
   does not silently identify these two scores.

There is no Lean theorem in this package asserting that these inputs already
hold for the desired conserved/Gaussian experiment.

## Files and audit

- `LeCamLikelihood.lean`: general probability-space estimate and normalization.
- `LeCamUniformLikelihood.lean`: uniform quantifiers and rate limits.
- `LeCamBridgeScore.lean`: summation by parts and common path-coupling reduction.
- `ConservedLeCamBridgeScore.lean`: exact connection to the existing binary law.
- `LeCamGaussianLikelihood.lean`: Gaussian-law moment derivation and uniform corollary.

All five are imported by `CertifiedLeCam.lean`. Run
`python3 scripts/check_certified_lecam.py` to rebuild and audit the complete
package. The verification report records source hashes and transitive axioms.
