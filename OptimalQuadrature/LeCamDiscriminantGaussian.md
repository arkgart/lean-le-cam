# Discriminant reconstruction and Gaussian likelihood comparison

This extension implements the conditional-reconstruction route suggested by the
path-polynomials paper and discharges the Gaussian exponential-moment side of
the likelihood comparison. It does **not** establish the conserved-binary /
Brownian-bridge strong coupling or its rate.

## An actual reference reconstruction

Let P_a be a finite experiment, π a positive prior on its finite parameter set,
p = Σ_a π(a) P_a a full-support reference law, and f : X → Y a surjective
statistic. The code constructs the parameter-independent conditional kernel

    R(y,x) = 1_{f(x)=y} p(x) / (f_*p)(y).

Writing K = R ∘ f, Lean proves Kp = p and the explicit formula

    (KP_a)(x) = (f_*P_a)(f(x)) p(x) / (f_*p)(f(x)).

Thus KP_a retains the observed quotient distribution and restores the reference
conditional distribution within its fiber. Define the joint-law residual

    d(a,x) = π(a) [P_a(x) − (KP_a)(x)].

Both row sums and column sums vanish, as proved in
`LeCamReferenceReconstruction.lean`. This is the residual of making the
parameter and the original observation conditionally independent given f(X)
under the prior joint law. It is not the ordinary independence defect between
two coupled sample paths. The explicit mass formula above establishes the
conditional reconstruction being tested.

## The discriminant certificate

For weights u_ab and v_xy, the checked edge form is

    D(d) = (1/4) Σ_abxy u_ab v_xy
             [d_ax − d_bx − d_ay + d_by]^2.

`LeCamLogVandermonde.lean` identifies this exactly with iterated Dirichlet energy
and with a sum of the Hermitian Laplacian quadratic forms in `OperatorCore`.
This is an edge-coordinate realization of the discriminant-HSIC quadratic
metric. It is applied to the global, prior-weighted reconstruction residual;
its numerical value is not asserted to equal the paper's fiber-averaged
conditional-HSIC normalization. The implementation does not separately
formalize a matrix-square-root or trace identity.

If off-diagonal weights satisfy u_ab ≥ α > 0, v_xy ≥ β > 0,
`discriminant_energy_coercive` proves

    α β |A| |X| Σ_ax d_ax² ≤ D(d).

The code combines this with a row-wise Cauchy–Schwarz estimate. For every a,

    D(d) ≤ 4 α β |A| [π(a) ε]^2

implies TV(KP_a,P_a) ≤ ε. If it holds for all a, the actual statistic kernel
and the reference conditional kernel give `Equivalence P (f_*P) ε`.
No reconstruction error is supplied as a premise of this theorem; it is
derived from the finite discriminant-energy inequality.

The circle weights are the actual half-curvatures of the pair potential
−log|exp(iθ_a)−exp(iθ_b)|²:

    u_ab = (1/2) pairCollisionCurvature(θ_a−θ_b)
         = 1/|exp(iθ_a)−exp(iθ_b)|².

The existing derivative and Hessian identities are imported and rechecked.
Distinct embedded points give u_ab ≥ 1/4, and likewise v_xy ≥ 1/4. Thus
`referenceQuotient_of_logVandermonde` has the explicit sufficient condition

    D(d) ≤ (|A|/4) [π(a) ε]^2   for every a.

Zero defect certifies exact reconstruction. With the uniform prior, the
condition becomes D(d) ≤ ε²/(4|A|). Growing parameter sets therefore require
tracking dimension; an unqualified claim “D tends to zero” is insufficient.
These statements require finite A. They do not yet extend the energy/prior
argument to a continuum parameter class or construct an executable sampler.

A checked binary sanity example establishes the directional issue: independent
fair bits have zero independence-HSIC but expected squared displacement 1/2.
The small quantity needed above is **conditional reconstruction residual**,
not independence of the two observations.

## The actual Gaussian law

`LeCamGaussianLikelihood.lean` uses mathlib's `gaussianReal`, including its
degenerate variance-zero case. If the pushforward law of T is N(0,v), v ≤ V,
Lean derives integrability, centering, and

    E exp(2T) = exp(2v) ≤ exp(2V),
    E exp(T) = exp(v/2),
    L_T = exp(T−v/2).

Consequently, if the other centered score satisfies E exp(2S) ≤ exp(2V) and
E(S−T)² ≤ r², with the stated integrability and r > 0, then

    (1/2) E|L_S−L_T| ≤ 2 exp(V) r.

The uniform theorem permits probability spaces and score laws to vary with n,
uses one coupling measure per n for every parameter, and proves a single
ε-threshold valid for the whole parameter class when r_n → 0. The Gaussian
moment condition is now a conclusion of its law, not an assumed score budget.
The Gaussian law/variance identification and non-Gaussian moment estimate still
have to be supplied for the particular bridge application.

## What the supplied documents contribute—and what remains

Sources inspected:

- `path_polynomials (25) (2) (1).pdf`, §§11.3–11.7, PDF pages 22–25:
  discriminant-HSIC, conditional sufficiency, Gaussian quadratic geometry, and
  the square-root scaling from quadratic energy to TV.
- `dissertation_150.pdf`, Chapter 9 §§9.3–9.4, PDF pages 113–115, and Chapter 10,
  PDF pages 118–121: doubled-bridge identity, orthogonal likelihood-channel
  energies, all-mode convergence, and the Brownian-bridge weak limit.

The dissertation gives a substantial route beyond a fixed-mode CLT: all
nonnegative channel energies converge in ℓ¹, using convergence of total energy
to control the tail. However, channel-energy convergence alone does not align
signed coefficients or construct a joint path law. Those dissertation results
have been inspected, not newly formalized in this extension.

In particular, at sampling fraction c in (0,1), its hypergeometric-versus-
binomial chi-square divergence tends to (1−c²)^(-1/2)−1, which is nonzero.
The bridge correction must be retained. The path-polynomials paper itself also
distinguishes the forward chord-Hessian metric from the inverse covariance
metric used for Gaussian Fisher geometry; the code does not identify them.

To complete the proposed continuum equivalence, one must still identify the
bridge Gaussian scores and covariance, construct comparison kernels on the
measurable path spaces (or a justified discretization), prove a vanishing
coupled score/path residual, prove the conserved-law uniform moment budget,
and control grid-to-continuum error. The new finite reconstruction certificates
and Gaussian estimate are available to support those steps; they do not assert
that those steps have already been completed.

## Verification

Run `python3 scripts/check_certified_lecam.py`. It prepares missing mathlib
artifacts in a workspace overlay using mathlib's compiler options, rebuilds the
package, and audits transitive axioms. It does not modify the dependency cache.
The report records the new module hashes and the source hashes of locally built
mathlib dependencies. The source archive's revision is not independently
verified by Git; its toolchain is checked.
