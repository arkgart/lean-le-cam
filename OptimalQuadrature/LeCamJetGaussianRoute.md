# A route from circle jets to conditioned Gaussian experiments

Status: mathematical derivation and proof architecture, September 21, 2026.
Subsequent formalization has proved the conditioned block local limit, explicit
jitter/reconstruction kernels, Gaussian projection law and normalized density,
whole-window feasible-cell coverage, and uniform tilted normalizer/global
half-L1 estimates with a vanishing growing-window majorant at fixed dimension. See
`LeCamConditionedBlockLocalLimit.md` for the checked scope. The full uniform
experiment comparison proposed below remains open.

## 1. The finite chord ladder has a Gaussian limit

Write B_(n,p)(k) for a binomial mass, q=1-p, and

    L_(n,a)(k) = B_(n,p+a sqrt(pq/n))(k) / B_(n,p)(k).

Assume p in (0,1) and the shifted parameters are in [0,1]. The exact kernel
identity in the amplitude paper gives

    E_(B_(n,p)) [L_(n,a) L_(n,b)] = (1+ab/n)^n.

The limit exp(ab) is precisely the likelihood inner-product kernel of the
standard Gaussian shift:

    L_a(Z)=exp(aZ-a²/2),    E[L_a L_b]=exp(ab).

The circle operator makes the mechanism explicit. Its ladder eigenvalues are
lambda_r = r(n+1-r)/2. If T raises the r-th orthonormal character to the next
one with weight sqrt(lambda_(r+1)), then A_n=sqrt(2/n) T satisfies

    A_n e_r = sqrt(r+1) sqrt(1-r/n) e_(r+1),   0 <= r < n.

This converges on every fixed finite span to Gaussian/Hermite creation.
Accumulating the finite deformation gives

    a_(n,r) = (n)_r/n^r = product_(j=0,...,r-1) (1-j/n),
    ||A_n^r e_0||² = r! a_(n,r).

Define a_(n,r)=0 for r>n. For all n>=1 and integer r>=0,

    0 <= 1-sqrt(a_(n,r)) <= r(r-1)/(2n).

For r<=n this is the elementary bound 1-product(1-u_j)<=sum u_j,
followed by 1-sqrt(a)<=1-a. For r>n the right side is at least one.

Let U_n send the normalized binomial derivative-score basis to the normalized
Hermite basis. Exact terminating Taylor expansion yields

    U_n L_(n,a) = sum_(r=0)^n [a^r/sqrt(r!)] sqrt(a_(n,r)) e_r,
    L_a        = sum_(r>=0)   [a^r/sqrt(r!)]                  e_r.

Consequently the following all-mode bound follows by summing the coefficient
errors, without interchanging an uncontrolled tail and a limit:

    ||U_n L_(n,a)-L_a||²
      <= exp(a²) (a^8+4a^6+2a^4)/(4n²).

Indeed, sum r²(r-1)² z^r/r! = exp(z)(z^4+4z^3+2z²).
For |a|<=R the bound is uniform. The required shifted binomial parameters are
valid for all sufficiently large n, uniformly when p stays inside [delta,1-delta].

IMPORTANT: U_n is a Hilbert-space isometry, not a proved positivity-preserving
Markov map. This estimate establishes aligned likelihood geometry, not a Le Cam
bound or a coupling of observations. Converting it into a statistical comparison
requires an actual randomization, for example the block-cell construction below.

## 2. Where pi enters, without identifying unlike operators

The complex Gaussian identity

    (1/pi) integral_C z^r conjugate(z)^s exp(-|z|²) dA(z) = delta_rs r!

follows directly in polar coordinates. The circle integral vanishes when r and s differ; for
r=s, the radial integral is r!/2 and the angle contributes 2pi. Thus the same
monomial characters and factorial ladder have a Gaussian realization, with pi
forced by normalized planar area. The real Gaussian normalization follows by
factorizing the planar integral and rescaling.

The nested-radical pi formula in the quadrature/trace papers also becomes a
circle mean after a Cayley substitution. Its role here is an exact normalization
and coordinate-transport check. That formula alone does not imply Gaussian
convergence. The ladder contraction and the tail estimates supply the limit.

The chord operator has symbol proportional to |m|; Brownian-bridge covariance
is the inverse of a second-order operator with endpoint conditions. They must
not be identified. Their relation must include the correct powers, domain,
normalization, and removal of the conserved mode.

## 3. The same chord identity supplies a global Fourier tail bound

For a Bernoulli parameter p, q=1-p,

    |q+p exp(it)|² = 1-pq |1-exp(it)|² = 1-4pq sin²(t/2).

For independent Bernoulli factors with V=sum_i p_i(1-p_i), this implies

    |product_i (q_i+p_i exp(it))| <= exp(-2V sin²(t/2)).

On [-pi,pi], sin(|t|/2)>=|t|/pi, so there is Gaussian domination in the
rescaled variable u=sqrt(V)t, including away from the local expansion region.
This is an explicit global remainder estimate. It uses squared chord distance;
the discriminant Hessian uses its inverse. They are linked quantities, not the
same metric.

For equal p, the centered logarithmic characteristic function has local jet

    log E exp(it(X-p))
      = -pq t²/2 - i pq(1-2p)t³/6 + O_delta(t^4).

For n factors, putting u=sqrt(npq)t gives the Gaussian quadratic term,
a cubic correction of order n^(-1/2), and a quartic remainder of order n^(-1)
on bounded u-sets. Uniform derivative bounds require a specified zero-free
neighborhood; the estimate is not global in complex t.

The central Fourier integral can be treated by this Taylor jet; the rest is
bounded by the exact chord inequality. Circle coefficient extraction contributes
1/(2pi), and the local quadratic integral contributes sqrt(2pi/V), producing
1/sqrt(2pi V). At the mean, the cubic contribution is odd and cancels in a
symmetric integral. For p=1/2 it vanishes identically. Fourth-order control is
still needed to certify the improved error.

The appropriate use of a 3-jet is an approximation with a remainder derived
from the known model. Bernoulli cumulants satisfy the exact recursion

    kappa_1(p)=p,    kappa_(r+1)(p)=pq (d/dp) kappa_r(p).

For hypergeometric masses an exact adjacent-coefficient recursion is

    h_(k+1)/h_k = (K-k)(n-k)/[(k+1)(N-K-n+k+1)]

where both masses are in the interior of the support. In cross-multiplied form
it also handles support endpoints. These model identities carry information
beyond an arbitrary local 3-jet. The repository already contains a formal
counterexample to reconstructing arbitrary polynomials from three derivatives:
`FiniteReconstructionCounterexamples.three_jet_insufficient`.

## 4. Condition exactly before making a Gaussian approximation

Split N sites into m blocks of sizes n_b, sum n_b=N. Under the uniform law
on binary configurations with exactly K ones, set p=K/N and let H_b be block
counts. Their exact law is

    P(H=h) = product_b binom(n_b,h_b) / binom(N,K),   sum h_b=K.

Equivalently, for ANY common p in (0,1),

    P(H=h) = product_b B_(n_b,p)(h_b) / B_(N,p)(K).

Choosing p=K/N puts the denominator at its mean. This quotient keeps the
conservation correction before any approximation. Conditioning an approximate
unconditional law afterwards could amplify its error by the reciprocal of an
event probability of order N^(-1/2).

Applying a local Gaussian expansion to each numerator factor and to the
denominator gives the conditioned Gaussian. If independent Y_b have variances
pq n_b, conditioning their sum to be zero gives covariance

    Sigma = pq [diag(n_b) - n n^T/N].

The exact hypergeometric covariance is N/(N-1) times this matrix. That explicit
finite factor is a separately controllable deformation.

Using the first m-1 counts as coordinates, the Gaussian covariance determinant
is (pq)^(m-1) product_b n_b/N. The same normalization comes from the ratio

    product_b (2pi pq n_b)^(-1/2) / (2pi pq N)^(-1/2).

One conservation constraint removes one Gaussian normalization factor. The
normalized cumulative block counts therefore have Brownian-bridge covariance
in the limit. This directly preserves the bridge term, which is non-negligible
in proportional sampling regimes.

## 5. Bulk elimination has an exact Gaussian meaning

For positive definite block precision H=[[A,B],[B^T,C]], completing the square
proves

    integral exp(-[x^T A x+2x^T B y+y^T C y]/2) dy
      = (2pi)^(dim y/2) / sqrt(det C)
        * exp(-x^T [A-B C^(-1) B^T] x/2).

Thus Gaussian integration of a bulk produces exactly the Schur-complement
boundary precision and a determinant normalization. Conserved zero modes must
first be removed or one must work on the constrained subspace. This is a
precise interface with the repository's bulk-elimination framework. A general
non-Gaussian bulk needs an additional controlled residual.

## 6. Positive kernels and the two-stage limit

Consider the local conserved experiment with score

    S_(N,g)(x)=sum_i g(i/N)(x_i-p)/sqrt(Npq),

and normalized density exp(S)/E exp(S) relative to the uniform fixed-count law.
Take p in [delta,1-delta] and g in a fixed bounded Holder ball of exponent
alpha>0. Common additive constants in g are immaterial.

Replace g by a blockwise constant g_m. For this reduced family the block counts
are exactly sufficient. Given the counts, a parameter-independent reconstruction
chooses uniformly among binary configurations within each block. The conditional
reconstruction defect is zero, the exact case of the discriminant certificate.
For more general candidate statistics the nonzero discriminant bound can
certify the remaining reconstruction loss.

The score approximation has a particularly simple exact variance identity.
For any real coefficients h_i and N>1,

    E [sum_i h_i(X_i-p)/sqrt(Npq)]²
      = N/(N-1) [ (1/N)sum_i h_i² - ((1/N)sum_i h_i)^2 ].

Thus a Holder block approximation gives uniform score L2 error O(m^(-alpha)).
A uniform exponential budget can be obtained without a coupling theorem:
Maclaurin's inequality for positive elementary symmetric sums gives

    E exp(t S_(N,g))
      <= [ (1/N) sum_i exp(t(g_i-mean(g))/sqrt(Npq)) ]^K
      <= exp(t² osc(g)²/(8q)).

The last step is the bounded centered exponential-moment inequality. Hence
E exp(2S)<=exp(osc(g)²/(2q)), uniformly in N when q>=delta.
This Maclaurin derivation has not been added to Lean. A different, fully proved
route now appears in `LeCamUniformConservedMoments`: exact exponential tilting,
Bernoulli chord geometry, Fourier coefficient extraction, and variance stability
cancel the conditioning penalty. The resulting sample-uniform moment budget
has looser constants than Maclaurin but applies to the actual conserved count
law with arbitrary bounded coefficient profiles. The covariance/discretization
bridge to the measure-level likelihood theorem remains separate.

At each fixed m, construct the forward count-to-Gaussian randomization by
adding uniform cell noise to m-1 independent count coordinates, with the last
coordinate determined by conservation. Define a reverse kernel by rounding,
with a fixed fallback for invalid count vectors. These rules depend on the
known reference model, not on g. Central density comparisons from the jets,
plus both models' tail bounds, must prove their errors go to zero uniformly
over the bounded m-dimensional tilt set. Baseline approximation alone is not
enough; exponential tilts and their normalizers must be controlled too. This
finite-dimensional obligation is now handled by `conserved_tilted_global` and
`conserved_uniformTiltError_le_growing`, under their explicit numerical regimes.

The Gaussian block experiment reconstructs a full reference bridge by adding
independent within-block bridge pieces. For blockwise scores this reconstruction
is parameter-independent and exact. For general g, its error is controlled by
the L2 norm of g-g_m, through the Gaussian score isometry and likelihood bound.

The intended theorem has the form

    Delta(E_N,G) <= C_(delta,R) m^(-alpha) + eta_(N,m),
    lim_(N->infinity) eta_(N,m)=0  for each fixed m,

with discretization terms absorbed into eta. First choose m, then N. This proves
qualitative uniform asymptotic equivalence without requiring a quantitative
strong coupling of entire paths or a growing-dimension local limit theorem.
An explicit one-parameter rate requires quantitative eta and a justified m(N).
A bare L2 ball has no uniform finite-rank tail bound, so this argument requires
a uniformly approximable parameter class, not unrestricted finite L2 energy.

## 7. Roles of the quadrature and corrector papers

The exact circle multiplier correction removes a known resolved-band bias.
Projection onto an analytic defect dictionary removes only the component in its
span; the remaining error must be bounded. The corrector paper explicitly
assumes that structured residual bound. Fitted coefficients or an oracle
projection formula do not establish it for these likelihoods.

The Hardy radius R^(-n) is usable only after placing the actual function in the
specified Hardy ball, with its norm and analytic radius tracked. Gaussian
boundary data do not automatically satisfy a uniform radius assumption. The
branch point at a=1 in the radical example is precisely where a uniform
analytic-neighborhood argument fails; the quadrature paper handles it by a
separate limiting argument. Its 3/2 branch excess should not be identified with
a Gaussian approximation rate.

Finally, the optimal scalar quadrature shrinkage does not preserve constants
exactly. It is an integration rule, not automatically a probability kernel.
Positive, mass-one randomizations must be constructed separately.

## Sources and relation to existing work

Supplied sources: optimal-quadrature-circle.pdf, especially Sections 2, 7, 8;
amplitude_conserved (6).pdf, especially the exact Fisher kernel and ladder in
Section 3 and the Hermite calculation in Section 7; harmonic_trace_reconstruction
(3).pdf, Section 2; deterministic_residual_corrector_siam (1) (1).pdf, Assumption
2.1 and Theorem 3.1.

Classical background: Brian Hall, Holomorphic methods in analysis and
mathematical physics, https://arxiv.org/abs/quant-ph/9912054 (Gaussian holomorphic
space and its monomial ladder). Frédéric Ouimet, On the Le Cam distance between
multivariate hypergeometric and multivariate normal experiments,
https://arxiv.org/abs/2107.11565 (local log-ratio expansions and jitter/round
kernels). Ouimet's displayed shrinking bound compares with multinomial
covariance in a sparse sampling regime; it does not supply our proportional
conditioned-bridge theorem. The method is precedent, not a theorem we may apply
without checking its regime.

The proposed contribution is a modular, kernel-checked quantitative realization
of these connections, not a claim that Gaussian ladder limits or jitter kernels
are new mathematics.
