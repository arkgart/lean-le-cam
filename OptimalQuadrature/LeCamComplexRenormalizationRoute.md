# Conserved scores: exact coefficient extraction and fractional renormalization

Status update: the core now has eight Lean modules, imported by
`CertifiedLeCam.lean`; see `LeCamComplexRenormalization.md` for the exact checked
statements. The handwritten constants (5)--(6) below are sharper than those in
the current Lean moment proof. Lean proves the same sample-uniform conclusion
with budget `(pi/2) exp(E+1/4+3b/2)`, where `|t_i|<=b` and
`sum n_i t_i^2<=E`. The actual Bernoulli logarithm has a proved remainder
`32 |z|^4` on `|z|<=1/8`, and its fractional renormalization is instantiated.
The full conserved-to-continuum equivalence and later assembly steps remain
open; the discussion below distinguishes the mathematical route from that
completed core.

## 1. The missing moment estimate has a coefficient-level cancellation

Let N >= 2, 1 <= K <= N-1, p=K/N, q=1-p. Let X be uniform on
binary vectors with sum K. For real coefficients a_i with |a_i| <= A set

    S_a = sum_i a_i (X_i-p) / sqrt(Npq),
    s_i = t a_i / sqrt(Npq),
    r_i = p exp(s_i)/(q+p exp(s_i)),
    V_t = sum_i r_i(1-r_i),
    b = max_i |s_i|.

Write P_r for independent Bernoulli variables with success probabilities r_i,
and P_p for independent Bernoulli(p) variables. Direct multiplication of their
probability masses, restricted to the conservation fiber, gives the EXACT identity

    E exp(t S_a)
      = exp(sum_i [log(q+p exp(s_i))-p s_i])
        * P_r(sum Y_i=K) / P_p(sum Y_i=K).                 (1)

This is also a polynomial-coefficient identity: extract coefficient K of
product_i(q+p exp(s_i) z), then divide by coefficient K of (q+pz)^N,
and multiply by exp(-p sum_i s_i).

The current `LeCamConservedExponentialMoments.conserved_generating_bound`
replaces the numerator probability in (1) by 1. Retaining it recovers the
missing factor of order N^(-1/2).

### A complete elementary bound

For independent Bernoulli variables of parameters r_i, their characteristic
function satisfies

    |product_i(1-r_i+r_i exp(i theta))|^2
      = product_i(1-4r_i(1-r_i) sin(theta/2)^2).

Using 1-x <= exp(-x), Fourier coefficient extraction, and
sin(|theta|/2) >= |theta|/pi for |theta| <= pi gives, for every integer k,

    P_r(sum Y_i=k)
      <= (1/(2pi)) integral_[-pi,pi] exp(-2V_t theta^2/pi^2) dtheta
      <= sqrt(pi)/(2 sqrt(2V_t)).                         (2)

There is no assumption that K is the mean under P_r. This is an
anti-concentration upper bound, not a tilted local limit theorem.

The logarithmic Stirling remainder 0 <= e_n <= 1/(12n), already proved in
`LeCamStirlingBound.factorialError_bounds`, implies

    P_p(sum Y_i=K)
      >= exp(-1/(12K)-1/(12(N-K))) / sqrt(2pi Npq)
      >= exp(-1/6)/sqrt(2pi Npq).                        (3)

Indeed the entropy powers cancel exactly because p=K/N.
For r(s)=p exp(s)/(q+p exp(s)),

    d/ds log(r(s)(1-r(s))) = 1-2r(s),

whose absolute value is at most one. Consequently

    V_t >= exp(-b) Npq.                                 (4)

Finally psi_p(s)=log(q+p exp(s))-ps has psi_p(0)=psi_p'(0)=0
and psi_p''(s)=r(s)(1-r(s)) <= 1/4. Integrating twice gives
psi_p(s) <= s^2/8, for either sign of s. Combining (1)--(4),

    E exp(t S_a)
      <= (pi/2) exp(1/6 + b/2 + sum_i s_i^2/8).          (5)

This proves a sample-uniform moment budget. If p in [delta,1-delta],
0<delta<=1/2, d=delta(1-delta), and |t|<=T, then

    E exp(t S_a) <= M(delta,A,T),
    M(delta,A,T) = (pi/2) exp(1/6 + TA/(2 sqrt(2d))
                                      + T^2 A^2/(8d)).  (6)

Here N>=2 was used only to bound b. Constants are deliberately loose; the
important improvement is the complete absence of a growing N factor.
The exact identity (1) and a version of this chain are now proved in Lean;
the sharper constants displayed in (5)--(6) have not been ported. See the
status update at the beginning of this note.
Sample-uniform concentration for sampling without replacement is classical;
the proposed contribution is a reusable proof interface and its connection to
the existing likelihood/Le Cam package, not a new concentration phenomenon.
For literature context see Bardenet--Maillard,
https://arxiv.org/abs/1309.4029.

### Optional finite Fourier implementation

For any polynomial F of degree at most N and integer L>N, with
zeta=exp(2pi i/L),

    [z^K] F(z) = (1/L) sum_(j=0)^(L-1) F(zeta^j) zeta^(-Kj).

This is exact root-of-unity orthogonality, with no quadrature remainder.
The same chord estimate gives the slightly weaker bound

    P_r(sum Y_i=k) <= 1/L + sqrt(pi)/(2 sqrt(2V_t)),

by comparison of the decreasing Gaussian sum with its integral. Taking
L>N keeps the extra term harmless after division by (3). This option reuses
the repository's finite Fourier style; the continuous-circle version gives
the cleaner constant (5). Neither version needs a discriminant lower bound.

## 2. A concrete fractional iteration, with a genuine remainder norm

The complex function q+p exp(z) has zeros precisely at

    z=log(q/p)+(2j+1)pi i,   j an integer.

It is zero-free on |Im z|<pi. On that simply connected strip choose the
analytic logarithm taking value zero at z=0, and define

    psi_p(z)=log(q+p exp(z))-pz.

This is a local analytic logarithm, not an assertion that the principal
logarithm works globally. For fixed rho<pi and p in a compact subinterval
of (0,1), a slightly larger disk of radius less than pi provides a uniform
Cauchy remainder bound. Thus

    psi_p(z)=pq z^2/2 + pq(1-2p) z^3/6 + R_p(z),
    |R_p(z)| <= C_(delta,rho) |z|^4,   |z|<=rho.          (7)

Now define, for real s>=0,

    (T_s f)(z)=exp(s) f(exp(-s/2)z).

Direct substitution proves T_(s+t)=T_s T_t, T_0=I, and

    T_s(z^r)=exp((1-r/2)s) z^r.                         (8)

The quadratic Gaussian term is fixed; the cubic contracts by exp(-s/2).
On the analytic ideal of functions vanishing through order three, use

    ||R||_(rho,4)=sup_(0<|z|<=rho) |R(z)|/|z|^4.

Then, without discarding a remainder,

    ||T_s R||_(rho,4) <= exp(-s) ||R||_(rho,4).          (9)

Taking s=log N gives

    N psi_p(z/sqrt N)
      = pq z^2/2 + pq(1-2p) z^3/(6 sqrt N) + R_(N,p)(z),
    |R_(N,p)(z)| <= C |z|^4/N,   |z|<=rho sqrt N.        (10)

At p=1/2 the cubic vanishes: psi_p(z)=log cosh(z/2) is even.
This statement concerns the local analytic exponent. It does not on its own
give an O(1/N) total-variation rate for jittered lattice observations.

This is the useful Koenigs-type idea in explicit coordinates: take a logarithm
to linearize multiplication, then diagonalize dilation by Taylor degree.
The general `AnalyticDynamics.FractionalKoenigsSpec` assumes the conjugacy and
inverse-domain properties; it does not construct them for this probability
model. Here (8) supplies the needed semigroup directly, for nonnegative real
time on a fixed disk. A disk-algebra realization gives strong continuity.

Exponentiating T_s psi_p for arbitrary real s does NOT automatically produce
a probability law. These fractional iterates are analytic operators. The
statistical kernels remain the proved jitter, decoding, and Gaussian filling
kernels. Negative heat time and Richardson weights likewise are not Markov
kernels merely because their algebra is exact.

`FractionalOrderCocycle.defect_add` can propagate errors between two genuine
semigroups on the same space after norm bounds are supplied. One must not
instantiate its second semigroup with T_s P_3 on the full analytic space:
at s=0 that operator is P_3 rather than the identity. Use the invariant jet
quotient for coefficient evolution and (9) for its residual ideal instead.
The golden-order partition gives valid bookkeeping but no extra error
cancellation follows from its algebraic trace alone.

## 3. Conservation selects the correct Gaussian quadratic form

Center the coefficient vector so sum_i a_i=0; this does not change S_a on
the conservation fiber. In the coefficient-extraction integral, rescale
theta=u/sqrt(Npq). The local logarithmic exponent becomes

    sum_i psi_p((t a_i+i u)/sqrt(Npq)).

The exact quadratic term is

    (t^2/(2N)) sum_i a_i^2 - u^2/2.

The mixed term vanishes because sum_i a_i=0. For uncentered coefficients,
Gaussian integration removes that common direction and gives the covariance

    (1/N) sum_i a_i b_i - mean(a) mean(b).

Thus conservation is an exact coefficient constraint, and its limiting
effect is an orthogonal projection off constants. The exact finite
conserved covariance has the additional factor N/(N-1).

For |t|<=T and |u|<=U_N, (7) bounds the total fourth-order remainder by
C_(delta)(TA+U_N)^4/N; the cubic is at most
C_(delta)(TA+U_N)^3/sqrt N. A window U_N=sqrt(c log N) makes both vanish.
Outside that window, apply the chord majorant to the real-tilted factors r_i.
With u=theta sqrt(Npq), (4) gives decay at least
exp(-2 exp(-b) u^2/pi^2). This controls the whole Fourier tail, including
frequencies beyond the local logarithm chart.

For several block variables the same procedure requires the actual
multivariate coordinate and whitening identifications. Those cannot be
inferred from scalar MGF convergence. The existing fixed-dimensional local
mass, feasible-cell, jitter, and tilted-global results should be reused for
total variation instead of replacing them by a characteristic-function limit.

## 4. The resulting continuum proof can avoid growing-dimensional asymptotics

For a Lipschitz score g on [0,1], let g_m be its average over sampled sites
in each of m intervals of width 1/m. Ignore empty blocks. If Lip(g)<=R,
then max_i |g(i/N)-g_m(i/N)|<=R/m. The exact covariance identity gives

    E |S_g-S_(g_m)|^2
      = N/(N-1) [mean(h^2)-mean(h)^2]
      <= 2R^2/m^2,   h=g-g_m.

After centering, both score coefficient vectors have absolute value at most
R, since their oscillations are at most R. Equation (6), with A=R and T=2,
provides the common second-exponential-moment bound M.
The existing `LeCamLikelihood.likelihoodError_le_of_score_l2` then gives

    TV(P_(N,g),P_(N,g_m)) <= 2 sqrt(2M) R/m.             (11)

For blockwise constant scores the block counts are exactly sufficient;
uniform reconstruction within blocks is parameter independent. At each
fixed m the repository already supplies finite-comparison ingredients whose
numerical budgets tend to zero. One still must instantiate their regimes
for balanced block sizes and identify the whitened coordinates and tilts.
On the Gaussian side, projecting onto the corresponding block-constant
subspace and filling its orthogonal complement with independent Gaussian
noise gives an O(R/m) error in the same score geometry. Relating discrete
block averages to continuum block averages adds a vanishing fixed-m mesh
error, which must also be accounted for.

These bridges would yield

    Delta(E_N,G) <= C_(delta,R)/m + eta_(N,m),
    eta_(N,m) -> 0 for each fixed m,

uniformly over the fixed Lipschitz ball. Choose m from the target accuracy
first, then choose N. A slow diagonal schedule exists if a single sequence
is wanted. No random continuous-path construction is required. A direct
spectral Dirichlet-energy implementation can instead use the existing
`LeCamCosecantSpectralSchedule`, after its finite-coordinate comparison has
been connected to this actual experiment.

## 5. Where Mellin and cosecant genuinely enter

The generator of (8) is the Euler operator I-(z/2)d/dz. For a fourth-order
residual and Re(alpha)<1, (9) makes

    integral_0^infinity exp(alpha s) T_s R ds

absolutely convergent in the weighted norm, bounded by
||R||_(rho,4)/(1-Re(alpha)). On each monomial z^r, r>=4, the result is
z^r/(r/2-1-alpha). This is a precise Mellin-type resolvent interpretation:
subtracting low Taylor orders moves the integrability threshold.

That observation does not supply a model-specific csc contour formula.
`PentagonResidualMellinDecay` requires a Schwartz function of logarithmic
scale; finite jet subtraction alone does not establish that hypothesis.
Similarly, inverse-sinc repayment is justified only on its controlled band
and for an identified sampling operator. The existing cosecant Gaussian
energy estimates handle that separate correction once those inputs exist.

## Formalization plan and current status

Steps 1--2 and the sample-uniform moment part of step 3 are now proved.
Step 5 is also instantiated for the actual Bernoulli logarithm on the explicit
radius-1/8 disk. The actual-model likelihood/discretization bridge in (11) and
step 4 remain open.

The original dependency order was:

1. Exact tilted conditioning identity (1) for the actual conserved law.
2. Bernoulli-product chord identity and variance-sensitive coefficient bound (2).
3. Combine the existing Stirling estimate with logistic variance stability to
   prove the sample-uniform budget (6), then the actual-model version of (11).
4. Instantiate finite block comparison, whitening, and continuum block-score
   alignment, and assemble the two-stage uniform Le Cam theorem.
5. Package (7)--(10) as an optional reusable analytic-jet refinement. The
   current fixed-dimensional local limit proof need not be rewritten first.

The core structural separation is exact conservation by coefficient
extraction, quantitative analytic error by a contracting jet ideal, and
statistical comparison by positive kernels with an explicit energy debt.
