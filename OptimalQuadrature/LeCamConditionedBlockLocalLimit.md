# Conditioned block local limit with explicit randomizations

Entry point: `OptimalQuadrature.CertifiedBlockLocalLimit`.

This development proves a quantitative **central-window local limit** from
factorial estimates, together with actual measure-theoretic Markov kernels.
The Gaussian approximation is a conclusion, not a field of a certificate.
The explicit profile is now identified with a normalized Gaussian measure,
with proved tail bounds. Whole-energy-window feasible-cell coverage, the
central density estimate, exponential tilts, normalizer errors, and global
half-L1 bounds are now derived for the actual conserved model. An explicit
growing-window upper budget tends to zero uniformly in a bounded standardized
tilt box at fixed block dimension. The continuum path-space Le Cam theorem
is still not proved.

## Exact sampling model

There are m blocks. Block j contains n_j binary positions; exactly K of the
N = sum n_j positions are occupied. A sample is a tuple of subsets with total
cardinality K (`BlockSample`). Lean proves, by a flattening equivalence and
product-fiber counting,

    number of samples = choose(N,K),
    number with block counts a = product_j choose(n_j,a_j).

With b_j = n_j-a_j, the exact count probability is

    P(a) = product_j choose(a_j+b_j,a_j)
           / choose(sum_j(a_j+b_j), sum_j a_j).

`uniformBlockLaw_count_probability` and `conservedCountLaw_mass` identify this
ratio with probabilities in the actual normalized sampling law.

## Gaussian profile and explicit error

Write p = K/N, q = 1-p, d_j = a_j-n_j p, and

    u_j = d_j/(n_j p),   v_j = -d_j/(n_j q).

On the conservation hyperplane, the Gaussian lattice profile has logarithm

    G(d) = [log N - sum_j log n_j
            - (m-1)(log(2*pi)+log p+log q)]/2
           - sum_j d_j^2/(2*n_j*p*q).

`conditionedGaussianLog_eq_bridge` proves that conservation cancels the
entropy and linear terms. `bridgeGaussianLog_eq_density` identifies the
remaining precision quadratic and its explicit prefactor.
`blockGaussian_withDensity` now identifies exp(G), in the first m-1
displacement coordinates with the final coordinate their negative sum, as
the density of an actual Gaussian probability measure.
`blockGaussian_normalization` proves its integral is one.

For positive success/failure counts and |u_j|,|v_j| <= 1/2, Lean derives

    |log P(a) - G(d)| <= E,
    |P(a)/exp(G(d)) - 1| <= exp(E)-1.

The error E is a sum of the following per-block terms, plus the corresponding
zero-displacement term for the conditioning denominator:

    1/(12*n_j) + 1/(12*a_j) + 1/(12*b_j)
    + 4*n_j*p*|u_j|^3 + |u_j|
    + 4*n_j*q*|v_j|^3 + |v_j|.

These constants come from the proved inequalities

    0 <= log(k!) - [k log k-k+log k/2+log(2*pi)/2] <= 1/(12*k),
    |(1+u)log(1+u)-u-u^2/2| <= 4|u|^3   (|u| <= 1/2).

The first uses mathlib's successive log-Stirling bound and its Wallis/Stirling
limit. The second uses the logarithm Taylor remainder. Neither is assumed.

For a uniform central window with

    a_j,b_j >= c*r^2,
    n_j*p,n_j*q <= C*r^2,
    |u_j|,|v_j| <= R/r,

and c,r > 0, `conditioned_relative_local_rate` proves

    |P(a)/exp(G(d)) - 1| <= exp(epsilon_m(r))-1,

    epsilon_m(r) = 3*(m+1)/(12*c*r^2)
                   + m*(8*C*R^3+2*R)/r.

`localRate_tendsto` and `relative_localRate_tendsto` prove that these bounds
tend to zero for fixed m,c,C,R. This is uniform over all configurations
satisfying the displayed window inequalities. With r of order sqrt(N), this
is the usual square-root sample-size scale. Boundary counts are excluded by
the stated positive-count/window hypotheses.

## Explicit kernels

The forward kernel adds independent uniform noise in [-1/2,1/2) to the first
m-1 counts. Its rows are products of restricted Lebesgue measures and are
proved probability measures. The omitted count is determined by conservation.

The reverse kernel:

1. rounds each free coordinate using floor(y+1/2);
2. checks whether the resulting vector encodes a feasible count state;
3. uses a fixed feasible fallback if it does not;
4. selects uniformly among binary configurations with the decoded counts.

`freeCountEmbedding_injective` proves that dropping the last count loses no
information. `conservedBlock_roundtrip` proves exact recovery of the uniform
reconstruction kernel after jittering. `conservedBlockScore_exact` proves
exact reconstruction for every exponential tilt whose score factors through
block counts. `conservedBlockScore_jitter_exact` combines the whole
count-to-jitter-to-sample pipeline in a single measure equality. These maps do
not depend on the unknown tilt parameter.

`standardizedJitter` and `standardizedRounding` additionally support the
known affine normalization (y-c)/r, with a proved exact round trip for r != 0.

`jitter_law_withDensity` identifies the actual jittered law with its explicit
piecewise constant Lebesgue density. `conserved_jitter_log_local_limit` applies
the factorial estimate directly to that density, and
`conserved_jitter_relative_local_rate` proves the displayed uniform rate for
that actual density against the cell-center Gaussian profile. For evaluation of the
continuous Gaussian profile away from the cell center,
`quadratic_cell_variation` supplies the explicit additional log error

    delta <= sum_j |w_j|*(2*|x_j|*|e_j| + e_j^2)

for a profile A-sum_j w_j*x_j^2 and displacement e. The relative error becomes
exp(E+delta)-1 (`jitter_quadratic_relative_bound`). The newer `conserved_energy_window_log_estimate` instantiates this
variation bound with the actual Gaussian coordinates and cell offsets over
the entire energy window. Its quadratic index set may include all m
blocks even though the jitter space has only m-1 coordinates; the omitted
coordinate offset is minus the sum of the free offsets.

## Gaussian identification, normalization, and tails

The Gaussian modules use `m+1` full blocks and `m` free coordinates (one more
than the convention in the preceding sections). Let v_j=n_j p q>0 and V=sum v_j.
Start with independent Z_j distributed as N(0,v_j), and form

    D_j = Z_j - (v_j/V) sum_k Z_k.

The definition `bridgeGaussianMeasure` takes the law of the first m projected
coordinates. `bridgeGaussianMeasure_isGaussian` proves mathlib's `IsGaussian`
property, and `bridgeGaussianMeasure_probability` proves it has total mass one.
This is a construction by projection, not conditioning on a null event.

`conservation_energy_split` proves

    sum_j Z_j^2/v_j = sum_j D_j^2/v_j + (sum_j Z_j)^2/V.

Two volume-preserving shears replace the last independent coordinate by the
total and subtract the appropriate shares of that total. The resulting law
factorizes exactly as the bridge law times N(0,V)
(`bridgeGaussian_factorization`). This proves the density formula and its
normalization without an assumed determinant or Gaussian integral in m
variables. Normalization is with respect to Lebesgue measure in the free
coordinates, not Euclidean surface measure on the hyperplane.

For Q(x)=sum_j (zeroSumLift x)_j^2/v_j, Lean proves

    E_bridge Q = m,
    Pr_bridge{Q >= R^2} <= m/R^2,                    R>0,
    Pr_bridge{some D_j^2 >= R^2 v_j} <= m/R^2.

These are `bridgeEnergy_integral`, `bridgeGaussian_energy_tail`, and
`bridgeGaussian_coordinate_tail`. The bound tends to zero uniformly over
positive variance vectors, even if the variances vary with R
(`bridgeGaussian_tail_tendsto`). These particular bounds use the second moment. The newer
`gaussianTiltWeight_tail` also proves an exponential tail bound under linear
exponential weighting, described below. The zero-dimensional
case m=0 is included.

## From a central estimate to a global estimate

There is no need to assume a separate tail estimate for an approximating
normalized density f. If g is the proved Gaussian density and

    |f(x)/g(x)-1| <= epsilon       whenever Q(x)<R^2,

then `gaussian_local_to_global` proves both

    integral_{Q>=R^2} f <= epsilon + m/R^2,
    (1/2) integral |f-g| <= epsilon + m/R^2.

The proof uses normalization to transfer the Gaussian tail control to f.
`centeredJitter_law_withDensity` identifies f with the density of the explicit
jitter kernel followed by subtracting a known mean, and
`centeredJitter_gaussian_global` supplies the same global estimate for that
actual density. Its central-window relative estimate is an explicit input.
It is not a theorem that this input holds automatically for every finite law.

## Entire energy windows and feasible-cell coverage

The following uses `b=m+1` blocks and `m` free coordinates. Put H=b/2,
v_i=n_i p q, c_i=n_i p, and Q(x)=sum_i (zeroSumLift x)_i²/v_i.
Assume p,q>0, p+q=1, K=Np, and the explicit numerical regime

    L>0, W>0, R,U>=0,
    R U + H <= L,
    2L <= n_i p, n_i q <= S,
    W <= n_i p q <= U².

`energy_window_feasible` rounds the free coordinates of x+c and determines
the final count by conservation. It proves that EVERY x with Q(x)<=R² lies
in the cell of a feasible count vector, all success/failure counts are positive,
and each full-coordinate rounding error is at most H. Feasibility is realized
by actual subsets in `BlockSample`, not by an assumed support predicate.
The H bound includes accumulation of the free rounding errors in the last
coordinate. Half-open cells and boundary points are covered.

Let D=RU+H. Define

    E = b*[3/(12L) + 8S*(D/(2L))³ + 2D/(2L)] + 3/(12L)
        + b*(2RUH+H²)/(2W).

`conserved_energy_window_log_estimate` proves for the actual centered jitter
density f and the identified Gaussian density g,

    f(x)>0,   |log f(x)-log g(x)| <= E       for every Q(x)<=R².

`conserved_energy_window_estimate` gives |f/g-1|<=exp(E)-1.
`conserved_energy_window_global` discharges the previously conditional global
assembly, giving half-L1 and jitter-tail bounds exp(E)-1+m/R² for R>0,S>=0.
There is no central-approximation or cell-coverage hypothesis left to supply.
`windowLogError_scaled_tendsto` proves E tends to zero at fixed R when
L=l r², S=s r², U=u r, W=w r², with l,w>0.

## Uniform exponential tilts, including normalizers

For coefficients t_i with |t_i|<=B, use the lattice score

    s_t(k)=sum_i t_i(k_i-n_i p)

and continuous score sum_i t_i (zeroSumLift x)_i. Their difference on each
feasible cell is at most b B H. Let P be the conserved count law,
Z_P=sum_k P(k) exp(s_t(k)), f_t the centered jitter density of the NORMALIZED
tilted law, and

    G_t(x)=exp(sum_i t_i (zeroSumLift x)_i) g(x),
    Z_G=integral G_t.

`conserved_tilted_energy_window` proves on the whole window

    |f_t(x) Z_P/G_t(x)-1| <= epsilon,
    epsilon = exp(E+b B H)-1.

All constants are independent of t within the coefficient box. This explicitly
accounts for the score variation between a lattice point and its jittered point.

The finite generating-function proof in `conserved_exponential_moment` gives

    Z_P <= exp(sum_i n_i t_i²)/P0       when |t_i|<=1,
    P0 = choose(N,K) p^K q^(N-K).

`tiltNormalizer_reciprocal` proves Z_P(t) Z_P(-t)>=1 and hence gives a positive
uniform lower bound too. `conditioningMass_inv_le` derives

    1/P0 <= exp(1/4) sqrt(2*pi*N*p*q)       for 0<K<N, K=Np.

The conditioning penalty is explicit; the moment bound itself is not asserted
to be constant in N. Chernoff bounds are proved from the finite generating
function, rather than supplied as exponential-moment assumptions.

For the Gaussian, a Young inequality and comparison to a bridge with doubled
variances prove integrability and

    1 <= Z_G <= M,
    integral_{Q>=R²} G_t <= M exp(-R²/8),
    M = exp(2 b U² B² + m log(2)/2).

The lower bound uses symmetry. The reference Gaussian is an identified
probability measure; the tilted normalizer is its explicitly defined integral,
with bounds derived rather than assumed. A closed-form tilted normalizer is
not needed for the comparison.

For a Chernoff parameter ell>=0 with B+ell<=1 and count threshold T>=0,
`conserved_weighted_box_tail` and `energy_tail_cell_coverage` show

    integral_{Q>=R²} f_t Z_P <= A,
    A = 2b exp(N(B+ell)²-ell T)/P0,

provided b(T+H)² < R² W. This condition ensures that a jittered point outside
the energy window must come from a count vector with at least one displacement
of absolute value >=T. The transfer uses the actual jitter Markov kernel.

The end-to-end theorem `conserved_tilted_global` now proves BOTH

    |Z_P-Z_G| <= epsilon M + A + M exp(-R²/8),
    (1/2) integral |f_t-G_t/Z_G| <= epsilon M + A + M exp(-R²/8).

Only the displayed numerical regime, conservation and coefficient bounds are
inputs. Local density estimates, coverage, moments, tails and normalizer
agreement are conclusions of earlier proofs, assembled by this theorem.

## A vanishing growing-window budget

`tilted_window_rate_tendsto` first proves central convergence on a fixed window
for coefficients bounded by B/r on the count scale r². To make the global
bound vanish while keeping the conditioning penalty, the newer module
`LeCamGrowingTiltWindow` uses this convenient reparameterization:

    L=l r^8, S=s r^8, U=u r^4, W=w r^8,
    window radius=rho r, tilt bound=B/r^4,
    ell=a/r^3, T=tau r^5, N<=nu r^8.

Here the number of blocks and all lowercase constants are fixed. The tilt
scale is still the usual inverse square-root count scale. The central log
error expands into powers 1/r, 1/r³, 1/r⁴, 1/r⁶, 1/r⁸, 1/r¹¹, 1/r¹⁶ and tends
to zero (`growing_tilt_window_log_tendsto`). The Gaussian multiplier M becomes
constant. With kappa=a tau-2nu a²>0, the discrete tail is bounded by

    2b C0 exp(2nu B²) r^4 exp(-kappa r²),
    C0=exp(1/4) sqrt(2*pi*nu*p*q),

and the Gaussian tail is bounded by M exp(-rho² r²/8).
`conserved_uniformTiltError_le_growing` derives this majorant for the actual
conditioning mass; `growingTiltBudget_tendsto` proves the complete majorant
tends to zero when l,w,rho,kappa are positive. These are kernel-checked bounds
and limits, not an informal asymptotic claim.

Applications still verify the numerical regime of `conserved_tilted_global`.
It is compatible with this schedule: the size condition compares order r^5
with order r^8, and strict limiting coverage slack b tau²<rho² w gives the
required tail-cell condition for sufficiently large r. Taking a sufficiently
small positive a makes kappa positive. The bounds are deliberately conservative;
no optimal convergence rate is claimed.

## Remaining continuum work

The finite-dimensional central, coverage, uniform tilt and tail obligations
are discharged under explicit numerical hypotheses. What remains for the
proposed continuum theorem is to specify the path-space Gaussian experiment
and smoothness class, verify a block schedule, control score discretization and
reconstruction uniformly, and connect the continuous comparison to the desired
experiment-distance statement. Increasing block dimension requires tracking
the displayed dimension-dependent constants or a justified two-stage limit.

The conserved exponential-moment proof here uses conditioning and a polynomial
penalty. A dimension- and sample-uniform path-score moment bound by Maclaurin's
inequality is a separate possible route; it is not claimed as proved here.

No executable sampler or floating-point interval evaluator is supplied. The
kernels are explicit, noncomputable mathematical definitions in Lean.

## Verification

Run `python3 scripts/check_certified_lecam.py`. The checker recompiles the
package, rejects warnings, audits named definitions/theorems/instances for
nonstandard axioms, and records source hashes in `CertifiedLeCamVerification.json`.
