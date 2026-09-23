# Certified Le Cam comparison and likelihood estimates

The package now includes a proved uniform continuum equivalence for actual
fine-grid conserved binary observations on a balanced diagonal design, over
one fixed bounded Lipschitz score ball. See
[LeCamFullContinuum.md](LeCamFullContinuum.md) for the exact model, kernels,
vanishing error, integral-energy identity, and scope.

The finite comparison, decision-transfer, mixture-exclusion, conditioned local
limit, and likelihood estimates remain available independently. The complete
continuum theorem discharges the former coordinate, tail, fine-site grouping,
and schedule obligations. The selected schedule is existential and uses
conservation fraction 1/2; it does not assert arbitrary fractions, every sample
size, or a practical numerical threshold.

The selected continuum parameter class is now a fixed bounded Lipschitz ball.
The package constructs a standard-Borel conditional reference kernel and proves
uniform Gaussian observation/reconstruction error `2 exp(R²) R/m`, conditional
on three explicit Gaussian score-law identities. It also proves a conserved-path
counterexample to inferring full equivalence from barrier-payoff agreement.
These are the earlier conditional path-route results; the direct-energy theorem is in `LeCamFullContinuum.md`.

The direct Dirichlet-energy route now improves this to TV error at most half
the residual energy norm, using an exact Gaussian affinity calculation. It
requires no continuous random-path model. Under the explicit coefficient-to-energy
identification, the Lipschitz-ball rate is `R/(2m)` in both directions. See
`LeCamDirichletEnergy.md` for that general interface; the conserved instantiation is now proved in `LeCamFullContinuum.lean`.

The Gaussian sequence target is now an actual countable product measure.
Its explicit reconstruction fills discarded coordinates with independent
Gaussian noise. Lean proves its exact output law, residual-energy TV error,
controlled-band cosecant repayment, and two-way discrete comparison assembly.
The finite comparison premises are now discharged on the balanced diagonal design.
See `LeCamFullContinuum.md`; `LeCamGaussianSequenceRealization.md` records the earlier generic interface.

Import `OptimalQuadrature.CertifiedLeCam`. All declarations live in
`OptimalQuadrature.FiniteLeCam`, except the measure-level likelihood and bridge
score results in `OptimalQuadrature.LeCamLikelihood` and the block local-limit
results in `OptimalQuadrature.LeCamBlock`. The log-Vandermonde
connection also imports `OperatorCore` and `FiniteDiscriminantHessian`; their
public definitions and theorems are included in the audit. No unrelated PDE
developments are imported.

## What Lean proves

For finite sample spaces, `Law` is a normalized nonnegative real probability
table and `Kernel` is a stochastic matrix. The parameter space may be infinite.
We use TV = one half of the sum of absolute mass differences.

`Randomization P Q ε` contains one parameter-independent kernel K and a proof
that TV(K Pθ, Qθ) ≤ ε for every θ. `Equivalence` contains such maps in both
directions. `deficiency` is the infimum of admissible uniform error budgets;
`distance` is the maximum of the two directed deficiencies.

| Module | Proved capability |
|---|---|
| `FiniteLeCam` | TV contraction, sharp bounded-loss transfer, explicit kernel composition with additive error |
| `LeCamCoupling` | Both comparison kernels constructed from a full-support reference coupling; likelihood-ratio discrepancy controls both errors |
| `LeCamSufficiency` | Deficiency and distance; exact reconstruction by a uniform fiber kernel when every model law is constant on each fiber |
| `LeCamDistance` | Distance symmetry, zero self-distance, triangle inequality, composition through exact quotients, convergence from vanishing certified budgets |
| `LeCamDecision` | Transfer of randomized finite-action decision rules; optimal worst-case risks differ by at most the actual Le Cam distance |
| `LeCamMixture` | Comparison survives arbitrary probability mixtures, with coordinate integrability explicit |
| `LeCamExclusion` | A strict separating-test margin excludes every mixture in the specified model, accounting separately for approximation, numerical, and observational errors |
| `ConservedLeCamExperiment` | Actual normalized exponential laws on fixed-count binary configurations; conservation removes common coefficient shifts exactly; exact log-likelihood formula |
| `LeCamExponentialStability` | Uniform score error δ implies TV ≤ exp(2δ)−1 and supplies identity comparison kernels in both directions |
| `LeCamExamples` | A nonconstant four-state exponential family has an exact two-state quotient; no mixture can violate its ancillary-mean constraint |
| `LeCamLikelihood` | On a general probability space, centered scores with second exponential moments ≤ M and mean-square error ≤ r² have normalized half-L1 likelihood error ≤ 2 sqrt(M) r |
| `LeCamUniformLikelihood` | Uniform likelihood and normalizer convergence, including root-n and log/root-n rate conversions |
| `LeCamBridgeScore` | A common path coupling and a uniform discrete-variation bound give uniform score coupling by summation by parts |
| `ConservedLeCamBridgeScore` | The bridge-score exponential law equals the existing conserved binary experiment exactly |
| `LeCamReferenceReconstruction` | Explicit reference conditional reconstruction for arbitrary finite statistic fibers, with reference-law preservation |
| `LeCamDiscriminantDefect` | Doubly centered reconstruction residual, quadratic energy gap, and per-parameter TV and equivalence certificates |
| `LeCamLogVandermonde` | Actual circle half-curvatures supply inverse chord weights and an explicit discriminant reconstruction bound; connection to OperatorCore quadratic forms |
| `LeCamGaussianLikelihood` | Actual Gaussian score laws imply the exponential-moment budget and exact normalizer; uniform likelihood bound ≤ 2 exp(V) r_n |
| `LeCamStirlingBound`, `LeCamBlockLocalLimit`, `LeCamConditionedLocalLimit` | Derived Robbins bound, entropy jet, conditioned Gaussian-profile local estimate with an explicit vanishing central-window rate |
| `LeCamBlockCounting` | Exact choose(N,K) sample cardinality and product-of-choose fiber cardinality; actual conserved count probabilities |
| `LeCamJitterKernel`, `LeCamBlockReconstruction`, `LeCamConservedBlockKernel` | Actual continuous Markov kernels, feasible-count decoding in m−1 dimensions, exact uniform-fiber reconstruction, optional affine normalization |
| `LeCamJitterDensity` | Actual jitter density, end-to-end local estimate for that density, explicit quadratic cell-variation bound |
| `LeCamGaussianBridgeAlgebra`, `LeCamGaussianBridgeCoordinates`, `LeCamGaussianProductDensity`, `LeCamGaussianBridgeDensity`, `LeCamGaussianBridgeLaw`, `LeCamGaussianBlockProfile` | Actual Gaussian projection law, volume-preserving conservation coordinates, density identification, exact normalization of the local-limit profile |
| `LeCamGaussianBridgeTails` | Exact precision moment m and uniform m/R² energy and coordinate tail bounds |
| `LeCamGaussianTailTransfer`, `LeCamJitterGaussianGlobal` | Generic central-to-global jitter tail and half-L1 assembly |
| `LeCamEnergyWindowRounding`, `LeCamCountLocalBound`, `LeCamEnergyWindowEstimate` | Derived feasible-cell coverage, positive interior counts, whole-window density comparison and actual conserved-law global bound |
| `LeCamConservedExponentialMoments`, `LeCamUniformCountTilts`, `LeCamNormalizedCountTilts`, `LeCamConditioningPenalty` | Finite generating-function moment bounds, Chernoff tails, normalizer lower bounds, explicit square-root conditioning penalty |
| `LeCamGaussianExponentialTilts`, `LeCamTiltedEnergyWindow`, `LeCamJitterTailTransfer` | Uniform tilted central comparison including score-cell variation, exponential Gaussian tails and actual jitter tail transfer |
| `LeCamTiltedDensityAssembly`, `LeCamUniformTiltedGlobal` | Uniform partition-function and normalized half-L1 error from explicit numerical hypotheses, with all analytic inputs derived |
| `LeCamTiltWindowRate`, `LeCamGrowingTiltWindow` | Vanishing tilted central error and growing-window global majorant at fixed dimension, including the conditioning penalty |
| `LeCamLipschitzDiscretization`, `LeCamGaussianPathDiscretization` | Uniform coefficient error and Gaussian likelihood rate `2 exp(R²) R/m`, under explicit Gaussian score-law identities |
| `LeCamPathReconstruction`, `LeCamMeasureEventError`, `LeCamPathRandomization`, `LeCamGaussianGridRandomization` | Constructed standard-Borel reference conditional kernel; exact reconstruction of statistic-measurable tilts; two-way all-event approximation and conditional uniform Gaussian grid equivalence |
| `LeCamScoreCorrection`, `LeCamBarrierObstruction`, `LeCamCosecantCorrection` | Correction residual bound, scalar-shift cancellation, conserved-path barrier obstruction, exact dyadic sine telescope and inverse-multiplier positivity limitation |
| `LeCamDirichletEnergy`, `LeCamGaussianEnergyAffinity`, `LeCamSpectralEnergy` | Exact Gaussian affinity and orthogonal likelihood factorization; dimension-free TV and reconstruction bounds from residual energy; spectral tail rate and energy-ball obstruction |
| `LeCamGaussianRealization`, `LeCamFiniteGaussianShift`, `LeCamCylinderExtension`, `LeCamGaussianSequenceEnergy` | Actual infinite Gaussian product; finite likelihood identification; all-event infinite energy comparison |
| `LeCamEventProduct`, `LeCamGaussianSequenceKernel` | Contractive independent-noise reconstruction, exact output law, infinite-sequence spectral tail rate |
| `LeCamCosecantRemainder`, `LeCamDiscreteGaussianAssembly`, `LeCamCosecantSpectralSchedule` | Quadratic inverse-sinc remainder, statistical energy repayment, conditional two-way discrete assembly, and a uniform `R/(N+1)` cutoff/correction schedule |

The original uniform-fiber quotient is now supplemented by reference
conditional reconstruction for nonuniform fibers. A zero discriminant defect
certifies exact reconstruction; a quantitative defect bound certifies an
approximate quotient. This new prior-based energy argument requires a finite
parameter set and explicitly tracks prior atoms and alphabet sizes. See
`LeCamDiscriminantGaussian.md` for its formulas and the source-document analysis.

## Central kernel construction

Let C(x,y) be a coupling of full-support reference laws p₀ and q₀. The package
defines, independently of θ,

```
K(x,y) = C(x,y) / p₀(x)
L(y,x) = C(x,y) / q₀(y).
```

Lean proves that these are stochastic kernels and that both errors are bounded
by

```
Dθ = (1/2) Σx Σy C(x,y) |Pθ(x)/p₀(x) − Qθ(y)/q₀(y)|.
```

Consequently, a uniform bound Dθ ≤ ε yields `distance P Q ≤ ε`.
The kernels and the reduction to likelihood error are proved. A small bound on
Dθ for a particular approximation must still be established. In particular,
this finite theorem does not establish a coupling with a Brownian bridge.

## Decision and mixture meaning

For every finite action set and loss function taking values in [0,1],
`minimax_sub_le_distance` proves

```
|inf_D sup_θ Risk(Pθ,D) − inf_D sup_θ Risk(Qθ,D)| ≤ distance P Q.
```

The Lean definition uses the equivalent infimum of achieved uniform risk
bounds, avoiding any assumption that an optimal rule exists. Sample and action
spaces and the parameter space are nonempty where required. All decision rules
are parameter-independent stochastic matrices.

For every probability measure μ for which the coordinate laws are integrable,
the same kernel works after mixing:

```
TV(K ∫Pθ dμ, ∫Qθ dμ) ≤ ε.
```

This permits continuous and infinite-support latent mixing distributions; it
is not restricted to finitely many mixture components.

Suppose f is a test on Q with values in [0,1]. Let its computed component means
be bounded by B, with certified numerical error η. If a population law on P's
sample space has pulled-back test mean within obsError of value, then

```
B + η + ε < value − obsError
```

excludes that law from every such mixture of P. This is
`Randomization.excludes_mixture`. Exclusion is relative to the specified family
P. This theorem does not assert that all conceivable latent models are ruled
out. It also does not turn an empirical mean into a population bound: a sampling
confidence theorem must supply the observational premise.

## Actual conserved experiment and example

`BinaryFiber N K` consists of binary strings x with Σ xᵢ = K.
`conservedBinaryExperiment N K scale g` is the normalized law

```
P_g(x) ∝ exp((Σᵢ gᵢ xᵢ) / scale).
```

The sample space is assumed nonempty. The common-shift identity holds exactly:
P_(g+c) = P_g, because the change in every score is the same cK/scale.
The purely algebraic theorem even holds for Lean's totalized division at scale
zero. A Gaussian scaling application must separately select a positive scale,
for example sqrt(N p(1−p)), and verify its regime.

For the concrete family Pθ(a,b) ∝ exp(θa) on two binary coordinates, Lean proves
exact equivalence with observation of a alone, using a fair random b for
reconstruction. It also proves Eμ[b] = 1/2 under every integrable mixture.
An observed population law with |E[b]−3/4| ≤ 1/8 is therefore excluded. This is a
small checkable demonstration, not an assertion that the full temporal/card
model has already been transported to a Gaussian experiment.

## Remaining obligations for the proposed continuum theorem

The general score-coupling route is detailed in `LeCamLikelihood.md`. The
block randomization route now separately derives whole-window coverage and
uniform tilted global half-L1 bounds. Its growing-window majorant tends to zero
at fixed block dimension; see `LeCamConditionedBlockLocalLimit.md` for the exact
regime. The reference Gaussian is identified and normalized, and the actual
conserved exponential-moment and tail estimates are proved with their explicit
conditioning penalty.

1. Realize the Gaussian energy-coordinate experiment with compatible centering,
   count regime, normalization, and observable projections. A continuous
   Gaussian bridge path model is an optional alternative, not a requirement.
2. Verify a block schedule satisfying the finite-dimensional numerical regime,
   and control the dimension-dependent constants or justify the two-stage limit.
3. Bound conserved path-score discretization uniformly over that smoothness
   class. Gaussian reconstruction is now proved conditional on the score-law
   identities in item 1. The sample-uniform conserved path-score
   moment estimate proposed through Maclaurin's inequality is still separate
   from the proved conditioning-based block bound.
4. Connect these measure-level randomizations and errors to the complete
   continuum experiment-distance theorem. The common path-coupling route is an
   alternative, not an already constructed coupling of the full experiments.

`distance_tendsto_zero_of_certificates` checks the finite implication from a
vanishing budget; it does not prove that the Gaussian budget exists. Likewise,
Le Cam equivalence transfers statistical decisions but does not by itself
preserve an internal conditional-independence or latent-capacity factorization.

## Reproduce the checks

With a hydrated build of the mathlib revision pinned by `lake-manifest.json`:

```
python3 scripts/check_certified_lecam.py --dependency-root /path/to/prepared/mathlib
```

On this machine the script defaults to the existing hydrated cache. It writes
package artifacts under `tmp/lean-lecam/verified` and missing mathlib artifacts
under `tmp/lean-lecam/mathlib`, never into the dependency checkout. The
script recompiles the package in dependency order, prints transitive axioms for
every named public definition, theorem, and instance, rejects warnings or nonstandard axioms, and
records source hashes in `CertifiedLeCamVerification.json`.

`CertifiedLeCamBuild.txt` and `CertifiedLeCamAudit.txt` contain the actual output.
Only `propext`, `Classical.choice`, and `Quot.sound` are allowed by the checker.
The source-archive dependency cache has no Git metadata; the report distinguishes
the project's pinned revision from an independently checked dependency Git
revision. The compiler toolchain is checked in either case.

The package uses noncomputable real-valued definitions. Explicit formulas for
kernels are supplied, but no executable numerical sampler or interval evaluator
is claimed. This is a checked local development of classical finite comparison
results and their application interfaces, not a claim of new mathematics or an
already accepted mathlib contribution.


## Complex coefficient extraction and uniform conserved moments

The package now imports eight further modules through `CertifiedLeCam.lean`.
`LeCamUniformConservedMoments.conserved_normalized_score_moment` proves a
population-uniform exponential budget for the actual conserved count law.
`LeCamBernoulliLogJet` supplies the actual local logarithm, an explicit cubic
Taylor polynomial with fourth-order remainder, and its fractional
renormalization bound. See [LeCamComplexRenormalization.md](LeCamComplexRenormalization.md)
for constants and scope. This closes the previously reported exponential-moment
obstruction. The subsequent modules now also establish score discretization,
whitening, and the balanced-design continuum Le Cam instantiation.

## Conserved score discretization and exact whitening

The package now includes actual conserved-score discretization, exact tilted
Gaussian bridge whitening, and two-way count/Gaussian assembly under explicit
finite design inequalities. `conserved_lipschitz_whitened_gaussian` combines
the score and local-limit errors. The infinite-sequence wrapper uses the actual
kernels and proves exact decoding. Its former continuum mean and discarded-energy
premises are now discharged in `LeCamFullContinuum.lean`. See
[LeCamFullContinuum.md](LeCamFullContinuum.md) for the completed theorem and
[LeCamScoreWhiteningAssembly.md](LeCamScoreWhiteningAssembly.md) for the earlier finite interfaces.


### Practical likelihood estimates

`LeCamPracticalLikelihood` proves a three-partition-sum TV certificate for
actual fixed-occupancy likelihoods, with a proved coefficient recurrence.
`LeCamPracticalAssembly` composes that certificate with both statistical
randomizations. The sharper `conserved_whitened_gaussian_sharp` removes the
central Gaussian normalizer multiplier. For pointwise radius-one examples,
interval calculations at N=64 already bound score coarsening by 3.64% with
four cells. This is not a full uniform continuum threshold. See
[LeCamPracticalLikelihood.md](LeCamPracticalLikelihood.md) for precise scope
and the Python-versus-Lean verification boundary.
