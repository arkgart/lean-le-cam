# Certified Le Cam experiments in Lean

A standalone Lean 4 library for comparing statistical experiments with explicit
randomization and reconstruction kernels, certified likelihood errors, and
bounded-decision guarantees.

The initial release contains **112 proof modules and 1,012 audited public
declarations**. The audit permits only Lean's standard `propext`,
`Classical.choice`, and `Quot.sound` axioms. The entire local import closure is
included. The only external Lean dependency is pinned mathlib and its own
transitive dependencies.

## Build

Install [elan](https://github.com/leanprover/elan), Git, and Python 3.11 or newer.
From the repository root:

```sh
lake exe cache get
lake build
python3 scripts/check_package.py
python3 scripts/check_certified_lecam.py --dependency-root .lake/packages/mathlib
python3 -m unittest discover -s scripts/lecam -p 'test_*.py'
```

`lean-toolchain` pins Lean **v4.30.0-rc2**. Both `lakefile.toml` and
`lake-manifest.json` pin mathlib to
`5450b53e5ddc75d46418fabb605edbf36bd0beb6`. No sibling repository, local manuscript,
or absolute filesystem path is needed.

Import the package with:

```lean
import CertifiedLeCam
```

The original `OptimalQuadrature.*` module names and namespaces are retained so
that the audited proof text is unchanged. This repository does not import the
larger quadrature/PDE project. `OperatorCore` and `FiniteDiscriminantHessian`
are the two included supporting algebra modules.

## Main proved results

| Capability | Entry point |
|---|---|
| Finite experiments, explicit kernels, TV contraction | [FiniteLeCam](OptimalQuadrature/FiniteLeCam.lean) |
| Decision transfer and minimax risk comparison | [LeCamDecision](OptimalQuadrature/LeCamDecision.lean) |
| Arbitrary probability mixtures and exclusion by a separating test | [LeCamExclusion](OptimalQuadrature/LeCamExclusion.lean) |
| Exact conserved counting and fiber reconstruction | [LeCamBlockCounting](OptimalQuadrature/LeCamBlockCounting.lean), [LeCamTiltedSufficiency](OptimalQuadrature/LeCamTiltedSufficiency.lean) |
| Three-partition likelihood certificate and fixed-count recurrence | [LeCamPracticalLikelihood](OptimalQuadrature/LeCamPracticalLikelihood.lean) |
| Likelihood certificates composed with forward/reverse randomizations | [LeCamPracticalAssembly](OptimalQuadrature/LeCamPracticalAssembly.lean) |
| Sharper normalized density comparison and Gaussian whitening | [LeCamUniformTiltedGlobal](OptimalQuadrature/LeCamUniformTiltedGlobal.lean), [LeCamWhitenedBlockAssembly](OptimalQuadrature/LeCamWhitenedBlockAssembly.lean) |
| Actual infinite Gaussian laws and noise-fill reconstruction | [LeCamGaussianSequenceKernel](OptimalQuadrature/LeCamGaussianSequenceKernel.lean) |
| Uniform continuum equivalence on a certified balanced diagonal design | [LeCamFullContinuum](OptimalQuadrature/LeCamFullContinuum.lean) |

For finite exponential tilts with the same positive reference law, the practical
certificate is

\[
\operatorname{TV}(P_s,P_t)^2
\le \frac14\left(\frac{Z(t)Z(2s-t)}{Z(s)^2}-1\right).
\]

For exactly K occupied sites, the unnormalized partition sum is the coefficient
of degree K in `product_i (1 + exp(a_i) z)`. The proved recurrence enables
O(NK) arithmetic operations with O(K) stored coefficients. Integer bit complexity
also depends on precision and coefficient size.

## Sharp continuum reconstruction

Read the accompanying 18-page [paper](paper/paper.pdf), with editable
[LaTeX source](paper/paper.tex) and [reproduction notes](paper/README.md).

The extension audit covers **117 modules and 1,083 public declarations**, with
zero warnings and only the three standard axioms listed above. See the
[verification record](verification/sharp-reconstruction-audit.json).

The sharp reconstruction extension proves an exact worst-case bound for the
existing Gaussian noise-fill kernel. For the bounded Lipschitz score ball of
radius R, retain M = 2^j coordinates of the actual infinite Gaussian sequence.
With r = R/(sqrt(12) M), the worst-case total variation error is exactly

\[
F(r)=2\Phi(r/2)-1.
\]

For the minimax error over **all** Markov reconstruction kernels using this
same observation, the library proves

\[
\tfrac12F(2r)\le\delta_M\le F(r),\qquad
M\delta_M\longrightarrow R/\sqrt{24\pi}.
\]

The lower bound uses an explicit continuous alternating ramp with zero average
in every observed cell. Its two signs have identical observed laws and separated
full Gaussian laws. All bounds quantify over every measurable event.

See [the theorem and scope notes](OptimalQuadrature/LeCamSharpContinuumMinimax.md)
and [the Lean assembly](OptimalQuadrature/LeCamSharpContinuumMinimax.lean).
The exact finite-M minimax error is not identified. These are bounds for the
Gaussian reconstruction stage; the discrete-to-Gaussian error remains separate.

## Numerical examples

```sh
python3 scripts/lecam/practical_likelihood.py
python3 scripts/lecam/threshold_audit.py --radius 1 --error 0.05
```

The [executed notebook](notebooks/LeCam_Practical_Likelihood_Certificates.ipynb)
uses only Python's standard library for its calculations; Jupyter is needed only
to open and rerun it interactively. For g(t)=t, radius 1, N=64, K=32, and four
cell averages, outward-rounded interval calculations give score-discretization
TV at most 0.036320345. This concerns that specific score and design.

**Verification boundary:** Lean proves the criterion and partition recurrence.
The Python evaluator uses rational exponential bounds and outward-rounded
integer arithmetic, but is not extracted from Lean. Its concrete numerical
certificates are not individually checked by the Lean kernel. Numerical
reports and the notebook are demonstrations, not extra Lean theorems.

## Exact scope and open work

- The complete continuum theorem is uniform over a fixed bounded Lipschitz
  score ball, at conservation fraction 1/2, on a proved existential balanced
  diagonal schedule.
- It does not provide continuum equivalence for every integer sample size or
  a practical uniform 5% full-continuum threshold.
- Pointwise numerical likelihood certificates do not establish uniformity over
  the entire score ball.
- Mixture exclusion concerns the specified component family and requires an
  observational error bound; it does not establish causality or exclude
  unrestricted latent explanations.
- Reconstruction approximates a probability law; it does not recover a
  particular discarded observation.

Start with the [theorem guide](OptimalQuadrature/CertifiedLeCam.md),
[full continuum statement](OptimalQuadrature/LeCamFullContinuum.md),
[practical certificate guide](OptimalQuadrature/LeCamPracticalLikelihood.md),
and [remaining obligations](OptimalQuadrature/LeCamAllSampleSizesStatus.md).
Other included route/status notes document earlier conditional interfaces;
the full continuum statement and practical certificate guide define current scope.
Referenced research PDFs are background reading, not build dependencies.

## Verification and provenance

`python3 scripts/check_certified_lecam.py` compiles the package into `tmp/`,
rejects compiler warnings, and audits every named public declaration in its
module list. It also records source hashes and verifies the pinned dependency
revision when the dependency has Git metadata. A prepared mathlib checkout can
be supplied with `--dependency-root /path/to/mathlib`.

[The extraction manifest](verification/source-manifest.json) records the source hashes, including the sharp extension. [The release verification summary](verification/initial-audit.json)
records the standalone audit. CI independently fetches pinned dependencies,
builds the Lake project, runs the axiom audit, and checks the numerical scripts.
Generated build artifacts and local-path logs are excluded from version control.

No redistribution license has been selected for this repository.
