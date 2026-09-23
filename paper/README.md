# Sharp Gaussian reconstruction and a Le Cam limit

The manuscript is `paper.tex`. It is self-contained LaTeX: figures and references
are embedded; no external images, bibliography database, or shell escape is
required. The compiled PDF is `paper.pdf`.

## Build

With a standard TeX Live installation:

```sh
mkdir -p build
latexmk -norc -pdf -interaction=nonstopmode -halt-on-error -outdir=build paper.tex
```

`reproduce_tables.py` reproduces the illustrative normal-CDF table and checks the
algebraic expansion of the explicit block budget with exact rational arithmetic.
The decimal values are not interval enclosures or Lean-certified numerics.

## Mathematical scope

- Exact worst-case error of Gaussian noise completion at M = 2^j coordinates.
- Asymptotically sharp minimax reconstruction over **all** Markov kernels for
  that fixed observation scheme; constant R / sqrt(24 pi).
- Uniform fixed-total binary-to-Gaussian equivalence along the verified balanced
  diagonal design, on a fixed bounded Lipschitz ball.
- Explicit finite-block approximation budget and parameter-independent kernels.
- Three-partition finite likelihood certificate.

The finite-M minimax value is bracketed, not identified exactly. The Gaussian
constant is not a sharp discrete-to-Gaussian convergence constant. The binary
limit does not cover every sample size or provide a practical uniform threshold.
The refined Gaussian term in equations (6.10)--(6.11) is a paper-level consequence
of checked components; the named full-assembly Lean theorem retains its older
larger bound. Corollary 2.2 and general decision-transfer prose are also direct
mathematical consequences rather than separately audited new declarations.

## Formal source and audit provenance

The accompanying proof library is this repository. The snapshot audit is
`../verification/sharp-reconstruction-audit.json`. It records 117 modules, 1,083 public
declarations, zero warnings, and only `propext`, `Classical.choice`, `Quot.sound`.
The 118 source hashes include the generated audit module in addition to the
117 audited modules. Every recorded hash was matched against the local
standalone package when preparing the paper.

Toolchain: Lean 4.30.0-rc2.
Configured mathlib revision: `5450b53e5ddc75d46418fabb605edbf36bd0beb6`.
The original audit used a prepared dependency source cache without independently
verifiable Git metadata. It checked the toolchain and recorded source hashes;
it does not independently attest the cache's Git revision. A fresh checkout
and build against the pinned dependency is the independent reproduction route.

From the proof package root:

```sh
lake exe cache get
lake build
python3 scripts/check_package.py
python3 scripts/check_certified_lecam.py --dependency-root .lake/packages/mathlib
```

The repository is `arkgart/lean-le-cam`. The sharp proof extension, its audit,
and this manuscript are included together. The initial release predates the
sharp extension. No DOI or archival publication is claimed.

The mathematical statement mapping is in Table 2. Most declarations are in
`OptimalQuadrature.LeCamBlock`; `gaussianSequence_eventError_iff` is in
`OptimalQuadrature.LeCamLikelihood`.

## Verification of this manuscript

The TeX was compiled with TeX Live and its cross-references checked. Every PDF
page was rendered and visually inspected. The sharp formulas were compared
against the Lean statements; the block budget against its defining scalar
expressions; and the numerical table against an independent evaluation.
This is a manuscript review, not a new Lean proof run. The copied audit records
the preceding proof build.
