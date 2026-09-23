# Completed continuum equivalence on a balanced diagonal design

The end-to-end theorem is
`OptimalQuadrature.LeCamBlock.full_continuum_leCam_equivalence`
in [LeCamFullContinuum.lean](LeCamFullContinuum.lean).
It compares the **actual individual-site conserved binary experiment** with
**one fixed infinite Gaussian experiment**, uniformly over a fixed bounded
Lipschitz score ball. It has no local-limit, coordinate-identification,
tail-energy, or eventual-design assumptions.

## Exact scope

Fix $R\ge0$ and let

$$
\mathcal G_R=\{g: |g(t)|\le R,\quad
 |g(t)-g(s)|\le R|t-s|\quad(s,t\in[0,1])\}.

$$
At resolution $j$, there are $M_j=2^j$ equal blocks. A proved diagonal
selection chooses an integer $k_j\ge j$, independent of $g$. Each block
contains $b_j=2(k_j+1)^8$ binary sites, and exactly
$K_j=M_jb_j/2$ of the $N_j=M_jb_j$ sites are occupied.

The fine sites in block $i$ have positions

$$
 t_{i,s}=\frac{i}{M_j}+\frac{s}{M_jb_j},
 \qquad 0\le i<M_j,\quad 0\le s<b_j.

$$
Starting from the uniform law on configurations with exactly $K_j$ occupied
sites, the parameter $g$ tilts the law by the normalized score

$$
 S_{j,g}(x)=\frac{1}{\sqrt{N_j/4}}
     \sum_{i,s}g(t_{i,s})(x_{i,s}-1/2).

$$
Its probability is proportional to $\exp S_{j,g}$. This is
`continuumSiteLaw`; its coefficients are evaluated at individual fine sites,
not replaced in the theorem statement by block averages.

## One continuum experiment, compatible at every resolution

Let $a_{j,i}$ be the **integral average** of $g$ on the $i$-th dyadic cell.
Apply the recursive orthogonal averaging/detail transform to
$a_{j,i}/\sqrt{M_j}$, and delete coordinate zero, the conserved constant mode.

The first $M_j$ coordinates are preserved exactly at every later refinement.
They therefore define a single infinite sequence $u(g)$. The target is

$$
 Q_g=\bigotimes_{r\ge0}\mathcal N(u_r(g),1).

$$
It is independent of $j$, $k_j$, and the sample size.

The proofs identify the energy exactly:

$$
 \sum_{r\ge0}u_r(g)^2
   =\int_0^1\left(g(t)-\int_0^1 g(s)\,ds\right)^2dt.

$$
Moreover,

$$
 0\le \int_0^1(g-\bar g)^2-
       \sum_{r<M_j}u_r(g)^2
   =\sum_{r\ge M_j}u_r(g)^2
   \le \frac{R^2}{M_j^2}.

$$
The finite-set and infinite-series tail statements are both proved. Relevant
theorems are `continuumScoreCoordinates_prefix`,
`continuumScoreCoordinates_tail`, `continuumEnergy_split`,
`continuumEnergy_eq_centeredL2`, and
`continuum_L2_tail_identification`.

## The actual randomizations

The forward kernel `continuumBinaryForward`:

1. counts occupied sites in each block;
2. jitters the free counts and subtracts their known centering;
3. restores independent Gaussian noise in the conserved direction and whitens;
4. applies the verified orthogonal dyadic rotation;
5. fills omitted coordinates with independent standard Gaussian noise.

The reverse kernel `continuumBinaryReverse`:

1. retains the finite prefix and undoes the dyadic rotation;
2. unwhitens, rounds, and checks count feasibility;
3. draws a uniform binary configuration with those counts.

Both kernels depend on the design, not on $g$. Uniform reconstruction is
exact for the intermediate block-score experiment. Fine-site score
discretization pays for the difference from the actual experiment.

## Uniform error and the order of quantifiers

Write $C_R=\operatorname{normalizedScoreBudget}(R,1/4)$. A proved common
bound for both directions is

$$
 B_j(R)=
 C_R\frac{R+1}{2^j}(C_1+2C_R)
 +\frac1{j+1}+\frac{R+1}{2^{j+1}}.

$$
The three terms are, respectively, individual-site score replacement,
the finite conditioned local limit, and infinite Gaussian tail repayment.
`fullContinuumBudget_tendsto` proves $B_j(R)\to0$.

Precisely, for every $\varepsilon>0$, there exists $J$ such that for every
$j\ge J$ and **every** $g\in\mathcal G_R$,

$$
 \sup_A|P_{j,g}\mathsf F_j(A)-Q_g(A)|\le\varepsilon,\qquad
 \sup_B|Q_g\mathsf R_j(B)-P_{j,g}(B)|\le\varepsilon.

$$
Here $\mathsf F_j,\mathsf R_j$ are the forward and reverse kernels.
The sup notation here abbreviates the proved bound on every measurable event;
Lean states the event bounds directly.

## What the verified schedule establishes

At a fixed block count the explicit finite numerical regime eventually holds
for blocks of size $2(k+1)^8$, with error tending to zero uniformly over the
coefficient box. `balanced_gaussian_eventually` proves this fact, rather than
assuming it. `certifiedBlockSchedule` then selects a $k_j\ge j$ with common
finite error at most $1/(j+1)$. Both $k_j$ and the block count tend to infinity.

This is a **classical existence schedule** obtained by minimum selection from
a proved nonempty set. It is not an executable threshold finder, a practical
sample-size bound, an optimized rate in $N$, or a theorem for every sample
size. The conservation fraction here is exactly $1/2$. Uniformity on an
unrestricted $L^2$ ball and a continuous random-path realization are not
claimed.

## Relationship to Schur elimination and epsilon calculus

The suggested Schur-complement construction motivates eliminating the average
and retaining the orthogonal detail. Here this is implemented directly by a
proved invertible Euclidean isometry, followed by exact Gaussian-law transport.
No graph-to-continuum identification is assumed.

The useful epsilon-calculus principle is that exact finite cancellation and
analytic repayment are separate obligations. Refinement identities are exact;
the discarded energy is bounded and proved to vanish. A nilpotent formal
parameter is never specialized to 1 to infer convergence. The new proofs do
not require the large chord or epsilon-calculus modules as dependencies.

## Verification

Run:
```sh
python3 scripts/check_certified_lecam.py --reuse-verified
```
The standalone audit rejects compiler warnings and permits only the standard
axioms propext, Classical.choice, and Quot.sound. See the
[standalone verification summary](../verification/initial-audit.json)
for the release counts, hashes, toolchain, and audit outcome. Running the
checker also writes the complete local `CertifiedLeCamVerification.json`.

## Requested stronger scope

The subsequent all-sample-size and practical-threshold request is tracked in
[LeCamAllSampleSizesStatus.md](LeCamAllSampleSizesStatus.md). The original
balanced-design theorem remains the completed theorem; the stronger all-N
comparison is not yet established. A new Lean proof shows that its current
published budget cannot give a practical radius-1, 5% threshold.
