# Practical likelihood certificates

The package now has a computable finite-sample alternative to the large global
moment estimate, and a sharper normalized Gaussian comparison. The original
uniform continuum theorem remains valid with its original bound.

## 1. A certificate for the actual conserved law

For scores s and t on the same finite reference law P, write

    Z(s) = E_P exp(s).

Lean proves

    TV(P_s, P_t)^2 <= (Z(t) Z(2s-t) / Z(s)^2 - 1) / 4.

Consequently, to certify TV <= delta, it suffices to check

    Z(t) Z(2s-t) <= (1 + 4 delta^2) Z(s)^2.

This is `tiltedLaw_tv_le_of_partition`. It uses the real conserved reference
law, without replacing fixed-count sampling by independent Bernoulli draws.
There is no limit in N, moment envelope, or Gaussian approximation in this
inequality. The reference must have positive mass on its finite state space;
uniform sampling over feasible configurations satisfies that condition.

For K occupied sites among N, with s(I) = sum_{i in I} a_i, the unnormalized
partition function is

    Z_K(a) = [z^K] product_i (1 + exp(a_i) z).

The common binomial factor cancels from the certificate. Lean proves both the
partition recurrence and its connection to exponential subset laws in
`subsetPartition_insert`, `subsetPartition_exp`, and
`subset_likelihood_certificate`. The recurrence costs O(NK) arithmetic
operations and O(K) stored coefficients, rather than enumerating choose(N,K)
configurations. Bit complexity also depends on precision and coefficient size.
Constants added to a score do not change its normalized law; thus the centered
score sum_i a_i(X_i-p) can be evaluated using sum_i a_i X_i.

## 2. Concrete radius-one examples

Take g(t)=t on [0,1], exactly K=N/2 occupied sites, fine times i/N, and M equal
cells. Replace g by its **continuum cell means** (j+1/2)/M. Divide the scores
by sqrt(Npq)=sqrt(N)/2, as in the existing conserved experiment. This g has
absolute bound 1 and Lipschitz constant 1.

The following are upward-rounded TV upper bounds, not simulation estimates:

| N | M=4 | M=8 | M=16 |
|---:|---:|---:|---:|
| 64 | 0.036320345 | 0.018035758 | 0.008798443 |
| 256 | 0.036191601 | 0.018071594 | 0.009020347 |
| 1024 | 0.036147274 | 0.018055595 | 0.009024770 |

Four cells already certify less than 5% **score-discretization** error for
these examples. Sixteen cells leave more than 4 percentage points of a 5%
error budget for the other comparisons. This is an error allocation, not a
certificate that those other errors meet it.

`scripts/lecam/practical_likelihood.py` computes rigorous rational Taylor
bounds for exponentials and propagates outward-rounded 96-bit dyadic bounds
through the partition recurrence. Python integers prevent overflow. The final
pass/fail decision is an exact rational comparison; floating-point arithmetic
is not used. The report retains the rational numerator and denominator of
each upper ratio. Six independent tests include direct subset enumeration,
binomial coefficients, constant-shift invariance, and rejection of a bad match.

**Trust boundary:** Lean verifies the mathematical criterion and recurrence.
The Python interval evaluator is independently tested, not extracted from Lean,
and its concrete partition enclosures are not individually checked by Lean's
kernel. Thus the table is a rigorous numerical interval calculation supported
by Lean theorems, not nine fully kernel-checked numerical corollaries.

Run:

    python3 scripts/lecam/practical_likelihood.py --output OptimalQuadrature/LeCamPracticalLikelihoodAudit.json
    python3 -m unittest discover -s scripts/lecam -p 'test_*likelihood.py'

The `likelihood_certificate(s,t,k,epsilon)` function accepts any rational arrays
of site log-weights. `demo` supplies the particular continuum-score example.

## 3. Normalization cancels the central moment factor

Let F and G be nonnegative unnormalized densities, W=integral G>0. If
|F-G| <= epsilon G on a central region and the complementary integrals are
bounded by A and B, Lean now proves

    TV(F/integral F, G/W) <= epsilon + (A+B)/W.

The old bound was epsilon M+A+B, where M bounded W from above. The new proof
keeps the division by W until the central term cancels. When W>=1, the simpler
bound epsilon+A+B follows. This removes the entire factor
exp(2*(m+1)*U^2*B^2 + m*log(2)/2) from the central term in the existing Gaussian
comparison. It does not remove that factor from the current Gaussian tail bound.

The sharper result is `conserved_tilted_global_sharp`. Its two actual
count/Gaussian randomizations are proved in `conserved_whitened_gaussian_sharp`.
The old theorem is retained as a corollary, so existing clients remain valid.

`partition_score_randomizations` then composes a finite partition certificate
of size delta with a Gaussian comparison of size epsilon, in both directions,
with total error delta+epsilon. Kernels remain parameter independent when the
supplied kernels are parameter independent.

## Scope still open

The numerical table concerns one specified score, at the displayed designs.
It is not uniform over the entire Lipschitz ball, is not a lower bound on the
actual TV distance, and does not establish a sample-size threshold for full
continuum Gaussian equivalence. Uniform partition control over the score ball,
sharper tail/local-limit constants, and the all-N continuum coordinate transport
remain separate obligations. The old sextillion-block obstruction applies to
the old sufficient bound, not to these exact finite likelihood certificates.
