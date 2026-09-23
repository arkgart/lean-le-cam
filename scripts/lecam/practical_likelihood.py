"""Rigorous numerical likelihood certificates for conserved binary samples.

Every comparison uses integer outward rounding and rational Taylor bounds.
The Lean package proves the partition recurrence and the TV certificate, but
this Python interval evaluator is independently tested, not Lean-extracted.
This certifies score coarsening for the specified score, not continuum Gaussian
approximation or uniformity over an infinite score class.
"""
from __future__ import annotations
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
from decimal import Decimal, localcontext
import argparse
import json
from pathlib import Path
from threshold_audit import exp_interval, decimal_string

BITS = 96
SCALE = 1 << BITS


@lru_cache(maxsize=None)
def exp_dyadic(x: F) -> tuple[int, int]:
    lo, hi = exp_interval(x, terms=48)
    return (lo.numerator*SCALE//lo.denominator,
            (hi.numerator*SCALE+hi.denominator-1)//hi.denominator)


def partition_interval(scores: list[F], k: int) -> tuple[F, F]:
    """Coefficient of z**k in product(1 + exp(score_i)*z), O(Nk).

    Integer entries represent dyadic lower/upper bounds, not probabilities;
    Python arbitrary precision also prevents overflow of binomial coefficients.
    """
    if not 0 <= k <= len(scores):
        raise ValueError('Invalid conserved occupancy')
    lo, hi = [0]*(k+1), [0]*(k+1)
    lo[0] = hi[0] = SCALE
    for i, score in enumerate(scores):
        a, b = exp_dyadic(score)
        for j in range(min(k, i+1), 0, -1):
            lo[j] += lo[j-1]*a//SCALE
            hi[j] += (hi[j-1]*b+SCALE-1)//SCALE
    return F(lo[k], SCALE), F(hi[k], SCALE)


def likelihood_certificate(s: list[F], t: list[F], k: int, epsilon: F) -> dict:
    if len(s) != len(t) or epsilon < 0:
        raise ValueError('Mismatched score lengths or negative target')
    zs, zt = partition_interval(s, k), partition_interval(t, k)
    zcross = partition_interval([2*a-b for a, b in zip(s, t)], k)
    # Exact upper enclosure: Z_t Z_(2s-t) / Z_s**2.
    ratio = zt[1]*zcross[1]/zs[0]**2
    upper_square = (ratio-1)/4
    assert upper_square >= 0
    # Upward rounded display, independent of the decision comparison.
    units = 10**9
    numerator = (upper_square.numerator*units**2+upper_square.denominator-1)//upper_square.denominator
    root = isqrt(numerator)
    if root*root < numerator:
        root += 1
    return {
        'N': len(s), 'K': k,
        'tv_upper_bound_rounded_up': decimal_string(F(root, units)),
        'target': str(epsilon),
        'passes_exact_rational_certificate': ratio <= 1+4*epsilon**2,
        'ratio_upper_numerator': str(ratio.numerator),
        'ratio_upper_denominator': str(ratio.denominator),
        'lean_certificate_theorem': 'tiltedLaw_tv_le_of_partition',
    }


def demo(n: int, blocks: int, epsilon: F = F(1, 20)) -> dict:
    root = isqrt(n)
    if root*root != n or n % 2 or n % blocks:
        raise ValueError('Demo requires an even square N divisible by blocks')
    # R=1 example g(t)=t on [0,1], fine left endpoints, continuum cell means.
    # p=q=1/2, so sqrt(Npq)=sqrt(N)/2. Centering constants cancel.
    s = [F(2, root)*F(i, n) for i in range(n)]
    t = [F(2, root)*F(2*(i*blocks//n)+1, 2*blocks) for i in range(n)]
    result = likelihood_certificate(s, t, n//2, epsilon)
    result['blocks'] = blocks
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    report = {
        'scope': 'Actual fixed-count likelihood: g(t)=t versus its cell means, R=1',
        'uniform_over_lipschitz_ball': False,
        'full_continuum_gaussian_error_certified': False,
        'interval_evaluator_lean_verified': False,
        'arithmetic': f'Outward-rounded {BITS}-bit dyadic intervals; exact rational decisions',
        'examples': [demo(n, m) for n in (64, 256, 1024) for m in (4, 8, 16)],
    }
    content = json.dumps(report, indent=2)+'\n'
    if args.output:
        args.output.write_text(content)
    print(content, end='')


if __name__ == '__main__':
    main()
