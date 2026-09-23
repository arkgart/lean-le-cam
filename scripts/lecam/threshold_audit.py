"""Exact-rational audit of the published continuum upper bound.

Uses rational alternating-series bounds for pi and positive Taylor-series bounds
for exp. This audits a proof bound, NOT the true Le Cam distance. It neither
certifies a new all-N theorem nor turns the existential block schedule into an
executable sampler. No floating-point value decides any reported inequality.
"""
from __future__ import annotations
import argparse
from fractions import Fraction as F
import json
from pathlib import Path
from decimal import Decimal, localcontext


def atan_interval(q: int, terms: int = 90) -> tuple[F, F]:
    x = F(1, q)
    partial = sum(((-1) ** k * x ** (2*k+1) / (2*k+1) for k in range(terms)), F(0))
    nxt = (-1) ** terms * x ** (2*terms+1) / (2*terms+1)
    return min(partial, partial+nxt), max(partial, partial+nxt)


def pi_interval() -> tuple[F, F]:
    a, b = atan_interval(5), atan_interval(239)
    return 16*a[0]-4*b[1], 16*a[1]-4*b[0]


def exp_interval(x: F, terms: int = 180) -> tuple[F, F]:
    if x < 0:
        lo, hi = exp_interval(-x, terms)
        return 1/hi, 1/lo
    terms = max(terms, int(x)+30)
    term = total = F(1)
    for k in range(1, terms+1):
        term *= x/k
        total += term
    first_omitted = term*x/(terms+1)
    ratio = x/(terms+2)
    assert ratio < 1
    return total, total+first_omitted/(1-ratio)


def moment_interval(radius: F) -> tuple[F, F]:
    pi = pi_interval()
    e = exp_interval(16*radius*radius+6*radius+F(1, 4))
    return pi[0]*e[0]/2, pi[1]*e[1]/2


def decimal_string(x: F, digits: int = 18) -> str:
    with localcontext() as ctx:
        ctx.prec = digits
        return str(Decimal(x.numerator)/Decimal(x.denominator))


def audit(radius: F, epsilon: F) -> dict:
    if radius < 0 or epsilon <= 0:
        raise ValueError('Require radius >= 0 and epsilon > 0')
    c, c1 = moment_interval(radius), moment_interval(F(1))
    coefficient = tuple((radius+1)*c[k]*(c1[k]+2*c[k]) for k in (0, 1))
    # The score term alone must be <= epsilon. This is a necessary condition
    # for this sufficient bound to work, NOT a necessary sample size in reality.
    blocks_lower = coefficient[0]/epsilon
    j = 0
    while coefficient[1]/2**j + F(1, j+1) + (radius+1)/(2*2**j) > epsilon:
        j += 1
    budget_lo = coefficient[0]/2**j + F(1, j+1) + (radius+1)/(2*2**j)
    budget_hi = coefficient[1]/2**j + F(1, j+1) + (radius+1)/(2*2**j)
    previous_lower = None if j == 0 else coefficient[0]/2**(j-1)+F(1, j)+(radius+1)/(2*2**(j-1))
    # A much coarser rational witness is easy to inspect without huge fractions.
    witness_blocks = (blocks_lower.numerator // blocks_lower.denominator // 10**15)*10**15
    assert F(witness_blocks) < blocks_lower
    assert budget_hi <= epsilon
    if previous_lower is not None:
        assert previous_lower > epsilon
    return {
        'radius': str(radius), 'target_event_error': str(epsilon),
        'computation': 'Exact rational interval arithmetic; decimals below are display only',
        'moment_constant_interval_display': [decimal_string(x) for x in c],
        'score_coefficient_interval_display': [decimal_string(x) for x in coefficient],
        'necessary_blocks_for_current_bound_lower_display': decimal_string(blocks_lower),
        'exact_integer_lower_witness': witness_blocks,
        'least_dyadic_resolution_certified_by_full_published_budget': j,
        'blocks_at_that_resolution': 2**j,
        'full_budget_interval_display': [decimal_string(budget_lo), decimal_string(budget_hi)],
        'previous_resolution_fails_by_exact_rational_lower_bound': previous_lower is None or previous_lower > epsilon,
        'practical_threshold_found': False,
        'sample_size_N_threshold_certified': False,
        'scope': 'Resolution threshold for the existing existential balanced design only',
        'statistical_lower_bound': False,
        'lean_theorem_for_coarse_obstruction': 'five_percent_budget_requires_sextillion_blocks' if radius == 1 and epsilon == F(1, 20) else None,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--radius', default='1')
    parser.add_argument('--error', default='0.05')
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    report = audit(F(args.radius), F(args.error))
    output = json.dumps(report, indent=2)+'\n'
    if args.output:
        args.output.write_text(output)
    print(output, end='')


if __name__ == '__main__':
    main()
