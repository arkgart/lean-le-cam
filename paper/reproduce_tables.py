"""Illustrative decimals and exact rational budget expansion checks."""
from fractions import Fraction as Q
from math import erf, pi, sqrt


def window(M, L, S, rho, U, V):
    H = Q(M, 2)
    D = rho * U + H
    return (M * (Q(3, 1) / (12 * L) + 8 * S * (D / (2 * L)) ** 3
                 + 2 * D / (2 * L)) + Q(3, 1) / (12 * L)
            + M * (2 * rho * U * H + H ** 2) / (2 * V))


def expanded(M, B, t):
    return (4096 * M**4 / t + (16 * M**2 + 4 * M**3) / t**3
            + M**2 * B / (2 * t**4) + 1536 * M**4 / t**6
            + (M + 1 + 2 * M**2 + Q(M**3, 4)) / t**8
            + 192 * M**4 / t**11 + 8 * M**4 / t**16)


if __name__ == '__main__':
    print('M       minimax lower       exact noise-fill     first order')
    for M in (2, 4, 8, 16, 64, 256):
        r = 1 / (sqrt(12) * M)
        print(f'{M:3d}     {erf(r / sqrt(2))/2:.8f}          '
              f'{erf(r / (2*sqrt(2))):.8f}           '
              f'{1 / (sqrt(24*pi)*M):.8f}')
    for M in (1, 2, 7, 16):
        for B in (Q(0), Q(2), Q(7, 3)):
            for t in (Q(1), Q(3, 2), Q(11)):
                direct = window(M, t**8/4, t**8, 4*M*t, t**4, t**8/2)
                direct += M**2 * B / (2*t**4)
                assert direct == expanded(M, B, t)
    print('PASS: exact rational expansion checks at 36 parameter triples.')
