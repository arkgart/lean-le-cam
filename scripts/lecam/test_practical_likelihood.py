import itertools
import math
import unittest
from fractions import Fraction as F
from practical_likelihood import demo, exp_dyadic, partition_interval, likelihood_certificate, SCALE
from threshold_audit import exp_interval


class PracticalLikelihoodTests(unittest.TestCase):
    def test_zero_scores_exact_binomial(self):
        for n in range(12):
            for k in range(n+1):
                self.assertEqual(partition_interval([F(0)]*n, k), (F(math.comb(n, k)),)*2)

    def test_interval_recurrence_against_independent_subset_enumeration(self):
        scores = [F(-1, 4), F(0), F(1, 8), F(2, 5), F(-1, 7)]
        for k in range(6):
            lo, hi = partition_interval(scores, k)
            # Independent direct summation of exponentials of subset sums;
            # the 180-term bounds are much tighter than the dyadic intervals.
            exact = [exp_interval(sum((scores[i] for i in subset), F(0)))
                     for subset in itertools.combinations(range(len(scores)), k)]
            self.assertLessEqual(lo, sum((x[0] for x in exact), F(0)))
            self.assertGreaterEqual(hi, sum((x[1] for x in exact), F(0)))

    def test_constant_score_shifts_are_invisible(self):
        scores = [F(i, 20) for i in range(8)]
        r = likelihood_certificate(scores, [x+F(1, 3) for x in scores], 4, F(1, 10**8))
        self.assertTrue(r['passes_exact_rational_certificate'])

    def test_rejects_large_discrepancy(self):
        s = [F(4), F(-4)]
        r = likelihood_certificate(s, [-x for x in s], 1, F(1, 20))
        self.assertFalse(r['passes_exact_rational_certificate'])

    def test_documented_finite_sample(self):
        r = demo(64, 4)
        self.assertTrue(r['passes_exact_rational_certificate'])
        self.assertLess(F(r['tv_upper_bound_rounded_up']), F(364, 10000))

    def test_exp_intervals_include_high_precision_bounds(self):
        for x in [F(-2), F(-1, 7), F(0), F(3, 8), F(2)]:
            a, b = exp_dyadic(x)
            lo, hi = exp_interval(x)
            self.assertLessEqual(F(a, SCALE), lo)
            self.assertGreaterEqual(F(b, SCALE), hi)


if __name__ == '__main__':
    unittest.main()
