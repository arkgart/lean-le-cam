"""Independent rational reference checks for the interval evaluator."""
import unittest
from fractions import Fraction as F
from threshold_audit import audit, exp_interval, pi_interval


class ThresholdAuditTests(unittest.TestCase):
    def test_pi_known_decimal_enclosure(self):
        lo, hi = pi_interval()
        self.assertLess(F('3.141592653589793238462643383279'), lo)
        self.assertLess(hi, F('3.141592653589793238462643383280'))

    def test_exponential_zero_and_one(self):
        self.assertEqual(exp_interval(F(0)), (F(1), F(1)))
        lo, hi = exp_interval(F(1))
        self.assertLess(F('2.718281828459045235360287471352'), lo)
        self.assertLess(hi, F('2.718281828459045235360287471353'))

    def test_negative_exponential_reciprocal(self):
        lo, hi = exp_interval(F(1))
        self.assertEqual(exp_interval(F(-1)), (1/hi, 1/lo))

    def test_requested_radius_and_tolerance(self):
        result = audit(F(1), F(1, 20))
        self.assertEqual(result['least_dyadic_resolution_certified_by_full_published_budget'], 73)
        self.assertGreater(result['exact_integer_lower_witness'], 10**21)
        self.assertFalse(result['sample_size_N_threshold_certified'])
        self.assertFalse(result['practical_threshold_found'])


if __name__ == '__main__':
    unittest.main()
