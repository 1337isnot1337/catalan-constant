"""Compare the optimized certificate arithmetic with direct rational operations."""
import unittest
from fractions import Fraction as Q

import fast_rational_fields as fast
import residual_certificate as reference
from residual_certificate import I


class RationalFieldsTests(unittest.TestCase):
    def test_series_rounds_both_endpoints_outward(self):
        for x in (Q(0), Q(1, 1 << 140), Q(1, 7), Q(1, 2)):
            for alternating in (True, False):
                term = fast.rnd(I.point(x))
                square = fast.rnd(term * term)
                total = I.point(0)
                for k in range(9):
                    actual = fast._series(x, k, alternating)
                    self.assertEqual(actual, (total, term.hi, square.hi))
                    sign = -1 if alternating and k % 2 else 1
                    total = fast.rnd(total + sign * term / (2*k + 1))
                    term = fast.rnd(term * square)

    def test_range_reduction(self):
        for k in (-120, -1, 0, 1, 120):
            for x in (Q(1), Q(5, 4), Q(7, 4)):
                self.assertEqual(fast.log_q(x * Q(2)**k), fast.log_core(x) + k * fast.LOG2)
        self.assertEqual(fast.atan_q(1), fast.PI4)
        self.assertEqual(fast.atan_q(3), fast.PI2 - fast.atan_small(Q(1, 3)))
        for x in (Q(-1, 2), Q(-1, 7), Q(0), Q(1, 3), Q(1, 2)):
            exact = reference.atan_small(x)
            bounds = fast.atan_small(x)
            self.assertLessEqual(bounds.lo, exact.lo)
            self.assertGreaterEqual(bounds.hi, exact.hi)

    def test_shift_and_finite_sum(self):
        for cs in ([1], [Q(-1, 2), 0, Q(7, 32), -2, Q(1, 1 << 40)]):
            for x in (Q(-1), Q(-3, 7), Q(0), Q(5, 11), Q(1)):
                self.assertEqual(fast.derivative_poly(x, cs), reference.derivative_poly(x, cs))
                total = Q(0)
                previous, current = Q(1), x
                for k, c in enumerate(cs, 1):
                    total += c * current / k
                    previous, current = current, 2*x*current - previous
                self.assertEqual(fast._finite(x, cs), total)

    def test_interval_horner(self):
        poly = [Q(1, 3), Q(-4, 7), Q(8, 5), Q(-2)]
        for hi in (Q(0), Q(1, 9), Q(5, 8)):
            for y in (I(-hi, hi), I(-hi, hi/3)):
                v = I.point(0)
                for c in reversed(poly):
                    v = fast.rnd(v*y + c)
                self.assertEqual(fast._horner(y, poly), v)

    def test_tail_extremum_and_opposing_slopes(self):
        # For z = 3/5 + 4i/5 the denominator reaches its minimum at x = 3/5.
        z = Q(3, 5), Q(4, 5)
        with self.assertRaises(AssertionError):
            fast.derivative(I(Q(1, 2), Q(3, 4)), Q(5, 8), [Q(0)], [(*z, Q(1), Q(1))])
        x = I(Q(1, 8), Q(1, 4))
        zr, zi = z
        ar, ai = 1 + zr*zr - zi*zi - 2*zr*x, 2*zr*zi - 2*zi*x
        den = (ar.square() + ai.square())
        v = fast.rnd(-Q(106, 58)*x/(1+x.square()))
        expected = fast.rnd(v - 2*((zr-zi)*ar + (zr+zi)*ai)/den).rounded()
        self.assertEqual(fast.derivative(x, Q(0), [], [(*z, Q(1), Q(1))]), expected)

    def test_domain_checks(self):
        with self.assertRaises(AssertionError):
            fast.derivative_poly(Q(1, 2), [Q(1, 3)])
        with self.assertRaises(AssertionError):
            fast.log_q(0)
        with self.assertRaises(AssertionError):
            fast.argument_q(0, 0)
