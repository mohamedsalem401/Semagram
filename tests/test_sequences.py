import unittest
from fractions import Fraction

from semagram.tools import sequences as seq


class GuessTests(unittest.TestCase):
    def test_squares(self):
        fit = seq.guess([0, 1, 4, 9, 16, 25])
        self.assertEqual(str(fit), "n^2")
        self.assertEqual(fit.degree, 2)

    def test_sum_of_cubes_with_offset(self):
        fit = seq.guess([1, 9, 36, 100, 225, 441, 784], offset=1)
        self.assertEqual(fit.coeffs, [0, 0, Fraction(1, 4), Fraction(1, 2), Fraction(1, 4)])
        self.assertEqual([fit(n) for n in range(1, 8)], [1, 9, 36, 100, 225, 441, 784])

    def test_refuses_when_data_cannot_confirm(self):
        self.assertIsNone(seq.guess([1, 9, 36, 100, 225, 441], offset=1))
        self.assertIsNone(seq.guess([1, 1, 2, 3, 5, 8, 13, 21]))  # Fibonacci is not a polynomial

    def test_format(self):
        self.assertEqual(seq.format_poly([Fraction(-1), Fraction(0), Fraction(3)]), "3n^2 - 1")
        self.assertEqual(seq.format_poly([Fraction(0)]), "0")

    def test_hunt(self):
        self.assertIsNone(seq.hunt(lambda n: sum(range(n + 1)) * 2, lambda n: n * (n + 1)))
        c = seq.hunt(lambda n: n * n, lambda n: 2 ** n if n < 5 else n * n + 1)
        self.assertEqual(c.n, 0)


if __name__ == "__main__":
    unittest.main()
