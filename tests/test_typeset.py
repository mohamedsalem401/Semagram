import unittest

from semagram.typeset import plain, prose


class ProseTests(unittest.TestCase):
    def test_lone_letters_are_variables_and_words_stay_roman(self):
        self.assertEqual(
            prose("a(2n) = n(n + 1)/2 for a number"),
            "<var>a</var>(2<var>n</var>) = <var>n</var>(<var>n</var> + 1)/2 for a number",
        )
        self.assertEqual(prose("A band of width w"), "A band of width <var>w</var>")
        self.assertEqual(prose("I said F(n)"), "I said <var>F</var>(<var>n</var>)")

    def test_signs_and_exponents(self):
        self.assertEqual(
            prose("(n + 1)^2 - n^2 >= 0"), "(<var>n</var> + 1)<sup>2</sup> − <var>n</var><sup>2</sup> ≥ 0"
        )
        self.assertEqual(prose("x^(k + 1)"), "<var>x</var><sup><var>k</var> + 1</sup>")
        self.assertEqual(prose("1 + 2 + ... + n, and so on..."), "1 + 2 + ⋯ + <var>n</var>, and so on…")
        self.assertEqual(prose("j = -1 and 2 * k"), "<var>j</var> = −1 and 2 · <var>k</var>")

    def test_hyphens_in_words_are_not_minus_signs(self):
        self.assertEqual(
            prose("an L-shaped band, the k-th one"), "an <var>L</var>-shaped band, the <var>k</var>-th one"
        )

    def test_abbreviations_are_left_alone(self):
        self.assertEqual(prose("e.g. the g.f. of it"), "e.g. the g.f. of it")

    def test_references_become_links(self):
        html = prose("OEIS A249264 and arXiv:2410.07237 on lefttosolve.com, see https://oeis.org/A1.")
        self.assertIn('<a class="ext" href="https://oeis.org/A249264">A249264</a>', html)
        self.assertIn('<a class="ext" href="https://arxiv.org/abs/2410.07237">arXiv:2410.07237</a>', html)
        self.assertIn('<a class="ext" href="https://lefttosolve.com">lefttosolve.com</a>', html)
        self.assertIn('href="https://oeis.org/A1">https://oeis.org/A1</a>.', html)  # the full stop stays out

    def test_no_links_inside_a_link(self):
        self.assertEqual(prose("OEIS A249264", links=False), "OEIS A249264")

    def test_everything_is_escaped(self):
        html = prose('<script>alert("x")</script> & `<b>`')
        self.assertNotIn("<script>", html)
        self.assertIn("&lt;", html)
        self.assertIn("&amp;", html)
        self.assertIn("<code>&lt;b&gt;</code>", html)

    def test_plain_keeps_the_signs_without_markup(self):
        self.assertEqual(plain("1 + 2 + ... + n = n^2 >= 3 - 1"), "1 + 2 + ⋯ + n = n² ≥ 3 − 1")


if __name__ == "__main__":
    unittest.main()
