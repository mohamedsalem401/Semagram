import unittest
from html.parser import HTMLParser
from pathlib import Path

from semagram import figure, sgm

REPO = Path(__file__).resolve().parent.parent

CHAIN = """\
semagram chain
title: A chain with a shortcut
claim: a gives d
status: idea
node a object : start
node b operation : middle
node c picture : more
node d claim : end <b>
node lone question : nothing points here
edge a -> b builds : one
edge b -> c builds : two
edge c -> d proves : three
edge a -> d proves : the shortcut skips two layers
"""


class _Tags(HTMLParser):
    def __init__(self):
        super().__init__()
        self.stack = []
        self.balanced = True

    def handle_starttag(self, tag, attrs):
        self.stack.append(tag)

    def handle_startendtag(self, tag, attrs):
        pass

    def handle_endtag(self, tag):
        if not self.stack or self.stack.pop() != tag:
            self.balanced = False


class LayoutTests(unittest.TestCase):
    def test_edges_point_down_and_sources_sit_above_their_successors(self):
        layer = figure.layers(sgm.parse(CHAIN))
        self.assertEqual([layer[i] for i in "abcd"], [0, 1, 2, 3])
        self.assertEqual(layer["lone"], 0)

    def test_a_cycle_does_not_hang_the_layout(self):
        looped = CHAIN + "edge d -> a closes : back to the start\n"
        layer = figure.layers(sgm.parse(looped))
        self.assertEqual(layer["d"], 3)

    def test_skipped_layers_get_a_lane_and_boxes_do_not_overlap(self):
        lay = figure.layout(sgm.parse(CHAIN))
        shortcut = next(chain for src, dst, _, chain in lay.paths if (src, dst) == ("a", "d"))
        self.assertEqual(len(shortcut), 4)  # a, two lanes, d
        for row in lay.rows:
            slots = sorted((lay.slots[i] for i in row), key=lambda s: s.x)
            for left, right in zip(slots, slots[1:], strict=False):
                self.assertLessEqual(left.x + left.w, right.x)

    def test_svg_is_escaped_and_well_formed(self):
        svg = figure.svg(sgm.parse(CHAIN))
        self.assertIn("end &lt;b&gt;", svg)
        tags = _Tags()
        tags.feed(svg)
        self.assertTrue(tags.balanced and not tags.stack)
        self.assertEqual(svg.count('class="node '), 5)
        self.assertEqual(svg.count('class="edge"'), 4)

    def test_every_library_semagram_draws(self):
        sgs, problems = sgm.load_dir(REPO / "semagrams")
        self.assertEqual(problems, [])
        for s in sgs:
            with self.subTest(s.id):
                self.assertIn("<svg", figure.svg(s))


if __name__ == "__main__":
    unittest.main()
