"""Two-dimensional cellular automata on the 5-celled von Neumann neighbourhood.

Cells sit on the integer grid.  At stage 0 the single cell (0, 0) is ON and
every other cell is OFF.  From one stage to the next, a cell's new state is bit
number (c + 2k) of the rule number, where c is its own state (0 or 1) and k is
how many of its four neighbours (up, down, left, right) are ON.  All cells
update at once.

The plane can turn entirely ON, so a stage is a background colour plus the
finite set of cells that differ from it.
"""
from collections import Counter


def next_stage(rule: int, background: int, cells: frozenset) -> tuple[int, frozenset]:
    # A cell with no differing cell among itself and its neighbours has
    # c = background and k = 4 * background, so it becomes bit 9 * background.
    new_background = (rule >> (9 * background)) & 1
    # For each cell next to a differing cell: how many of its 4 neighbours differ.
    near = Counter()
    near.update([(x + 1, y) for (x, y) in cells])
    near.update([(x - 1, y) for (x, y) in cells])
    near.update([(x, y + 1) for (x, y) in cells])
    near.update([(x, y - 1) for (x, y) in cells])
    new_cells = []
    for cell in cells | near.keys():
        d = near.get(cell, 0)
        if cell in cells:
            c = 1 - background
        else:
            c = background
        if background == 0:
            k = d
        else:
            k = 4 - d
        if (rule >> (c + 2 * k)) & 1 != new_background:
            new_cells.append(cell)
    return new_background, frozenset(new_cells)


def stage(rule: int, t: int) -> tuple[int, frozenset[tuple[int, int]]]:
    """(background colour, cells that differ from it) at stage t."""
    background = 0
    cells = frozenset([(0, 0)])
    for _ in range(t):
        background, cells = next_stage(rule, background, cells)
    return background, cells


def count(rule: int, n: int) -> int:
    """Number of ON cells in the square |x|, |y| <= 2^n - 1 at stage 2^n - 1."""
    r = 2 ** n - 1
    background, cells = stage(rule, r)
    inside = sum(1 for (x, y) in cells if -r <= x <= r and -r <= y <= r)
    if background == 0:
        return inside
    return (2 * r + 1) ** 2 - inside


# A-number -> (rule, conjectured count as a function of n, first n it claims).
# For A270222 and A271286 the entry's first conjecture appears in problems.json
# only as its heading ("Conjectures from _Colin Barker_ ...: (Start)") with no
# formula, so there is no function to give: None, None.  Their other stated
# conjecture, that further rules give the same sequence, is in SAME_AS.
CONJECTURES = {
    "A269815": (35, lambda n: 14 * 4 ** (n - 1) - 5 * 2 ** n + 1, 1),
    "A270088": (73, lambda n: 4 * 4 ** n - 4 * 2 ** n + 1, 3),
    "A270287": (145, lambda n: 47 * 4 ** (n - 2) - 4 * 2 ** n + 1, 3),
    "A271005": (245, lambda n: 4 * 4 ** n - 6 * 2 ** n, 3),
    "A271061": (261, lambda n: 4 * 4 ** n - 4 * 2 ** n, 1),
    "A270222": (131, None, None),
    "A271286": (337, None, None),
}

# A-number -> other rules the entry conjectures produce the same sequence.
SAME_AS = {
    "A269815": (43, 59),
    "A270287": (153,),
    "A271005": (501,),
    "A270222": (163, 171, 227, 235, 771, 787, 803, 811, 819, 827, 835, 851,
                867, 875, 883, 891),
    "A271286": (505,),
}
