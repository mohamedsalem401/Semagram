"""The AMS Mathematics Subject Classification (MSC2020): the top-level subjects, by number."""

MSC = {
    0: "General", 1: "History", 3: "Logic and foundations", 5: "Combinatorics",
    6: "Order and lattices", 8: "General algebraic systems", 11: "Number theory",
    12: "Field theory and polynomials", 13: "Commutative algebra", 14: "Algebraic geometry",
    15: "Linear algebra and matrices", 16: "Associative rings", 17: "Nonassociative rings",
    18: "Category theory", 19: "K-theory", 20: "Group theory", 22: "Topological and Lie groups",
    26: "Real functions", 28: "Measure and integration", 30: "Complex functions",
    31: "Potential theory", 32: "Several complex variables", 33: "Special functions",
    34: "Ordinary differential equations", 35: "Partial differential equations",
    37: "Dynamical systems", 39: "Difference and functional equations",
    40: "Sequences and series", 41: "Approximation", 42: "Harmonic analysis",
    43: "Abstract harmonic analysis", 44: "Integral transforms", 45: "Integral equations",
    46: "Functional analysis", 47: "Operator theory", 49: "Calculus of variations",
    51: "Geometry", 52: "Convex and discrete geometry", 53: "Differential geometry",
    54: "General topology", 55: "Algebraic topology", 57: "Manifolds",
    58: "Global analysis", 60: "Probability", 62: "Statistics", 65: "Numerical analysis",
    68: "Computer science", 70: "Mechanics", 74: "Deformable solids", 76: "Fluid mechanics",
    78: "Optics", 80: "Thermodynamics", 81: "Quantum theory", 82: "Statistical mechanics",
    83: "Relativity", 85: "Astronomy", 86: "Geophysics", 90: "Operations research",
    91: "Game theory and economics", 92: "Biology", 93: "Control", 94: "Information theory",
    97: "Mathematics education",
}  # fmt: skip


def subject(code: int) -> str:
    return f"{MSC.get(code, 'Unknown')} ({code:02d})"
