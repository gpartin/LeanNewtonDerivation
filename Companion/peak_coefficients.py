"""Independent interval check of the peak comparisons. Outside Lean's trust boundary.

Only derivative polynomials are evaluated. No physical field history, particular
Green profile, source strength or probe amplitude is supplied. Each lower bound
is tested as an integer before any display conversion.
"""
from fourth_coefficients import S, nbr
from prefix_coefficients import combine, functional, lat, o, support, wedge


def increment(j):
    bounds = functional(support(j), lambda i: wedge(j, i))
    if set(bounds) != {q for q in support(j) if lat(q) < 1}:
        raise ValueError("incomplete reflected basis")
    return bounds


def check():
    first = increment(5)
    if min(v.l for v in first.values()) <= 0:
        raise ValueError("unsigned fifth layer")
    print("positive fifth-layer columns", len(first), flush=True)
    terms = combine(increment(6), increment(7))
    weights = dict(nbr(o))
    if len(weights) != 18 or sum(weights.values()) != 24:
        raise ValueError("wrong C19 weights")
    if set(terms) != {q for q in support(7) if lat(q) < 1}:
        raise ValueError("incomplete difference")
    for q, v in sorted(terms.items()):
        if v.l < 0:
            print("adverse", q, v, "weight", weights.get(q, 0))
        if v.l + S * weights.get(q, 0) < 0:
            raise ValueError(("over budget", q))
    surplus = terms[o].l - 26 * S
    if surplus <= 0:
        raise ValueError("insufficient central coefficient")
    print("two-step columns", len(terms), "home", terms[o], "lower margin", surplus, "/", S)


if __name__ == "__main__":
    check()
