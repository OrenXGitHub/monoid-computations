#!/usr/bin/env python3
"""Verify the rank-16 algebra in Example 8.7 of On a conjecture of Fiedorowicz.

The maps defining M_23 are from Section 5.2 of the Hexagon preprint
https://hexagonmath.org/2611.01042v1 and are reproduced in the example.
We check the four layers of the monoid, construct p Z[M_23] p, and compute
HH_0 and HH_1 over Z by integral column operations. Only Python's standard
library is needed. Run with python3 verify_rank16.py.
"""

from itertools import product


def check(condition, message):
    if not condition:
        raise AssertionError(message)


# A string gives the images of 0, 1, ... in order.
CONSTANTS = {f"x{i}{j}": (str(i) * 3, str(j) * 5)
             for i in range(3) for j in range(5)}
MAPS = {
    "1": ("012", "01234"),
    "a": ("002", "02200"),
    "b": ("002", "41144"),
    "c": ("010", "04034"),
    "d": ("202", "03300"),
    "e": ("202", "12211"),
    "f": ("202", "40044"),
    "g": ("212", "00334"),
    **CONSTANTS,
}
EPSILON = "x00"
BASIS = tuple("1abcdefg") + tuple(f"x{i}{j}" for i in (1, 2) for j in range(1, 5))


def compose(f, g):
    """Return f after g."""
    return "".join(f[int(i)] for i in g)


def monoid_table():
    names = {pair: key for key, pair in MAPS.items()}
    check(len(names) == len(MAPS) == 23, "Expected 23 distinct pairs of maps")
    # The second component uses the opposite multiplication.
    mul = {(u, v): names[compose(s, t), compose(w, r)]
           for u, (s, r) in MAPS.items() for v, (t, w) in MAPS.items()}
    for x in MAPS:
        check(mul["1", x] == mul[x, "1"] == x, f"Identity fails at {x}")
        check(mul[mul[x, x], x] == mul[x, x], f"Power check failed at {x}")
    for x, y, z in product(MAPS, repeat=3):
        check(mul[mul[x, y], z] == mul[x, mul[y, z]], f"Associativity at {x,y,z}")
    check(all(mul[mul["d", x], "d"] in CONSTANTS for x in MAPS),
          "Expected d M d to lie in the minimal ideal")
    return mul


def check_layers(mul):
    """Check the sets and multiplication bijections in the table of Example 8.7."""
    rows = [
        (EPSILON, {f"x{i}0" for i in range(3)}, {f"x0{j}" for j in range(5)}),
        ("a", {"a"}, set("abdef")),
        ("c", {"c", "g"}, {"c"}),
        ("1", {"1"}, {"1"}),
    ]
    ideal = set()
    for f, left, right in rows:
        check(mul[f, f] == f, f"{f} is not idempotent")
        check({mul[x, f] for x in MAPS} - ideal == left, f"Left column at {f}")
        check({mul[f, y] for y in MAPS} - ideal == right, f"Right column at {f}")
        layer = {mul[mul[x, f], y] for x, y in product(MAPS, repeat=2)} - ideal
        images = {mul[x, y] for x, y in product(left, right)}
        check(images == layer and len(images) == len(left) * len(right),
              f"Multiplication is not bijective at {f}")
        ideal.update(layer)
    check(ideal == set(MAPS), "The four layers do not exhaust the monoid")


def add(vector, key, coefficient):
    """Accumulate one term in a sparse integer vector."""
    value = vector.get(key, 0) + coefficient
    if value:
        vector[key] = value
    else:
        vector.pop(key, None)


def algebra_table(mul):
    """Compute [u][v] = [uv] - [u epsilon v] and check it inside Z[M]."""
    def multiply(a, b):
        result = {}
        for x, c in a.items():
            for y, d in b.items():
                add(result, mul[x, y], c * d)
        return result

    p = {"1": 1, EPSILON: -1}
    projected = {x: multiply(multiply(p, {x: 1}), p) for x in MAPS}
    # The nonzero p x p span. On the indicated 16 coordinates their
    # coefficient matrix is the identity, proving integral independence.
    check({x for x in MAPS if projected[x]} == set(BASIS), "Unexpected generators")
    for x in BASIS:
        check({y: projected[x][y] for y in BASIS if y in projected[x]} == {x: 1},
              f"Basis check failed at {x}")

    table = {}
    for u, v in product(BASIS, repeat=2):
        coeffs = {}
        for x, sign in ((mul[u, v], 1), (mul[mul[u, EPSILON], v], -1)):
            if projected[x]:
                add(coeffs, x, sign)
        expanded = {}
        for x, n in coeffs.items():
            for y, m in projected[x].items():
                add(expanded, y, n * m)
        check(expanded == multiply(projected[u], projected[v]), f"Product at {u,v}")
        table[u, v] = coeffs
    check(table["e", "e"] == {"x22": 1, "x21": -1}, "Unexpected square of [e]")
    return table


def boundaries(table):
    """Columns of b1(u,v) = uv - vu and b2(u,v,w) = uv|w - u|vw + wu|v."""
    b1 = {}
    for u, v in product(BASIS, repeat=2):
        column = table[u, v].copy()
        for x, n in table[v, u].items():
            add(column, x, -n)
        b1[u, v] = column

    b2 = {}
    for u, v, w in product(BASIS, repeat=3):
        column = {}
        for x, n in table[u, v].items():
            add(column, (x, w), n)
        for x, n in table[v, w].items():
            add(column, (u, x), -n)
        for x, n in table[w, u].items():
            add(column, (x, v), n)
        composite = {}
        for pair, c in column.items():
            for x, n in b1[pair].items():
                add(composite, x, c * n)
        check(not composite, f"b1 b2 is nonzero at {u,v,w}")
        b2[u, v, w] = column
    return b1, b2


def integral_rank(rows, columns):
    """Certify a basis of the image by unit pivots in the stated order.

    Each pivot column vanishes in the previous pivot rows. Restriction
    to the pivot rows therefore gives a triangular matrix with diagonal
    entries 1. If all other columns reduce to zero, the image is a direct
    summand and every nonzero Smith invariant equals 1.
    """
    pivots = []
    deferred = []

    def reduce_column(column):
        result = column.copy()
        for row, pivot in pivots:
            if row in result:
                factor = result[row]
                for key, value in pivot.items():
                    add(result, key, -factor * value)
        return result

    for column in columns:
        reduced = reduce_column(column)
        if not reduced:
            continue
        for row in rows:
            sign = reduced.get(row, 0)
            if abs(sign) == 1:
                pivots.append((row, {k: sign * v for k, v in reduced.items()}))
                break
        else:
            deferred.append(reduced)

    for column in deferred:
        check(not reduce_column(column), "A deferred column did not reduce to zero")
    return len(pivots), len(deferred)


def main():
    mul = monoid_table()
    check_layers(mul)
    table = algebra_table(mul)
    print(f"Monoid order {len(MAPS)}, four layers verified, algebra rank {len(BASIS)}")
    b1, b2 = boundaries(table)
    r1, d1 = integral_rank(BASIS, b1.values())
    r2, d2 = integral_rank(list(b1), b2.values())
    check((r1, d1) == (12, 0), "Unexpected b1 rank or deferred count")
    check((r2, d2) == (243, 103), "Unexpected b2 rank or deferred count")
    print(f"b1 rank {r1}, b2 rank {r2}, all nonzero Smith invariants equal 1")
    print(f"All {d2} deferred columns of b2 reduce to zero on the second pass.")
    # HH_1 embeds in the free group coker(b2) because b1 b2 = 0.
    h0 = len(BASIS) - r1
    h1 = len(b1) - r1 - r2
    check((h0, h1) == (4, 1), "Unexpected homology ranks")
    print("HH_0(D/Z) = Z^4, HH_1(D/Z) = Z")


if __name__ == "__main__":
    main()
