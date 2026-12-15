"""Finite checks for the examples and tuple encoding in clocks.tex.

All computations are over Q or formal polynomials. No numerical evaluation of
exp and no assumption about the reliability of a floating-point zero test.
"""
from fractions import Fraction as Q
from itertools import product
from math import isqrt


def require(condition, example):
    if not condition:
        raise AssertionError(example)


def rank(rows):
    a = [[Q(v) for v in row] for row in rows]
    if not a:
        return 0
    k = 0
    for j in range(len(a[0])):
        pivot = next((i for i in range(k, len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        a[k], a[pivot] = a[pivot], a[k]
        lead = a[k][j]
        a[k] = [v / lead for v in a[k]]
        for i in range(k + 1, len(a)):
            c = a[i][j]
            a[i] = [v - c*w for v, w in zip(a[i], a[k])]
        k += 1
    return k


def shift_matrices():
    tests = 0
    for bases in [(1,), (1, 2), (Q(1, 3), 1, 3), (1, 2, 3, 6), (-2, 2, 5)]:
        for degree in range(4):
            length = len(bases) * (degree + 1)
            for origin in [0, 3, 8]:
                rows = [[b**i * i**r for b in bases for r in range(degree + 1)]
                        for i in range(origin, origin + length)]
                require(rank(rows) == length, (bases, degree, origin))
                require(rank(rows[:-1]) == length - 1, ("short", bases, degree))
                tests += 1
    # Torsion can invalidate independence without the progression split.
    require(rank([[1, 4**i, (-2)**(2*i)] for i in range(5)]) == 2, "torsion")
    print("Shift matrices with full rank and a one-row-short kernel:", tests)


# Polynomials in t,u, with u advancing by multiplication by 2.
def evaluate(p, t, u):
    return sum(c * t**i * u**j for (i, j), c in p.items())


def depends(p, q):
    # Coefficients of P_t Q - P Q_t.
    w = {}
    for (i, j), a in p.items():
        for (k, l), b in q.items():
            term = (i+k-1, j+l)
            w[term] = w.get(term, 0) + (i-k)*a*b
    return any(w.values())


def record(p, q, t, u, length):
    values = []
    for i in range(length):
        v, w = t+i, u*2**i
        den = evaluate(q, v, w)
        values.append(Q(evaluate(p, v, w), den) if den else None)
    return tuple(values)


def rational_sensors():
    # Graph sensors answer no at every data value where Q vanishes.
    one = {(0, 0): 1}
    t, u, tu = {(1, 0): 1}, {(0, 1): 1}, {(1, 1): 1}
    tests = [(tu, u, True), (tu, t, False), (one, t, True),
             (t, {(0, 0): -1, (0, 1): 1}, True),
             ({(2, 0): 1, (0, 1): 1}, {(0, 1): 1, (0, 0): -2}, True),
             ({(2, 1): 1, (1, 0): 1}, {(1, 1): 1, (0, 0): 1}, True),
             ({(1, 1): 1, (1, 0): -1}, t, False),
             (u, one, False)]
    for p, q, visible in tests:
        require(depends(p, q) == visible, ("derivative", p, q))
        # One coefficient per t-degree for every possible product character.
        ds = max(i+k for i, j in p for k, l in q)
        chars = {j+l for i, j in p for k, l in q}
        length = (ds+1)*len(chars)
        seen = {}
        for a, b in product(range(-4, 9), (-3, -1, 1, 2, 3, 5, 8)):
            key = record(p, q, a, b, length)
            seen.setdefault(key, set()).add(a)
        collision = any(len(times) > 1 for times in seen.values())
        require(collision != visible, ("window", p, q, length))
    require(record(tu, t, 0, 1, 2) == (None, 2), "exception")
    print("Rational graph sensors (including holes and cancellations):", len(tests))


def layers():
    # Fibers in the affine plane: remove the vertical line X=a and put
    # (a,b) back. The layers have ranks 3,2,1 at total degree one.
    grid = list(product(range(4), repeat=2))
    def layer(g, x):
        a, b = g
        return 1 if x[0] != a else 2 if x[1] != b else 3
    for g, h in product(grid, repeat=2):
        passed = True
        for i in (1, 2, 3):
            rows = [[1, *x] for x in grid
                    if layer(h, x) >= i and layer(g, x) % 2 == i % 2]
            passed = passed and rank(rows) == 4-i
        require(passed == (g == h), ("layers", g, h))
    print("Three-layer signed sample comparisons:", len(grid)**2)


def formal_tower():
    # Represent exp(a) by the formal monomial [a], a rational. An outer
    # argument is a Q-linear combination of these monomials. Compare
    # exp(exp(a)+exp(b)) with exp(2 exp(c)), using sorted supports.
    def key(terms):
        coeffs = {}
        for a, c in terms:
            coeffs[a] = coeffs.get(a, 0)+c
        return tuple(sorted((a, c) for a, c in coeffs.items() if c))
    values = [Q(i, 3) for i in range(-5, 6)]
    for a, b, c in product(values, repeat=3):
        require((key([(a, 1), (b, 1)]) == key([(c, 2)])) == (a == b == c),
                ("outer", a, b, c))
        # Eliminate a branch with 2z3 = z1 - z2. Use the actual half-
        # arguments, so no sign choice can double the number of branches.
        if 2*c == a-b:
            require(key([(a/2-b/2, 1), (c, -1)]) == (), ("division", a, b, c))
    for n in range(16):
        for x in [*values, n, 2**n]:
            require((x*2**n == n*2**n) == (x == n), ("time", n, x))
            require((x*2**n == 4**n) == (x == 2**n), ("torus", n, x))
    print("Formal nested-exponential triples:", len(values)**3)


def punctured_line():
    """Compare the signed three-shift test to the exact finite example."""
    def answer(n, x):
        return n == 3 or x != 4**n

    def test(n, s, w):
        for i in range(3):
            if s+i != 3:
                if not answer(n+i, 0) or not answer(n+i, -1):
                    return False
                if answer(n+i, 4**i*w*w):
                    return False
        return True

    count = 0
    for n, s, k, sign in product(range(8), range(8), range(8), [-1, 1]):
        w = sign*2**k
        passed = test(n, s, w)
        require(not passed or w**2 == 4**n, ("puncture", n, s, w))
        if s == n and k == n:
            require(passed, ("true state", n, w))
        count += 1
    print("Signed windows for the disconnected stabilizer:", count)


def encode(values):
    """Shift the input, auxiliary square encodings and running codes."""
    images = [2*t*t+t for t in values]
    codes = [images[0]]
    for b in images[1:]:
        c = codes[-1]
        codes.append((c+b)**2+c)
    z = [*values, *images, *codes]
    u = (z[-1]+1)**2
    return (u, *(u+t for t in z))


def decode(value, d):
    """Find a code from a single coordinate value, if one is possible.

    The output is a candidate. Its coordinate position and the original
    circuit constraints must be checked separately.
    """
    left, right = 0, value
    while left < right:
        middle = (left+right)//2
        if value > (middle+1)**2+middle:
            left = middle+1
        else:
            right = middle
    c = left
    if abs(value-(c+1)**2) > c:
        return None
    images = []
    for _ in range(d-1):
        v = isqrt(c)
        a = c-v*v
        if a > v:
            return None
        images.append(v-a)
        c = a
    images.append(c)
    values = []
    for t in reversed(images):
        p = isqrt(1+8*t)
        if p*p != 1+8*t:
            return None
        values.append(((p if p % 4 == 1 else -p)-1)//4)
    return encode(values)


def quartic_encoding():
    """Check all coordinates, event ordering and rejection in the gaps."""
    count = recoveries = 0
    for d in range(2, 5):
        rows = sorted(encode(w) for w in product(range(-4, 5), repeat=d))
        for lower, upper in zip(rows, rows[1:]):
            require(all(a < b for a, b in zip(lower, upper)), ("order", lower, upper))
        for row in rows:
            c = row[-1]-row[0]
            require(c >= 0 and row[0] == (c+1)**2, ("final code", row))
            require(decode((c+1)**2+c+1, d) is None, ("gap", row))
            for i, value in enumerate(row):
                require(decode(value, d) == row, ("coordinate", i, row))
                recoveries += 1
        count += len(rows)
    print("Encoded tuples with strict ordering and gap rejection:", count)
    print("Single-coordinate recoveries:", recoveries)


if __name__ == "__main__":
    shift_matrices()
    rational_sensors()
    layers()
    formal_tower()
    punctured_line()
    quartic_encoding()
