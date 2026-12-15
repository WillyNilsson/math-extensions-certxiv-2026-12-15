"""Exact simultaneous high-index thresholds for up to three restricted columns.

An absent key means impossible.
A finite entry is the maximum of the minimum index. None means unbounded.
Rows and indices are ordered as in the caller's matrix. Integer arithmetic only.

Research directed by Willy Nilsson. Mathematical development and code by ChatGPT.
"""

from itertools import permutations
from math import lcm


def _sign(x):
    return (x > 0) - (x < 0)


def _cycle(B, modulus, pair):
    """First repetition for B^i alone or for the pair (B^i, i B^i)."""
    seen = {}
    x, y = 1 % modulus, 0
    while (x, y) not in seen:
        seen[x, y] = len(seen)
        x, y = B * x % modulus, B * (x + y) % modulus if pair else 0
    start = seen[x, y]
    return start, len(seen) - start


def _first_above(B, bound):
    """Smallest positive h such that B**h > bound."""
    h, power = 1, B
    while power <= bound:
        h += 1
        power *= B
    return h


def _samples(lines, start, period):
    """Yield n and whether it is on a final ray.

    Above start, split the integers whenever an affine sign might change.
    Take the last occurrence of each residue in each bounded interval. On
    the final ray take one complete period. Below start keep every integer.
    """
    for n in range(start):
        yield n, False
    cuts = {start}
    for slope, constant in lines:
        if slope:
            root = (-constant) // slope
            if root >= start:
                cuts.update((root, root + 1))
    cuts = sorted(cuts)
    for left, right in zip(cuts, cuts[1:]):
        for n in range(max(left, right - period), right):
            yield n, False
    for n in range(cuts[-1], cuts[-1] + period):
        yield n, True


def threshold_table(B, rows, q, k):
    """Build the exact sign/residue table for k = 1, 2 or 3 columns."""
    rows = tuple(tuple(row) for row in rows)
    if (type(B) is not int or B < 2 or type(q) is not int or q < 1
            or type(k) is not int or k not in (1, 2, 3)
            or any(len(row) != k or any(type(a) is not int for a in row)
                   for row in rows)):
        raise ValueError("expected integral B >= 2, q >= 1 and rows of width 1 to 3")

    C = max(1, max((abs(a) for row in rows for a in row), default=0))
    p, P = _cycle(B, q, pair=True)
    start = max(1, p)
    pre, period = _cycle(B, P, pair=False)
    D = max(p, _first_above(B, 2 * C))
    table = {}

    def residue(index):
        return index * pow(B, index, q) % q

    def scan(ordered, transformed, d, g, moving):
        # Sorted indices are n+g+d, n+g, n. Signs are affine in n
        # after g, d are fixed. Residues always use the original rows.
        power = B**g
        lines = [((A * power + c), (A * g + H) * power)
                 for A, H, c in transformed]
        for n, ray in _samples(lines, start, P):
            x, y, z = residue(n + g + d), residue(n + g), residue(n)
            key = tuple((_sign(slope * n + constant), (a*x + b*y + c*z) % q)
                        for (a, b, c), (slope, constant) in zip(ordered, lines))
            if ray or (moving and n >= start):
                table[key] = None
            elif table.get(key, -1) is not None:
                table[key] = max(n, table.get(key, -1))

    for order in permutations(range(k)):
        # Pad missing high coefficients with zeros and fix their gaps to 0.
        ordered = tuple((0,) * (3 - k) + tuple(row[i] for i in order)
                        for row in rows)
        for d in range(D + P if k == 3 else 1):
            # Divide each row by B**n. Its sign is that of
            # (A*(n+g) + H)*B**g + c*n. For d>=D and a!=0 the first
            # term of the original row dominates, so retain its sign only.
            transformed = []
            power = B**d if d < D else 0
            for a, b, c in ordered:
                if d >= D and a:
                    transformed.append((0, _sign(a), 0))
                else:
                    transformed.append((a * power + b, a * power * d, c))
            if k == 1:
                scan(ordered, transformed, 0, 0, False)
                continue

            # For g>=G every A!=0 gives the fixed sign of A. For A=0
            # the only positive roots in n are rational multiples of B**g.
            G = D
            moving_roots = False
            for A, H, c in transformed:
                if A * H < 0:
                    G = max(G, 1 + abs(H) // abs(A))
                if A == 0 and H * c < 0:
                    moving_roots = True
            span = P
            if moving_roots:
                # Distinct positive roots differ by at least B**g/C**2.
                # Denominators of exact integer roots divide B**bit_length(C).
                G = max(G, C.bit_length() + pre,
                        _first_above(B, C*C*(start + P + 1)))
                span = lcm(P, period)
            for g in range(G + span):
                scan(ordered, transformed, d, g, g >= G)
    return table

from itertools import product
from random import Random
import json



def _reading(B, n):
    return n * B**n


def _signature(rows, values, q):
    totals = [sum(a*b for a, b in zip(row, values)) for row in rows]
    return tuple(((v > 0) - (v < 0), v % q) for v in totals)


def _filtered(table, signs):
    return {key: cap for key, cap in table.items()
            if tuple(sign for sign, _ in key) == signs}


def check_finite_caps():
    # A_h=(B+1)A_m with A_m>0 forces m=B, h=B+1. Requiring A_m>A_n
    # leaves n=0,...,B-1. Thus every cutoff can be checked directly.
    count = 0
    for B, q in product((2, 3, 5, 11), (1, 2, 4, 6)):
        rows = [(1, -B-1, 0), (0, 1, 0), (0, 1, -1), (0, 0, 1)]
        table = threshold_table(B, rows, q, 3)
        seen = {}
        for n in range(B):
            vals = [_reading(B, j) for j in (B+1, B, n)]
            key = _signature(rows, vals, q)
            seen[key] = n
        finite = _filtered(table, (0, 1, 1, 0))
        finite.update(_filtered(table, (0, 1, 1, 1)))
        if finite != seen:
            raise AssertionError((B, q, finite, seen))
        count += 1
    return count

print(check_finite_caps())
