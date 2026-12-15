"""Exact finite checks for Rational squares in sets of small doubling.

Run with python3 -I -S -B verify.py. No external files or packages are used.
The checks cover the finite kernel behind (6.4) and one explicit model
for Theorem 1.2. They do not prove the uniform estimates, the geometric
argument, or either arithmetic hypothesis.
"""

from collections import Counter
from itertools import product
from math import isqrt


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def kernel_check(p):
    """Check all additive maps A: F_p^2 -> F_(p^2), including proper images.

    Write psi(r) = exp(2 pi i r/p). For t in F_p^2 form the kernels

      K(t) = sum_x chi(Ax) psi(t.x)
      J(t) = sum_{x:Ax=0} psi(t.x).

    For every t check |K(t)| <= p J(t) with J(t) >= 0. This implies
    the finite-group analogue of (6.4) for all complex test functions:
    expand the Fourier correlation in physical space, apply this bound
    entry by entry with nonnegative pointwise majorants, transform back
    and use the triangle inequality. Here p = sqrt(q).
    """
    base = range(p)
    points = list(product(base, repeat=2))
    q = p * p
    # F_q = F_p[u]/(u^2 - d), with d a nonsquare.
    d = min(set(base) - {x * x % p for x in base})
    squares = {((x*x + d*y*y) % p, (2*x*y) % p) for x, y in points}
    require(len(squares) == (q + 1) // 2, "wrong square count")
    chi = {v: (0 if v == (0, 0) else 1 if v in squares else -1)
           for v in points}
    phases = [[(x*s + y*t) % p for x, y in points] for s, t in points]
    ranks = Counter()
    seen = set()
    for a, b, c, e in product(base, repeat=4):
        image = [((a*x + b*y) % p, (c*x + e*y) % p) for x, y in points]
        size = len(set(image))
        ranks[size] += 1
        symbol = tuple(chi[v] for v in image)
        # Both kernels depend only on this vector, including its zeros.
        if symbol in seen:
            continue
        seen.add(symbol)
        for t, phase in zip(points, phases):
            k = [0] * p
            j = [0] * p
            for value, r in zip(symbol, phase):
                k[r] += value
                j[r] += (value == 0)
            # If the nonzero phase coefficients equal c, their exact
            # contribution is -c by sum_r psi(r) = 0.
            require(len(set(k[1:])) == len(set(j[1:])) == 1,
                    "phase coefficients do not reduce to integers")
            K, J = k[0] - k[1], j[0] - j[1]
            require(J in (0, q // size), "kernel orthogonality failed")
            require(abs(K) <= p * J, "Gauss kernel comparison failed")
            if size == q:
                require(abs(K) == (0 if t == (0, 0) else p),
                        "full-rank Gauss sum has wrong magnitude")
    full = (q - 1) * (q - p)
    require(ranks == {1: 1, p: q*q - 1 - full, q: full},
            "matrix rank distribution failed")
    return sum(ranks.values()), len(seen) * q


def square(n):
    return n >= 0 and isqrt(n)**2 == n


def quadratic_square(pair):
    """Is a + b sqrt(2) the square of an element of Z[sqrt(2)]?"""
    a, b = pair
    norm = a*a - 2*b*b
    if not square(norm):
        return False
    # If pair = (u + v sqrt(2))^2 then norm = (u^2 - 2v^2)^2.
    for sign in (-1, 1):
        diff = sign * isqrt(norm)
        if (a + diff) % 2 or (a - diff) % 4:
            continue
        u2, v2 = (a + diff) // 2, (a - diff) // 4
        if square(u2) and square(v2) and 2*isqrt(u2)*isqrt(v2) == abs(b):
            return True
    return False


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def energy(values, weights):
    """Sum squared moduli of the ordered pair convolution, in Gaussian integers."""
    convolution = {}
    for x, (a, b) in zip(values, weights):
        for y, (c, d) in zip(values, weights):
            key = add(x, y)
            term = (a*c - b*d, a*d + b*c)
            convolution[key] = add(convolution.get(key, (0, 0)), term)
    return sum(u*u + v*v for u, v in convolution.values())


def progression_check():
    """Compare i+jT^2+kT^4 at T=10^120+37 and T=41+sqrt(2)."""
    T = 10**120 + 37
    # Coefficient pairs encode x + y sqrt(2). The tall model is rational.
    m, n = 41**2 + 2, 2*41
    u, v = m*m + 2*n*n, 2*m*n

    def models(i, j, k):
        return (i + T*T*(j + T*T*k), 0), (i + j*m + k*u, j*n + k*v)

    N = 20
    # At both positive real values of T the highest nonzero digit
    # dominates the lower digits on [-4N,4N]^3 by a geometric series.
    require(min(T*T, m) > 4*N + 1, "digit domination failed")
    # Test the square implication on the entire signed box of Theorem 1.2.
    signed_hits = 0
    for index in product(range(-N, N + 1), repeat=3):
        x, y = models(*index)
        if square(x[0]):
            require(quadratic_square(y), "a rational square was lost")
            signed_hits += 1
    # Use the nonnegative sub-box for the doubling and energy example.
    size = (N + 1)**3
    old_sums, new_sums = set(), set()
    # The doubled box consists of exactly the pair-sum indices. Injectivity
    # there checks every additive quadruple in both directions at once.
    for index in product(range(2*N + 1), repeat=3):
        x, y = models(*index)
        old_sums.add(x)
        new_sums.add(y)
    doubled = (2*N + 1)**3
    require(len(old_sums) == len(new_sums) == doubled <= 8*size,
            "doubled-box injection or doubling bound failed")

    old, new, weights = [], [], []
    for i, j, k in product(range(N + 1), repeat=3):
        x, y = models(i, j, k)
        if square(x[0]):
            old.append(x)
            new.append(y)
            weights.append(((i + 2*j - k) % 7 - 3, (i - 3*j + k) % 5 - 2))
    require(len(old) >= 10 and any(y[1] != 0 for y in new),
            "example did not exercise the quadratic field")
    unit = [(1, 0)] * len(old)
    plain = energy(old, unit)
    weighted = energy(old, weights)
    require(plain == energy(new, unit), "unit energy changed")
    require(weighted == energy(new, weights) > 0, "weighted energy changed")
    require(len(old)**4 <= doubled * plain, "Cauchy-Schwarz bound failed")
    return signed_hits, size, doubled, len(old), plain, weighted


def main():
    for prime in (3, 5, 7):
        maps, tests = kernel_check(prime)
        print(f"F_{prime**2}: {maps} linear maps, {tests} distinct symbol/shift checks")
    signed_hits, n, nn, hits, plain, weighted = progression_check()
    print(f"Signed box [-20,20]^3: {signed_hits} square values preserved")
    print(f"Nonnegative sub-box: |P|={n}, |P+P|={nn}, squares={hits}")
    print(f"Equal energies: unit={plain}, Gaussian weights={weighted}")
    print("Finite checks passed. The general theorems and inputs remain unverified.")


if __name__ == "__main__":
    main()
