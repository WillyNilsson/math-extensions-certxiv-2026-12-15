#!/usr/bin/env python3
"""Exact, finite checks for Computing return times for split rational maps.

Run with Python 3.9+ (standard library only). No assertions are elided by -O.
This does not implement an effective Vojta bound or verify the general proof.
"""
from itertools import product
from math import gcd


def require(condition, description):
    if not condition:
        raise ArithmeticError(description)


def iterate(f, x, n):
    for _ in range(n):
        x = f(x)
    return x


def valuation(x, p):
    require(x != 0 and p >= 2, "valuation needs nonzero input and p >= 2")
    e = 0
    while x % p == 0:
        x //= p
        e += 1
    return e


def factor(x):
    """Trial division, used on the earlier coordinate only."""
    x = abs(x)
    require(x > 0, "cannot factor zero")
    p = 2
    while p * p <= x:
        if x % p == 0:
            e = valuation(x, p)
            yield p, e
            x //= p**e
        p = 3 if p == 2 else p + 2
    if x > 1:
        yield x, 1


def forced_primes():
    """H(X,Y,Z)=X-YZ-C through an orbit point. H(b,Y,Z) has no
    coordinate component when b != C. Its value has forced repeated primes.
    """
    def f(t):
        return t * t + 1

    hits = prime_tests = 0
    for start in (1, 25, -49):
        last = 8 if start == 1 else 4
        for n in range(2, last + 1):
            x, y, z = (iterate(f, u, n) for u in (start, 3, 4))
            constant = x - y * z

            def equation(t):
                return t - y * z - constant

            require(equation(x) == 0, "target construction")
            for ell in range(1, n + 1):
                b = iterate(f, 0, ell)
                require(b != constant, "bad specialized divisor")
                earlier = iterate(f, start, n - ell)
                value = equation(b)
                require(value != 0, "exact contact in test")
                # Independently telescope the difference of iterates.
                a, c, difference = earlier, 0, earlier
                for _ in range(ell):
                    difference *= a + c
                    a, c = f(a), f(c)
                require(value == -difference, "difference of iterates")
                radical = excess = rebuilt = 1
                for p, e in factor(earlier):
                    order = valuation(value, p)
                    require(order >= 2 * e, "critical specialization lost order")
                    radical *= p
                    excess *= p ** (order - 1)
                    rebuilt *= p**e
                    prime_tests += 1
                require(rebuilt == abs(earlier), "factorization")
                require(excess % radical == 0, "forced excess")
                hits += 1
    require(hits == 53 and prime_tests > 50, "specialization coverage")
    return hits, prime_tests


def ramification():
    """For f(z)=1-1/z^2, 0 -> infinity -> 1 -> 0.
    Both 0 and infinity have local degree 2. At 1 it is 1.
    This realizes the three-factor bound of the excess estimate.
    """
    def f(point):
        x, y = point
        return x * x - y * y, x * x

    for start in ((0, 1), (1, 0), (1, 1)):
        point, degree = start, 1
        for k in range(1, 97):
            x, y = point
            require((x, y) != (0, 0), "undefined projective point")
            degree *= 2 if x * y == 0 else 1
            point = f(point)
            bound = 2 ** (k - k // 3)
            require(degree <= bound, "block ramification bound")
            if k % 3 == 0:
                require(degree == bound, "sharp cases missing")
                require(point[0] * start[1] == point[1] * start[0],
                        "cycle does not close")

    # Periodic critical point 0 of z^2-1. The second iterate is z^2(z^2-2).
    # Three cycles amplify odd-prime contact by 8, enough for M <= 4.
    for p, e in product((3, 5, 7, 11), (1, 2, 3)):
        u = iterate(lambda t: t * t - 1, p**e, 6)
        require(valuation(u, p) == 8 * e, "periodic critical amplification")


def local_counting():
    """Test toric exceptional divisors over two variables.

    Pull back the reduced germ (u-v)(u^2+v^3) by (u^a,v^b).
    For coprime weights (p,q) the monomial valuation has discrepancy p+q-1.
    The second check tests the counting inequality with an additional
    strict transform, allowing contact orders zero through four.
    """
    tests = 0
    for a, b, p, q in product(range(1, 13), repeat=4):
        if gcd(p, q) != 1:
            continue
        multiplicity = min(p * a, q * b) + min(2 * p * a, 3 * q * b)
        discrepancy = p + q - 1
        # The sum of multidegrees of the original germ is 3 + 4.
        bound = 7 * max(a, b)
        require(multiplicity <= bound * (1 + discrepancy), "discrepancy")
        for exceptional, strict in product(range(5), repeat=2):
            ordinary = exceptional * multiplicity + strict
            truncated = int(ordinary > 0)
            reduced = exceptional + strict
            relative = discrepancy * exceptional
            require(ordinary - truncated <=
                    2 * bound * (reduced - truncated + relative),
                    "ordinary versus truncated contact")
            tests += 1
    require(tests > 300000, "local test coverage")
    return tests


def finite_cover():
    """Y is y=x^2. The projection to (y,z) is finite of degree two.
    W is x=z on Y and its image is y=z^2. The two components above the
    image are x=z and x=-z, interchanged by the step.
    """
    def f(t):
        return t**3 - 19 * t

    def g(t):
        return t * (t - 19)**2

    # f(2)=f(3) with 2 != +/-3 gives an entry from outside the two sheets.
    x, y, z = 2, 4, 3
    projected, upstairs = [], []
    for n in range(10):
        require(x != 0 and z != 0, "ambiguous sheets in test")
        require(y == x * x, "invariant cylinder")
        require(g(x * x) == f(x)**2, "semiconjugacy")
        if y == z * z:
            projected.append(n)
            require(x == (-1)**n * z, "component route")
        if x == z:
            upstairs.append(n)
        x, y, z = f(x), g(y), -f(z)
    require(projected == list(range(1, 10)), "projected tail")
    require(upstairs == [2, 4, 6, 8], "lifted progression")


if __name__ == "__main__":
    specializations, primes = forced_primes()
    ramification()
    local_tests = local_counting()
    finite_cover()
    print(f"Passed {specializations} specialized hits, {primes} forced-prime checks, "
          f"{local_tests} local inequalities, ramification and finite-cover examples.")
    print("Finite checks only. The height input and the general theorem remain unverified.")
