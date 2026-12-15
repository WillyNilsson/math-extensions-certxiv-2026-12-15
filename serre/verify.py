"""Exact small cases for the projective counting notes. Python standard library."""
from collections import Counter
from itertools import product
from math import gcd, isqrt, prod


def require(test, example):
    if not test:
        raise AssertionError(example)


def factor(n):
    k, factors = 2, {}
    while k*k <= n:
        if n % k == 0:
            n //= k
            factors[k] = factors.get(k, 0) + 1
        else:
            k += 1
    if n > 1:
        factors[n] = factors.get(n, 0) + 1
    return factors


def squarefree(a):
    return all(e == 1 for e in factor(a).values())


def lower_example(bound):
    # Primitive positive points on the projected cone y^2 = x0*x1.
    counts = Counter()
    direct = set()
    for x, y in product(range(1, bound+1), repeat=2):
        if isqrt(x*y)**2 != x*y:
            continue
        direct.update((x, y, z) for z in range(1, bound+1) if gcd(x, y, z) == 1)
    # For all points take a=gcd(x,y), possibly divisible by a square.
    for a in range(1, bound+1):
        for r, s in product(range(1, isqrt(bound//a)+1), repeat=2):
            if gcd(r, s) != 1:
                continue
            for z in range(1, bound+1):
                if gcd(z, a) == 1:
                    counts[a*r*r, a*s*s, z] += 1
    require(all(v == 1 for v in counts.values()), "parameter duplication")
    require(set(counts) == direct, ("cone", bound))
    lower = sum(squarefree(gcd(x, y)) and gcd(x, y) <= bound//4
                for x, y, z in direct)
    return len(direct), lower


def local_counts():
    cases = 0
    for p in (3, 5, 7, 11, 13):
        for h in range(1, 5):
            m = p**h
            if m > 650:
                continue
            squares = Counter(x*x % m for x in range(m))
            for a, b in ((1, -1), (1, 1), (1, 2), (2, 1)):
                totals = Counter()
                for x, u in squares.items():
                    for y, v in squares.items():
                        totals[(a*x+b*y) % m] += u*v
                require(sum(totals.values()) == m*m, ("partition", p, h))
                require(max(totals.values()) <= (h+1)*m, (p, h, a, b))
                split = any((a*r*r+b) % p == 0 for r in range(p))
                if split:
                    require(totals[0] == m+h*(m-m//p), ("split", p, h))
                else:
                    require(totals[0] == p**(2*(h//2)), ("nonsplit", p, h))
                cases += m
    for m in range(1, 257):
        expected = prod(p**(e//2) for p, e in factor(m).items())
        require(sum(x*x % m == 0 for x in range(m)) == expected, ("rank1", m))
    return cases


def cone_count(bound):
    # Two counts of uv = x^2 - y^2. The second partitions by exact residues.
    interval = range(-bound, bound+1)
    left = Counter(u*v for u, v in product(interval, repeat=2))
    direct = sum(left[x*x-y*y] for x, y in product(interval, repeat=2))
    sliced = len(interval) * sum(x*x == y*y for x, y in product(interval, repeat=2))
    for m in range(1, bound+1):
        for i, j in product(range(m), repeat=2):
            if (i*i-j*j) % m:
                continue
            xs = range(-bound + (i+bound) % m, bound+1, m)
            ys = range(-bound + (j+bound) % m, bound+1, m)
            sliced += 2*sum(abs(x*x-y*y) <= m*bound for x, y in product(xs, ys))
    require(direct == sliced, ("residue count", bound))
    return direct


def fixed_poles():
    # Two-pole maps t = A*z + B + C/z. Each rational lift accounts
    # for a factorization (A*z)(C/z)=A*C. Enumerate via rational roots.
    hits = 0
    for a, c in product(range(1, 13), repeat=2):
        for b in (-2, 0, 3):
            for t in range(-24, 25):
                d = (t-b)**2 - 4*a*c
                if d < 0 or isqrt(d)**2 != d:
                    continue
                for sign in (-1, 1) if d else (1,):
                    u2 = t-b+sign*isqrt(d)
                    require(u2 and u2 % 2 == 0, ("integral", a, b, c, t))
                    u = u2//2
                    require(a*c % u == 0 and u+a*c//u == t-b, ("norm", u))
                    hits += 1
    return hits


def classification_tests():
    # Binary forms with rational vs nonsplit discriminant, then ranks 3-6.
    counts = 0
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        for last in (-1, 1, 2):
            hist = Counter({0: 1})
            for r in range(1, 7):
                nxt = Counter()
                coeff = last if r == 1 else 1
                for a, times in hist.items():
                    for x in range(p):
                        nxt[(a + coeff*x*x) % p] += times
                hist = nxt
                if r < 2:
                    continue
                defect = abs(hist[0] - p**(r-1))
                expected = 0 if r % 2 else (p-1)*p**(r//2-1)
                require(defect == expected, ("residual rank", p, r, last))
                counts += 1
    # Positive primitive matrices of rank one have unique coprime
    # outer factors. Compare with direct counting through ad=bc.
    b = 24
    direct = set()
    for a, x, y in product(range(1, b+1), repeat=3):
        q, rem = divmod(x*y, a)
        if not rem and q <= b and gcd(a, x, y, q) == 1:
            direct.add((a, x, y, q))
    pairs = [(u, v) for u, v in product(range(1, b+1), repeat=2) if gcd(u, v) == 1]
    tensors = Counter((u*x, u*y, v*x, v*y) for u, v in pairs for x, y in pairs
                      if max(u, v)*max(x, y) <= b)
    require(set(tensors) == direct and max(tensors.values()) == 1, "Segre parameters")
    return counts, len(direct)


if __name__ == "__main__":
    print("Primitive cone image by gcd (all, squarefree lower-bound subset):",
          [(b, lower_example(b)) for b in (8, 24, 64, 128)])
    print("Binary residue classes tested at odd prime powers:", local_counts())
    print("Rank-one moduli checked:", 256)
    print("Split quadric counts by residues and direct products:",
          [(b, cone_count(b)) for b in (4, 12, 32, 64)])
    print("Two-pole rational lifts with denominator identity:", fixed_poles())
    print("Residual rank tests, primitive Segre vectors at height 24:", classification_tests())


def signed_primitive_check(bound):
    """Signed projective targets for y^2=x0*x1, n=2, including branch."""
    from math import prod
    direct = branch = 0
    for x, y, z in product(range(-bound, bound+1), repeat=3):
        if gcd(x, y, z) != 1 or x*y < 0:
            continue
        if isqrt(x*y)**2 == x*y:
            direct += 1
            branch += int(x*y == 0)
    # Count all nonzero quadric vectors including its one-dimensional radical.
    def raw(b):
        total = 2*b
        for t in range(1, isqrt(b)+1):
            phi = sum(gcd(i, t) == 1 for i in range(1, t+1))
            total += 4*phi * 2*(b//(t*t)) * (2*b+1)
        return total
    by_inversion = sum(prod(-1 if e == 1 else 0 for e in factor(m).values())
                       * raw(bound//m) for m in range(1, bound+1))
    require(by_inversion == 2*direct - branch, ("signed projective", bound))
    require(direct % 2 == 0 and branch % 2 == 0, "projective signs")
    return direct//2, branch//2, by_inversion


if __name__ == "__main__":
    print("Signed projective targets, branch targets, primitive source vectors:",
          [(b, signed_primitive_check(b)) for b in (8, 24, 48)])
