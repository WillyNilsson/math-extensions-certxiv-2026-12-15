"""Small exact checks for the two-window converse. Python 3, no dependencies.

Use the same compact spline in all probes. Convolving ten centered uniform
densities on intervals of width 1/10 gives f in C^8, with support [-1/2,1/2].
The proof of the particular tests here needs only two continuous derivatives.
All sample computations and inequality certificates use rational arithmetic.
"""
from fractions import Fraction as Q
from math import comb, factorial

N = 10


def spline_zero(k):
    """Value at zero of k convolutions of the centered width 1/N density."""
    assert k % 2 == 0
    return Q(N, factorial(k - 1)) * sum(
        (-1) ** r * comb(k, r) * (k // 2 - r) ** (k - 1) for r in range(k // 2)
    )


def packed(x):
    assert x >= 0
    n = x.numerator // x.denominator
    return n + (x - n)**2


def check():
    # F=exp(z/2), K=1/2, so W(g)=g(0), with positive continuous measure.
    a, b = spline_zero(2 * N), spline_zero(4 * N)
    R = 100
    x, y = a / R, b / R
    assert 0 < x < 1 and Q(1, 50) < y - packed(x) < Q(21, 1000)
    print("Continuum at scale", R, "has exact packing deficit", y - packed(x))

    # F=(z-i*gamma)^m with a branch on the right, at the center t=gamma.
    for m in [Q(-1), Q(3, 2), Q(2)]:
        x = y = m
        neg = max(0, -x)
        defect = max(0, abs(y) - packed(abs(x)))
        assert (neg, defect) == {-1: (1, 0), Q(3, 2): (0, Q(1, 4)), 2: (0, 0)}[m]
        print("Mass", m, "has negative part", neg, "and packing deficit", defect)

    # F=z^2-1 gives W(g)=G(1)+G(-1). At t=pi/R the first transform is
    # -exp(R)*(N/(R-i*pi))^(2N) * (1-exp((-R+i*pi)/N))^(2N).
    # The second is its conjugate. Bound the angle of the middle factor
    # by 2N*pi/R, use cos(u) >= 1-u^2/2 and control the final factor
    # relative to 1 by the binomial theorem. Use pi<4 and e>8/3>2.
    R = 300
    angle_bound = Q(2 * N * 4, R)
    err = (1 + Q(1, 2**(R // N))) ** (2 * N) - 1
    assert 1 - angle_bound**2 / 2 - err > Q(1, 2)
    lower = Q(8, 3)**R * Q(N, R + 4)**(2 * N)
    assert lower > 10**97
    print("Pair of off-line zeros at scale", R, "has negative part > 10^97 at pi/R")


if __name__ == "__main__":
    check()
