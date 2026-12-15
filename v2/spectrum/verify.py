"""Small exact checks for the two-window converse. Python 3, no dependencies.

Use the same compact spline in all probes. Convolving ten centered uniform
densities on intervals of width 1/10 gives f in C^8, with support [-1/2,1/2].
The proof of the particular tests here needs only two continuous derivatives.
The spectral identities come from the paper. We check the resulting rational
inequalities. The overlap test directly integrates Taylor bounds via moments
and compares them with the product evaluation of the same Fourier profiles.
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


def moments(k, degree=12):
    """Moments of the sum of k independent centered uniforms, via convolution."""
    uniform = [Q(0) if j % 2 else Q(1, (j+1)*(2*N)**j)
               for j in range(degree+1)]
    values = [Q(1)] + [Q(0)]*degree
    for _ in range(k):
        values = [sum(comb(j, r)*values[j-r]*uniform[r] for r in range(j+1))
                  for j in range(degree+1)]
    return values


def cosine_bounds(k):
    """At frequency 1, use the degree 10 and 12 Taylor bounds on [-2, 2]."""
    assert 0 < k <= 4*N
    mu = moments(k)
    lower = sum((-1)**j * mu[2*j] / factorial(2*j) for j in range(6))
    return lower, lower + mu[12]/factorial(12)


def check_overlap():
    # F=z/(z-i). At t=0 the zero is centered, at t=1 the pole is centered.
    # Integrate the cosine against h and h*h separately, without taking a square.
    l1, u1 = cosine_bounds(2*N)
    l2, u2 = cosine_bounds(4*N)
    assert 0 < l2 < u2 < l1 < u1 < 1

    # Compare both measurements with the independently bounded sinc products.
    a = Q(1, 2*N)
    s = sum((-1)**j * a**(2*j) / factorial(2*j+1) for j in range(6))
    upper = s + a**12/factorial(13)
    for k, lo, hi in [(2*N, l1, u1), (4*N, l2, u2)]:
        assert lo < s**k <= upper**k < hi

    # Apply the defect at both centers, with interval bounds for X and Y.
    for sign, center in [(1, 0), (-1, 1)]:
        xs = sorted([sign*(1-l1), sign*(1-u1)])
        ys = sorted([sign*(1-l2), sign*(1-u2)])
        assert all(sign*x > 0 for x in xs+ys)
        defects = [abs(y) - packed(abs(x)) for x in xs for y in ys]
        assert Q(16, 1000) < min(defects) <= max(defects) < Q(17, 1000)
        assert all((x < 0) == (center == 1) for x in xs)
        print("Signed overlap at scale 1, t =", center,
              "has packing deficit between 16/1000 and 17/1000")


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

    check_overlap()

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
