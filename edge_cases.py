"""Fifth-edition controls. Compare direct signs with the transformed rows.
The counts include zero gaps, zero minimum and degenerate affine rows.
"""
from itertools import product as grid5
from json import dumps as json5


def transformed_signs():
    count = dominated_origin = zero_lines = 0
    for B in range(2, 7):
        bound = 1
        while B**bound <= 4:
            bound += 1
        for a, b, c in grid5(range(-2, 3), repeat=3):
            for d, g in grid5(range(7), repeat=2):
                dominant = d >= bound and a != 0
                A, H, last = ((0, _sign(a), 0) if dominant else
                              (a*B**d+b, a*d*B**d, c))
                slope = A*B**g + last
                intercept = (A*g+H)*B**g
                zero_lines += int(slope == intercept == 0)
                for n in range(6):
                    i, j = n+g+d, n+g
                    direct = a*i*B**i + b*j*B**j + c*n*B**n
                    got = slope*n + intercept
                    if _sign(got) != _sign(direct):
                        raise AssertionError((B, a, b, c, n, g, d, direct, got))
                    if dominant and n == g == 0:
                        if got != _sign(a) or not direct:
                            raise AssertionError("incorrect origin")
                        dominated_origin += 1
                    count += 1
    if not (dominated_origin and zero_lines):
        raise AssertionError("empty edge cases")
    return dict(transformed_signs=count, dominated_at_origin=dominated_origin,
                identically_zero_affine_rows=zero_lines)


if __name__ == "__main__":
    print(json5(transformed_signs(), sort_keys=True))
    print("Finite sign comparisons only. No verification of the full scan or compiler.")
