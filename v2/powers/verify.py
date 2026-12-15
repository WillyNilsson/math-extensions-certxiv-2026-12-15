"""Finite integer checks for the paper on powers in arithmetic progressions. Uses only Python's standard library.

Run with python3 -I -S -B verify.py. Reports finite ranges, without using or
testing any Vojta height bound. A failed check raises even under python -O.
"""

from collections import Counter
import json
from math import gcd, prod


def require(condition, example):
    if not condition:
        raise AssertionError(example)


def steps(k):
    if k == 2:
        return (24,)
    if k == 4:
        return (5, 80)
    primes = [p for p in range(2, k + 2)
              if all(p % q for q in range(2, p))]
    return (prod(p for p in primes
                 if k % (p - 1) == 0 and (p - 1)**k > p**(k - 1)),)


def split_gcd(d, k):
    """Minimum s>0 with d*s a kth power, by valuations."""
    s = 1
    p = 2
    while d > 1:
        e = 0
        while d % p == 0:
            e += 1
            d //= p
        s *= p**((-e) % k)
        p += 1
    return s


def progression_checks():
    n = 48
    total = compressed = hits = 0
    for k in range(2, 9):
        # The largest input magnitude is 80*47+32. The root range
        # [-64,64] also covers every compressed value of interest.
        powers = {z**k for z in range(-64, 65)}
        for a in range(1, 81):
            for b in range(-32, 33):
                total += 1
                d = gcd(a, b)
                A, B = a // d, b // d
                s = split_gcd(d, k)
                original = {i for i in range(n) if a*i + b in powers}
                hits += len(original)
                if gcd(A, s) != 1:
                    require(not original, (k, a, b, s, original))
                    continue
                r = (-B * pow(A, -1, s)) % s if s > 1 else 0
                C = (A*r + B) // s
                require(gcd(A, C) == 1, (k, a, b, A, C))
                recovered = {i for i in range(r, n, s)
                             if A*((i-r)//s) + C in powers}
                require(original == recovered, (k, a, b, original, recovered))
                compressed += int(s > 1 and bool(original))
                rho = sum(pow(x, k, A) == C % A for x in range(A))
                # Raise the interval bound to k to avoid rounding roots.
                ck = 2**(k-1) if k % 2 and b < 0 else 1
                require((max(0, len(original)-rho)*A)**k*s <= ck*A*n*rho**k,
                        ("interval", k, a, b, rho, len(original)))
    return {"k": [2, 8], "a": [1, 80], "b": [-32, 32], "N": n,
            "progressions": total, "hits": hits,
            "nontrivially_compressed_with_hits": compressed}


def density_checks():
    limit = 512
    report = {}
    for k in range(2, 17):
        best_num, best_den = 0, 1
        winners = set()
        for a in range(1, limit + 1):
            # Enumerate every offset, including nonprimitive ones.
            counts = Counter(pow(x, k, a) for x in range(a))
            num, den = max(counts.values())**k, a**(k-1)
            if num*best_den < best_num*den:
                continue
            if num*best_den > best_num*den:
                winners.clear()
                best_num, best_den = num, den
            winners.update((a, b) for b, count in counts.items()
                           if count**k == num)
        expected = set()
        for A in steps(k):
            require(A <= limit, ("step outside search", A))
            j = 1
            while A*j**k <= limit:
                expected.add((A*j**k, (A != 1)*j**k))
                j += 1
        require(winners == expected, ("local optimum", k, winners, expected))
        report[k] = {"reduced_steps": list(steps(k)), "winning_pairs": len(winners)}
    return {"a": [1, limit], "b": "all residues", "k_results": report}


def span_checks():
    comparisons = 0
    for k in range(2, 17):
        for A in steps(k):
            b = int(A != 1)
            roots = []
            z = 0
            while len(roots) < 160 + 256:
                if pow(z, k, A) == b:
                    roots.append(z**k)
                z += 1
            for m in range(64, 161):
                initial = roots[m-1] - roots[0]
                for h in range(1, 257):
                    comparisons += 1
                    require(roots[m+h-1] - roots[h] > initial,
                            ("span", k, A, m, h))
    return {"k": [2, 16], "M": [64, 160], "h": [1, 256],
            "comparisons": comparisons}


def signed_checks():
    """Compare the formula, a direct count, and a separate sliding window."""
    threshold_cases = small_lengths = 0
    boundary = {}
    for k in range(3, 10, 2):
        powers = [z**k for z in range(-100, 101)]
        # For odd k the powers are strictly increasing. Moving the left
        # edge to the first hit cannot reduce the number of hits.
        def compare(n):
            span = n - 1
            require(span >= 0, (k, n))
            j = 0
            while 2*(j+1)**k <= span:
                j += 1
            indicator = int(j**k + (j + 1)**k <= span)
            predicted = 2*j + 1 + indicator
            start = -(j**k)
            require(powers[0] <= start and start + span <= powers[-1],
                    ("root window", k, n))
            actual = sum(start <= z <= start + span for z in powers)
            best = right = 0
            for left, first in enumerate(powers):
                while right < len(powers) and powers[right]-first <= span:
                    right += 1
                best = max(best, right - left)
            require(predicted == actual == best,
                    ("signed", k, n, j, indicator, predicted, actual, best))
            return predicted

        first = [compare(n) for n in range(1, 257)]
        require(first[:3] == [1, 2, 3], (k, first[:3]))
        boundary[k] = first[:3]
        small_lengths += len(first)
        for m in range(1, 33):
            for threshold in (2*m**k, m**k + (m+1)**k):
                for span in (threshold-1, threshold, threshold+1):
                    compare(span + 1)
                    threshold_cases += 1

    # Distinguish the two readings of the printed shift for cubes.
    cube_examples = {}
    for n in range(17, 20):
        counts = [sum(b <= z**3 < b+n for z in range(-10, 11))
                  for b in (-8, -2)]
        require(counts == [5, 4], (n, counts))
        cube_examples[n] = {"offset_minus_8": counts[0],
                            "offset_minus_2": counts[1]}
    return {"odd_k": [3, 9], "m": [1, 32], "roots": [-100, 100],
            "threshold_cases": threshold_cases, "small_N": [1, 256],
            "small_length_cases": small_lengths,
            "formula_count_and_scan_comparisons": small_lengths + threshold_cases,
            "counts_at_N_1_2_3": boundary, "cubic_examples": cube_examples}


def uniqueness_control():
    # Gonzalez-Jimenez and Xarles establish the maximum through N=52.
    # This computation checks the tie itself, not global optimality.
    squares = {i*i for i in range(31)}
    def indices(b):
        return [i for i in range(35) if 24*i + b in squares]
    first = indices(1)
    shifted = indices(25)
    require(len(first) == len(shifted) == 9, (first, shifted))
    require(34 not in first, "unexpected jump at 35")
    return {"N": 35, "step": 24, "offset_1": first, "offset_25": shifted,
            "scope": "tie away from a jump; no unrestricted maximization tested"}


if __name__ == "__main__":
    print(json.dumps({"progressions": progression_checks(),
                      "density": density_checks(),
                      "spans": span_checks(),
                      "signed": signed_checks(),
                      "uniqueness_control": uniqueness_control()},
                     indent=2))
