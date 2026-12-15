"""Finite controls added for the third edition. No infinite claims are tested.
Willy Nilsson directed the research. ChatGPT and Codex wrote the checks.
"""
from itertools import product
from json import dumps


def check(ok, *args):
    if not ok:
        raise AssertionError(args)


def parity():
    total = 0
    for length in range(129):
        for cut in range(length+1):
            errors = sum((b % 2 == 0) != (b < cut) for b in range(length))
            check(2*errors <= length+1, length, cut)
            total += 1
    return total


def all_answers():
    # A set bit represents a rejection. Compare it to every initial segment.
    tests = 0
    for length in range(12):
        for word in product((False, True), repeat=length):
            count = sum(word)
            for cut in range(length+1):
                errors = sum(word[b] != (b >= cut) for b in range(length))
                if 2*count >= length:
                    if cut == length:
                        check(length <= 2*errors, word, cut)
                else:
                    check(length <= 2*errors+2*cut, word, cut)
                tests += 1
    return tests


def simultaneous():
    # Overlapping signs have supports of three each. Congruence has support five.
    tests = 0
    for base, q in product((2, 3, 5), (1, 4, 6, 11)):
        values = [i*base**i for i in range(6)]
        residues = []
        p, a = 1 % q, 0
        for _ in values:
            residues.append(a)
            p, a = base*p % q, base*(p+a) % q
        for ix in product(range(len(values)), repeat=5):
            x, y, z, u, v = (values[i] for i in ix)
            direct = (x+y > z, z-u == v, (x-2*y+3*z+u-5*v) % q)
            r = [residues[i] for i in ix]
            via_unary = (values[ix[0]] + values[ix[1]] > values[ix[2]],
                         values[ix[2]] == values[ix[3]] + values[ix[4]],
                         sum(c*b for c, b in zip((1, -2, 3, 1, -5), r)) % q)
            check(via_unary == direct, base, q, ix)
            tests += 1
    return tests


def powers():
    count = 0
    for B, x, y in product(range(2, 9), range(11), range(9)):
        h = (x+1)*(y+1)+2
        H = B**h
        q, r = divmod(B**(h*y), H-x)
        check(r == x**y and 0 <= r < H-x and q >= 0, B, x, y)
        count += 1
    return count


if __name__ == "__main__":
    print(dumps(dict(parity=parity(), prefix_errors=all_answers(),
                     simultaneous=simultaneous(), powers=powers()), sort_keys=True))
    print("Finite counts, shared residues and power gates only.")
