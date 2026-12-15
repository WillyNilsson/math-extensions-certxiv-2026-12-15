"""Finite exact controls for Recovering time from a set of recurrence values.
No testing of infinite exceptional sets or of the logical classification.
"""
from bisect import bisect_right
from itertools import combinations, permutations, product
from math import prod


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def det(rows):
    n = len(rows)
    total = 0
    for p in permutations(range(n)):
        inv = sum(p[i] > p[j] for i, j in combinations(range(n), 2))
        total += (-1)**inv * prod(rows[i][p[i]] for i in range(n))
    return total


def orbit():
    # Trace of ((2+i)(3+2 sqrt(-2)))^n, obtained by multiplying in
    # the two quadratic subfields. Cross-check via the quartic polynomial.
    a, b, c, d = 1, 0, 1, 0
    trace = []
    for _ in range(620):
        trace.append(4*a*c)
        a, b, c, d = 2*a-b, a+2*b, 3*c-4*d, 2*c+3*d
    coeff = [-7225, 2040, -282, 24]
    rows = [[int(i == j) for j in range(4)] for i in range(4)]
    for _ in range(12):
        rows.append([sum(k*x for k, x in zip(coeff, col))
                     for col in zip(*rows[-4:])])
    for n in range(len(trace)-4):
        check(sum(x*k for x, k in zip(trace[n:], coeff)) == trace[n+4], 'quartic')
    # Fixed positive sample positions that do not include the starting value.
    best = None
    for shifts in combinations(range(1, 12), 4):
        if not det([rows[k] for k in shifts]):
            continue
        hits = [n for n in range(600) if trace[n] < 0
                and all(trace[n+k] > 0 for k in shifts)]
        if best is None or len(hits) > len(best[1]):
            best = shifts, hits
    shifts, hits = best
    matrix = [rows[k] for k in shifts]
    denom = det(matrix)
    check(len(hits) > 40, 'too few hidden states')
    for n in hits:
        samples = [trace[n+k] for k in shifts]
        for j in range(4):
            numerator = det([r[:j]+[v]+r[j+1:] for r, v in zip(matrix, samples)])
            check(numerator == denom*trace[n+j], 'signed state interpolation')
    print('Quartic trace, 616 identities. Positive sample offsets', shifts,
          'recover', len(hits), 'states with negative starting value.')


def clipped_words():
    # Real part of (2+i)^n. The two consecutive values determine
    # both real and imaginary parts. C=max(|x|,|y|) gives the order.
    x, y = 1, 0
    t = []
    for _ in range(600):
        t.append(x)
        x, y = 2*x-y, x+2*y
    norm = [max(abs(a), abs(2*a-b)) for a, b in zip(t, t[1:])]
    check(all(a < b for a, b in zip(norm, norm[1:])), 'ordering')
    pairs = {}
    for n in range(500):
        limits = norm[n:n+4]
        word = [bisect_right(limits, v)-1 for v in t[n:n+24]
                if limits[0] <= v < limits[-1]]
        for pair in zip(word, word[1:]):
            pairs.setdefault(pair, n)
    check(set(pairs) == set(product(range(3), repeat=2)), 'missing letter pair')
    print('All nine adjacent pairs of three letters, first threshold indices',
          [pairs[key] for key in sorted(pairs)])


def pooled():
    # Hidden summands in a pooled set. Keep finite examples strictly separate
    # from the existence proof for all sufficiently late genuine states.
    # In the first two runs every base is a power of 2. A separate
    # run adding 7 to the same branch deliberately changes the rank.
    for a, b, auxiliary in [(2, 4, None), (2, 4, 8), (2, 4, 7), (2, 3, 7)]:
        seq = [a**n+b**n for n in range(51)]
        pool = set(seq[:50])
        if auxiliary is not None:
            pool.update(auxiliary**n for n in range(50))
        candidates = set()
        for x, y in product(pool, repeat=2):
            z, w = x, y
            for _ in range(5):
                z, w = w, (a+b)*w-a*b*z
                if w not in pool:
                    break
            else:
                candidates.add((x, y))
        target = set(zip(seq[:44], seq[1:45]))
        check(target <= candidates, 'lost a genuine tuple')
        check(not candidates-target, 'unexpected finite pool match')
        for n in range(44):
            x, y = seq[n:n+2]
            check(b*x-y == (b-a)*a**n and y-a*x == (b-a)*b**n, 'projection')
        print('Branch', (a, b), 'auxiliary', auxiliary, 'genuine starts', len(target),
              'rejected pairs', len(pool)**2-len(candidates))
    # A branch with a sign exception must be treated differently from a full range.
    check([n for n in range(120) if 9-2**n-3**n >= 0] == [0, 1], 'clipping')


def repeated():
    # Carry and least-witness tests, directly on small integers. Check
    # the congruence by enumerating every smaller candidate exponent.
    choices = 0
    anchors = 0
    for base in range(2, 9):
        for size in range(1, 4):
            for subset in combinations(range(6), size):
                N = sum(base**i for i in subset)
                period = base**min(subset)
                def short(x):
                    digits = []
                    while x:
                        x, digit = divmod(x, base)
                        digits.append(digit)
                    return sum(digits) <= size+1 and sum(d != 0 for d in digits) <= size
                check(short(N) and short(N+period), 'anchor endpoints')
                for r in range(1, period):
                    check(not short(N+r), 'interior carry')
                anchors += 1
        for a in range(3, 26):
            u = base**a
            denom = (u-1)**2
            minimum = 2*a*a
            for b in range(1, minimum+1):
                r, rem = divmod(base**b-1-2*a*u*(u-1), denom)
                check((not rem and r >= 0) == (b == minimum), 'least square witness')
                choices += 1
            residual = (r+2*a)*u*u-2*(r+a)*u+r
            check(residual+1 == base**minimum, 'difference formula')
    print('Repeated roots,', anchors, 'anchor intervals and', choices, 'candidate exponents.')


def existential():
    # Exhaust the small range of the proposed quantifier-free state graph.
    comparisons = 0
    bounds = 0
    for B in range(2, 10):
        U = {m*B**m for m in range(14)}
        for m in range(1, 7):
            A = m*B**m
            possible = {x//B-A for x in U if B*A < x <= 2*B*A and x % B == 0}
            check(possible == {B**m}, 'positive graph recovery')
            comparisons += 1
        for a in range(3, 10):
            q = B**a
            cutoff = 3*q
            check(2*a*a < cutoff, 'true offset outside existential guard')
            # The congruence permits b=a*(2a+j*(q-1)). Check the two
            # nearest other representatives and the exact positive one.
            for j in range(-1, 2):
                b = a*(2*a+j*(q-1))
                check((0 < b < cutoff) == (j == 0), 'spurious exponent')
                bounds += 1
    print('Existential tests,', comparisons, 'graph tests and', bounds, 'guard checks.')



def affine_tail():
    # Integral tail v_m=(c+d*m)*B**m with d=h/B. Include all earlier
    # values below the cutoff as noise, and clear every denominator.
    recovered = rejected = false_readings = boundaries = 0
    for B in range(2, 10):
        for h in (1, B-1, B, B+1, 2*B-1, 3*B):
            c = (h+B-1)//B
            tail = []
            for m in range(13):
                value, rem = divmod((c*B+h*m)*B**m, B)
                check(rem == 0, 'nonintegral test tail')
                tail.append(value)
            check(all(v < w for v, w in zip(tail, tail[1:])), 'tail order')
            members = set(range(c)) | set(tail)

            def relation(v, w, T, A):
                return (v in members and w in members and c <= v
                        and B*v < w <= 2*B*v and w == B*v+h*T
                        and B*v == B*c*T+h*A and T >= 0 and A >= 0)

            wanted = {(v, w): (B**m, m*B**m)
                      for m, (v, w) in enumerate(zip(tail, tail[1:]))}
            for v, w in product(members, repeat=2):
                # If an integral pair can satisfy both equalities it is
                # uniquely this one. Floor candidates also test failures
                # of the cleared identities when a quotient is inexact.
                T = (w-B*v)//h
                A = (B*v-B*c*T)//h
                if (v, w) not in wanted:
                    check(not relation(v, w, T, A), 'false affine candidate')
                    rejected += 1
                    continue
                check(relation(v, w, T, A) and wanted[v, w] == (T, A),
                      'affine state recovery')
                recovered += 1
                boundaries += (w == 2*B*v)
                for dT, dA in [(0, 1), (1, 0), (1, 1)]:
                    check(not relation(v, w, T+dT, A+dA), 'false affine readings')
                    false_readings += 1
    check(boundaries > 0, 'upper endpoint was not exercised')
    print('Affine tails,', recovered, 'recovered,', rejected,
          'false pairs and', false_readings, 'altered readings rejected,',
          boundaries, 'upper endpoints.')


def separator_tree(xs, members):
    if len(xs) == 1:
        return xs[0] in members
    mid = len(xs)//2
    return (sum(xs) in members and separator_tree(xs[:mid], members)
            and separator_tree(xs[mid:], members))


def one_entry():
    # Concrete anchor data, including an unused exponent 2. Test the
    # separator and the global coefficient equation independently of H10.
    branches = [((0,), 0), ((0, 1), 1), ((0, 3), 1),
                ((0, 1, 3), 1), ((0, 1, 3), 2)]
    tuples = hits = polluted = orphaned = 0
    for B in range(2, 8):
        anchors = []
        for offsets, slot in branches:
            D = 1
            N = sum(B**(D+a) for a in offsets)
            # Exact A_N and V_i, without normalizing away B**N.
            powers = tuple(B**(N+D+a) for a in offsets)
            check(sum(powers) == N*B**N, 'anchor decomposition')
            anchors.append((N, powers, slot))
        limit = max(N for N, _, _ in anchors)+4
        readings = [m*B**m for m in range(limit+1)]
        members = set(readings)
        # Cover every possible intermediate sum in these finite tests.
        check(readings[-1] > 5*max(readings[N] for N, _, _ in anchors),
              'insufficient membership window')
        for xs in product(readings[:7], repeat=5):
            check(separator_tree(xs, members) == (sum(x != 0 for x in xs) <= 1),
                  'tree separator')
            tuples += 1
        if B == 2:
            bad = (2, 2, 2, 2, 0)
            check(sum(bad) in members and not separator_tree(bad, members),
                  'root-only test would miss contamination')

        accepted = set()
        for active in range(len(anchors)):
            witnesses = 0
            # One selected branch. Inactive branches are still allowed
            # nonzero candidate anchors until the separator rejects them.
            for filled in product((0, 1), repeat=len(anchors)):
                xs = [flag*readings[N] for flag, (N, _, _) in zip(filled, anchors)]
                if xs[active] < 1:
                    continue
                if not separator_tree(xs, members):
                    polluted += 1
                    continue
                # Independently try nonzero slots in each inactive branch.
                for enabled in product((0, 1), repeat=len(anchors)):
                    slots = [tuple(flag*p for p in powers)
                             for flag, (_, powers, _) in zip(enabled, anchors)]
                    if any(sum(row) != x for row, x in zip(slots, xs)):
                        orphaned += 1
                        continue
                    check(all(not any(row) for j, row in enumerate(slots)
                              if j != active), 'inactive slot leaked')
                    y = sum(row[0] for row in slots)
                    w = sum(row[i] for row, (_, _, i) in zip(slots, anchors))
                    offsets, slot = branches[active]
                    solutions = [z for z in range(B**3+2) if z*y == w]
                    check(y > 0 and solutions == [B**offsets[slot]],
                          'global coefficient equation')
                    accepted.update(solutions)
                    witnesses += 1
            check(witnesses == 1, 'candidate branch suppression')
            hits += witnesses
        check(accepted == {1, B, B**3}, 'unlisted or missing parameter')
    check(polluted > 0 and orphaned > 0, 'missing negative tests')
    print('One-entry tests,', tuples, 'tree assignments,', hits,
          'isolated branches,', polluted, 'contaminated anchor assignments and',
          orphaned, 'inconsistent slot assignments rejected.')


if __name__ == '__main__':
    orbit()
    clipped_words()
    pooled()
    repeated()
    existential()
    affine_tail()
    one_entry()
    print('Finite controls passed. No infinite theorem was checked.')
