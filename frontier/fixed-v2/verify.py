"""Finite Section 8 controls, separate from the Lean proofs and earlier suite.
Willy Nilsson directed the research. ChatGPT wrote the tests.
"""
from itertools import product
from json import dumps


def require(condition, *details):
    if not condition:
        raise AssertionError(details)


def guarded(events, b, same=True):
    return [(a, tag) for a, tag in events if a >= b
            and not any(b <= t <= a and j != tag for t, j in events)
            and (not same or not any(b <= t < a and j == tag for t, j in events))]


def ordered():
    streams = queries = ambiguous = 0
    for length in range(1, 7):
        for choices in product(tuple(product((1, 3), (0, 1))), repeat=length):
            a = 0
            events = []
            for delta, tag in choices:
                a += delta
                events.append((a, tag))
            streams += 1
            for b in range(a + 1):
                want = next(row for row in events if row[0] >= b)
                old = guarded(events, b, same=False)
                require(guarded(events, b) == [want], events, b)
                require({row[1] for row in old} == {want[1]}, events, b, old)
                ambiguous += len(old) > 1
                queries += 1
            require(not guarded(events, a+1), events)
    require((streams, queries) == (5460, 67356))
    require(ambiguous > 0)
    return dict(streams=streams, covered=queries, old_multiple=ambiguous)


def keyed(row):
    return 2 * row[0] + row[1]


def valid_choice(events, u, x):
    if x is None:
        return all(keyed(w) < u for w in events)
    return (x in events and keyed(x) >= u
            and all(not (u <= keyed(w) < keyed(x)) for w in events))


def pairs():
    # Exhaust both tags at each anchor, including cross-tag ties and no events.
    domain = list(product(range(4), range(2)))
    candidates = [None] + domain
    total = 0
    for mask in range(1 << len(domain)):
        events = [row for i, row in enumerate(domain) if mask & (1 << i)]
        events.reverse()
        for b in range(5):
            answers = []
            for x in candidates:
                if valid_choice(events, 2*b, x):
                    for y in candidates:
                        if ((x is None and y is None) or
                                (x is not None and valid_choice(events, keyed(x)+1, y))):
                            answers.append((x, y))
            direct = sorted(row for row in events if row[0] >= b)
            want = tuple((direct + [None, None])[:2])
            require(answers == [want], events, b, answers)
            total += 1
    require(total == 1280)
    return total


def padding():
    # Independent lookup on short prefixes with nonmonotone length bounds.
    # Avoid huge intervals by keeping f bounded in this finite control.
    checked = 0
    for f in (lambda n: 0, lambda n: 7 - n % 8, lambda n: n % 5,
              lambda n: 6 if n == 1 else 0):
        for gaps in product((0, 1, 5), repeat=5):
            x, anchors, inputs = 1, [], []
            for gap in gaps:
                inputs.append(x)
                a = x + gap
                anchors.append(a)
                peak = max(f(n) for n in range(1, a.bit_length()+1))
                x = 1 + max(a, 2**peak)
            for i, x in enumerate(inputs):
                require(next(k for k, a in enumerate(anchors) if a >= x) == i)
            for b in range(anchors[-2]+1):
                second = [a for a in anchors if a >= b][1]
                require(second.bit_length() > f(max(1, b.bit_length())), anchors, b)
                checked += 1
    return checked


if __name__ == "__main__":
    print(dumps(dict(**ordered(), keyed_thresholds=pairs(), padded_thresholds=padding()),
                sort_keys=True))
    print("Finite checks of ordered selection, ties, absence and size only.")
