"""Additional finite checks for the fourth edition. Uses threshold_table from v1.
Willy Nilsson directed the research. ChatGPT and Codex wrote the tests.
"""
from itertools import product as combinations_with_repeats
from json import dumps as to_json


def project_signature(pattern, masks):
    return tuple(tuple(x for bit, x in zip((1, 2), pair) if mask & bit)
                 for mask, pair in zip(masks, pattern))


def collapse(table, masks):
    out = {}
    for tau, cap in table.items():
        key = project_signature(tau, masks)
        old = out.get(key, -1)
        out[key] = None if old is None or cap is None else max(cap, old)
    return out


def refinement_checks():
    witness = threshold_table(2, [(1,)], 2, 1)
    if witness != {((0, 0),): 0, ((1, 0),): None}:
        raise AssertionError(witness)
    reduced = collapse(witness, (2,))
    if reduced.get(((0,),), -1) is not None or reduced.get(((1,),), -1) != -1:
        raise AssertionError(reduced)
    queries = tables = 0
    for B, q in combinations_with_repeats((2, 3, 5), (1, 2, 3, 4, 6)):
        for rows in (((1,), (-2,)), ((1, -3), (2, 1)), ((1, -2, 1), (-1, 0, 2))):
            table = threshold_table(B, rows, q, len(rows[0]))
            for masks in combinations_with_repeats(range(4), repeat=2):
                out = collapse(table, masks)
                keys = set(out)
                keys.add(((999,), (999,)))
                tables += 1
                for cut in (-1, 0, 1, 3, 17, 1000):
                    direct = {project_signature(tau, masks) for tau, cap in table.items()
                              if cap is None or cap > cut}
                    for key in keys:
                        k = out.get(key, -1)
                        if (k is None or k > cut) != (key in direct):
                            raise AssertionError((B, q, rows, masks, cut, key))
                        queries += 1
    return dict(reduced_tables=tables, threshold_queries=queries)


if __name__ == "__main__":
    print(to_json(refinement_checks(), sort_keys=True))
    print("Finite records only. The separate Lean project checks the abstract projection.")
