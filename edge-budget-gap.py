"""Independent exact check for the order-eight edge-budget examples."""
from itertools import combinations


def profile(edges):
    count = [0] * 8
    for a, b, c in combinations(range(8), 3):
        if {(a, b), (a, c), (b, c)} <= edges:
            for v in (a, b, c):
                count[v] += 1
    return tuple(count)


def graph(words):
    return {tuple(ord(v) - ord("a") for v in word) for word in words.split()}


def spectra(targets):
    """Sort profiles, so after choosing h we may fix its neighbors to 0,...,d-1."""
    totals = {p: set() for p in targets}
    examined = 0
    for d in range(8):
        mandatory = {(v, 7) for v in range(d)}
        inside = list(combinations(range(d), 2))
        other = [e for e in combinations(range(7), 2) if e[1] >= d]
        for maximum in {p[-1] for p in targets}:
            for neighborhood in combinations(inside, maximum):
                for s in range(len(other) + 1):
                    for rest in combinations(other, s):
                        edges = mandatory.union(neighborhood, rest)
                        p = tuple(sorted(profile(edges)))
                        if p in totals:
                            totals[p].add(len(edges))
                        examined += 1
    return totals, examined


if __name__ == "__main__":
    p = (2, 3, 3, 3, 4, 4, 5, 9)
    g16 = graph("af ag ah bd bg bh ce cf ch dg dh ef eg eh fh gh")
    g18 = graph("ae af ag bd be bf bh cd ce cf ch dg dh eg eh fg fh gh")
    assert len(g16) == 16 and len(g18) == 18 and profile(g16) == profile(g18) == p
    expected = {
        p: {16, 18},
        (3, 3, 3, 3, 3, 5, 5, 8): {15, 18},
        (3, 3, 3, 3, 5, 5, 5, 6): {15, 16, 18},
    }
    actual, examined = spectra(expected)
    assert actual == expected, actual
    for target, totals in actual.items():
        print(f"{target}: {sorted(totals)}")
    print(f"{examined:,} fixed-neighborhood graphs checked")
