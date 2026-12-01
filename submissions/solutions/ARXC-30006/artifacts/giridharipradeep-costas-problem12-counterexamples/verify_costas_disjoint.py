#!/usr/bin/env python3
"""Independent verifier for ARXC-30006 (Drakakis 2011, Problem 12 counterexamples).

Verifies that p3 = (1, 3, 2) is a 3x3 Costas permutation whose distance-vector set
{(j - i, f(j) - f(i)) : 1 <= i < j <= n} is strictly disjoint from explicit
Costas permutations of orders n = 7, 8, 9, 10, 11, 12, 13, 14, 15.
"""
from __future__ import annotations


def is_costas(perm: tuple[int, ...]) -> bool:
    n = len(perm)
    if sorted(perm) != list(range(1, n + 1)):
        return False
    for d in range(1, n):
        seen: set[int] = set()
        for i in range(n - d):
            diff = perm[i + d] - perm[i]
            if diff in seen:
                return False
            seen.add(diff)
    return True


def distance_vectors(perm: tuple[int, ...]) -> set[tuple[int, int]]:
    n = len(perm)
    return {(j - i, perm[j] - perm[i]) for i in range(n) for j in range(i + 1, n)}


P3 = (1, 3, 2)
COUNTEREXAMPLES = {
    7: (2, 5, 6, 4, 1, 7, 3),
    8: (6, 2, 8, 5, 3, 4, 7, 1),
    9: (3, 8, 2, 5, 6, 1, 9, 7, 4),
    10: (2, 6, 9, 4, 5, 10, 8, 1, 7, 3),
    11: (2, 9, 6, 11, 4, 5, 1, 10, 8, 3, 7),
    12: (2, 7, 10, 5, 9, 1, 11, 8, 6, 12, 3, 4),
    13: (2, 6, 12, 1, 11, 9, 4, 13, 7, 10, 3, 8, 5),
    14: (1, 7, 10, 3, 12, 13, 4, 8, 2, 14, 6, 11, 9, 5),
    15: (1, 4, 13, 11, 15, 5, 12, 9, 3, 8, 14, 6, 7, 2, 10),
}


def main() -> None:
    assert is_costas(P3), "P3 is not Costas"
    v3 = distance_vectors(P3)
    assert v3 == {(1, 2), (1, -1), (2, 1)}
    for n, perm in sorted(COUNTEREXAMPLES.items()):
        assert len(perm) == n
        assert is_costas(perm), f"order {n} is not Costas"
        vn = distance_vectors(perm)
        overlap = v3 & vn
        assert not overlap, f"order {n} overlaps on {overlap}"
        print(f"PASS n={n}: Costas=True, |D(P3) intersect D(Pn)| = 0")


if __name__ == "__main__":
    main()
