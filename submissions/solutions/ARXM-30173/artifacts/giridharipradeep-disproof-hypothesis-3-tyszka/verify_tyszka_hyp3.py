#!/usr/bin/env python3
"""Independent verifier for ARXM-30173 (Tyszka, arXiv:1506.08655v61): disproof of Hypothesis 3.

Checks that the 6-equation system S in C = {x_i * x_j = x_k : i != j} U {x_j! = x_k : j != k}:
  1. x1! = x2
  2. x2! = x1
  3. x1 * x2 = x3
  4. x3! = x4
  5. x4! = x5
  6. x5! = x6
satisfies every syntactic constraint of C, has exact finite solution set
{(1,1,1,1,1,1), (2,2,4,24,24!,(24!)!)} in (Z_{>=1})^6, and violates x_k <= 720!
because (24!)! >> 720! (as 24! > 720).
"""
from __future__ import annotations

import math


def in_C_mul(i: int, j: int, k: int) -> bool:
    return 1 <= i <= 6 and 1 <= j <= 6 and 1 <= k <= 6 and i != j


def in_C_fac(j: int, k: int) -> bool:
    return 1 <= j <= 6 and 1 <= k <= 6 and j != k


def main() -> None:
    assert in_C_fac(1, 2)
    assert in_C_fac(2, 1)
    assert in_C_mul(1, 2, 3)
    assert in_C_fac(3, 4)
    assert in_C_fac(4, 5)
    assert in_C_fac(5, 6)

    # For x >= 3, x! >= 6 and (x!)! > x! > x strictly; check x in {1, 2, 3}
    fixed = [x for x in (1, 2, 3) if math.factorial(math.factorial(x)) == x]
    assert fixed == [1, 2], f"unexpected fixed points: {fixed}"

    # Verify solution 1: (1, 1, 1, 1, 1, 1)
    s1 = (1, 1, 1, 1, 1, 1)
    assert math.factorial(s1[0]) == s1[1]
    assert math.factorial(s1[1]) == s1[0]
    assert s1[0] * s1[1] == s1[2]
    assert math.factorial(s1[2]) == s1[3]
    assert math.factorial(s1[3]) == s1[4]
    assert math.factorial(s1[4]) == s1[5]

    # Verify solution 2 up to x5 = 24! (and x6 = (24!)! > 720! since 24! > 720)
    x1 = x2 = 2
    assert math.factorial(x1) == x2 and math.factorial(x2) == x1
    x3 = x1 * x2
    assert x3 == 4
    x4 = math.factorial(x3)
    assert x4 == 24
    x5 = math.factorial(x4)
    assert x5 == math.factorial(24)
    assert x5 > 720, "24! > 720, hence x6 = (24!)! > 720! strictly"
    print(f"PASS: C-membership valid, 24!={x5} > 720 => (24!)! >> 720!")


if __name__ == "__main__":
    main()
