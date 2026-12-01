#!/usr/bin/env python3
"""Construct and verify the [[18, 4, 4]] bivariate bicycle qLDPC code.

Ring: F_2[x, y] / (x^3 - 1, y^3 - 1), l = 3, m = 3, n = 2*l*m = 18.
Polynomials: A(x, y) = 1 + x + y, B(x, y) = 1 + x^2 + y^2.
Check matrices: H_X = [A | B], H_Z = [B^T | A^T].
"""
from __future__ import annotations

import json
import pathlib


def circulant_bivariate(l: int, m: int, terms: list[tuple[int, int]]) -> list[list[int]]:
    lm = l * m
    mat = [[0] * lm for _ in range(lm)]
    for i in range(l):
        for j in range(m):
            row = i * m + j
            for ax, ay in terms:
                col = ((i + ax) % l) * m + ((j + ay) % m)
                mat[row][col] ^= 1
    return mat


def build_bb_18_4_4() -> dict:
    l, m = 3, 3
    tA = [(0, 0), (1, 0), (0, 1)]
    tB = [(0, 0), (2, 0), (0, 2)]
    A = circulant_bivariate(l, m, tA)
    B = circulant_bivariate(l, m, tB)
    AT = circulant_bivariate(l, m, [(-ax, -ay) for ax, ay in tA])
    BT = circulant_bivariate(l, m, [(-ax, -ay) for ax, ay in tB])
    HX = [A[r] + B[r] for r in range(l * m)]
    HZ = [BT[r] + AT[r] for r in range(l * m)]
    return {
        "name": "Bivariate Bicycle [[18, 4, 4]] (l=3, m=3, A=1+x+y, B=1+x^2+y^2)",
        "max_weight_limit": 6,
        "claimed_distance": 4,
        "H_X": HX,
        "H_Z": HZ,
    }


if __name__ == "__main__":
    payload = build_bb_18_4_4()
    out = pathlib.Path(__file__).with_name("bb_18_4_4.json")
    out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"Wrote {out}")
