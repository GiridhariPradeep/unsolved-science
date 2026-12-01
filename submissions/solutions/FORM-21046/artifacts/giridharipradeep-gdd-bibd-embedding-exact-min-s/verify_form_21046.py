"""
Independent exact verifier for FORM-21046:
Sarvate & Zhang (JCMCC 121, 2024, pp. 53-57), "An Open Problem in Embedding".

Verifies:
  1. Universal Necessary Conditions (N1)-(N4) across (m, n, lam) grid and
     strict lower-bound impossibility of s = 4 for m = 3, lam = 1.
  2. Theorem 2 boundary family: exact explicit embeddings of GDD(m, m+4, 3; 0, 1)
     into STS(m*(m+4) + m + 1) (so s = m + 1, disproving s = mn + 3) for
     m in {7, 13, 19, 25}.
  3. Theorem 3 base cases: exact explicit embeddings of GDD(3, n, 3; 0, 1)
     into STS(3n + 6) (so s = 6, disproving s = 3n + 1) for n = 5 and n = 11.
  4. Theorem 4 explicit witness: exact embedding of GDD(3, 5, 3; 0, 5)
     into BIBD(19, 3, 5) (so s = 4, disproving s = 16).
  5. Theorem 5 explicit witness: exact embedding of GDD(7, 5, 3; 0, 7)
     into BIBD(37, 3, 7) (so s = 2, disproving s = 38).
"""

from collections import Counter


def verify_embedding(m, n, s, lam, extra_blocks):
    """
    Checks that extra_blocks decomposes H(m, n, s; lam) = lam * ((m*K_n) join K_s)
    into K_3 blocks:
      - Groups G_i = range(i*n, i*n + n) for i in range(m)
      - Extra set S = range(m*n, m*n + s)
      - Every intra-group pair, cross (G_i, S) pair, and intra-S pair has count == lam
      - Every inter-group pair (G_i, G_j with i != j) has count == 0
    """
    V = m * n + s
    assert (m * n + s) % 6 in (1, 3), f"Invalid BIBD order V={V}"
    counts = Counter()
    for blk in extra_blocks:
        assert len(blk) == 3 and len(set(blk)) == 3, f"Invalid block {blk}"
        a, b, c = sorted(blk)
        assert 0 <= a < b < c < V, f"Vertex out of range in {blk}"
        counts[(a, b)] += 1
        counts[(a, c)] += 1
        counts[(b, c)] += 1

    # Check exact block count
    expected_edges = lam * (m * n * (n - 1) // 2 + m * n * s + s * (s - 1) // 2)
    assert expected_edges % 3 == 0
    assert len(extra_blocks) == expected_edges // 3

    for u in range(V):
        gu = u // n if u < m * n else -1
        for v in range(u + 1, V):
            gv = v // n if v < m * n else -1
            expected = 0 if (gu != -1 and gv != -1 and gu != gv) else lam
            got = counts[(u, v)]
            assert got == expected, (
                f"Pair ({u},{v}) [groups {gu},{gv}]: got {got}, expected {expected}"
            )
    return len(extra_blocks)


def one_factorization_even(verts):
    """Standard 1-factorization of K_{2k} into 2k - 1 perfect matchings."""
    k2 = len(verts)
    assert k2 % 2 == 0 and k2 >= 2
    n1 = k2 - 1
    factors = []
    for r in range(n1):
        f = [(verts[n1], verts[r])]
        for j in range(1, k2 // 2):
            f.append((verts[(r - j) % n1], verts[(r + j) % n1]))
        factors.append(f)
    return factors


def min_necessary_s(m, n, lam):
    """Smallest positive integer s satisfying necessary conditions (N1)-(N4)."""
    for s in range(2, 2 * m * n + 10, 2):
        if (m * n + s) % 6 not in (1, 3):
            continue
        if lam * (s - 1) < m:
            continue
        rem = (lam * (s - 1)) % 3
        tmin = s // 2
        while tmin % 3 != rem:
            tmin += 1
        tquad = (lam * n * s) // 2 - lam * n * (n - 1) // 2
        if m * max(tmin, tquad) > lam * s * (s - 1) // 2:
            continue
        if s == 2:
            if lam % 6 == 1 and lam < m:
                continue
            if lam % 6 == 5 and lam < 5 * m:
                continue
        return s
    raise AssertionError("No admissible s found")


def verify_thm2_boundary(m):
    """Explicit embedding of GDD(m, m+4, 3; 0, 1) into STS(m(m+4) + m + 1)."""
    assert m % 6 == 1 and m >= 7
    n = m + 4
    s = m + 1
    assert min_necessary_s(m, n, 1) == s
    S = list(range(m * n, m * n + s))
    M_list = one_factorization_even(S)
    blocks = []
    for i in range(m):
        G = list(range(i * n, (i + 1) * n))
        inf = G[0]
        G_rest = G[1:]
        F_list = one_factorization_even(G_rest)
        hole_pts = [inf] + S
        for h, f in zip(hole_pts, F_list):
            for u, v in f:
                blocks.append((h, u, v))
        for a, b in M_list[i]:
            blocks.append((a, b, inf))
    return verify_embedding(m, n, s, 1, blocks)


def verify_m3_n5_s6():
    """Explicit embedding of GDD(3, 5, 3; 0, 1) into STS(21), s = 6."""
    m, n, s = 3, 5, 6
    assert min_necessary_s(m, n, 1) == s
    S = list(range(m * n, m * n + s))
    # 3 edge-disjoint double stars decomposing K_6:
    H = [
        (S[0], S[1], S[2], S[4], S[3], S[5]),
        (S[2], S[3], S[4], S[1], S[5], S[0]),
        (S[4], S[5], S[1], S[3], S[0], S[2]),
    ]
    blocks = []
    for i in range(m):
        x = list(range(i * n, (i + 1) * n))
        c1, c2, l1, l2, l3, l4 = H[i]
        v = [x[0], x[2], x[3], x[1], x[4]]
        F = {}
        for k in range(5):
            F[v[k]] = [(v[(k + 1) % 5], v[(k + 4) % 5]), (v[(k + 2) % 5], v[(k + 3) % 5])]
        blocks.extend([
            (c1, l1, x[0]),
            (c1, l2, x[1]),
            (c2, l3, x[2]),
            (c2, l4, x[3]),
            (c1, c2, x[4]),
        ])
        for leaf, miss in [(l1, x[0]), (l2, x[1]), (l3, x[2]), (l4, x[3])]:
            for u, w in F[miss]:
                blocks.append((leaf, u, w))
        blocks.append((c1, x[2], x[3]))
        blocks.append((c2, x[0], x[1]))
    return verify_embedding(m, n, s, 1, blocks)


def verify_m3_n11_s6():
    """Explicit embedding of GDD(3, 11, 3; 0, 1) into STS(39), s = 6."""
    m, n, s = 3, 11, 6
    assert min_necessary_s(m, n, 1) == s
    S = list(range(m * n, m * n + s))
    H = [
        (S[0], S[1], S[2], S[4], S[3], S[5]),
        (S[2], S[3], S[4], S[1], S[5], S[0]),
        (S[4], S[5], S[1], S[3], S[0], S[2]),
    ]
    tris = [
        (1, 7, 9), (0, 2, 9), (0, 1, 3), (2, 7, 8), (1, 4, 5),
        (2, 3, 5), (1, 2, 6), (0, 6, 10), (4, 8, 10),
    ]
    matchings = [
        [(3, 4), (5, 8), (6, 7), (9, 10)],          # c1 (misses 0,1,2)
        [(3, 6), (4, 7), (5, 10), (8, 9)],          # c2 (misses 0,1,2)
        [(0, 4), (2, 10), (3, 7), (5, 9), (6, 8)],  # l1 (misses 1)
        [(0, 5), (2, 4), (3, 8), (6, 9), (7, 10)],  # l3 (misses 1)
        [(0, 7), (1, 8), (3, 10), (4, 9), (5, 6)],  # l2 (misses 2)
        [(0, 8), (1, 10), (3, 9), (4, 6), (5, 7)],  # l4 (misses 2)
    ]
    blocks = []
    for i in range(m):
        x = list(range(i * n, (i + 1) * n))
        c1, c2, l1, l2, l3, l4 = H[i]
        # Type 1 blocks using x[0], x[1], x[2]
        blocks.extend([
            (c1, c2, x[0]),
            (c1, l1, x[1]),
            (c2, l3, x[1]),
            (c1, l2, x[2]),
            (c2, l4, x[2]),
        ])
        # Type 3 blocks inside G_i
        for a, b, c in tris:
            blocks.append((x[a], x[b], x[c]))
        # Type 2 blocks for c1, c2, l1, l3, l2, l4
        for s_pt, m_edges in zip([c1, c2, l1, l3, l2, l4], matchings):
            for u, w in m_edges:
                blocks.append((s_pt, x[u], x[w]))
    return verify_embedding(m, n, s, 1, blocks)


def verify_m3_n5_s4_lam5():
    """Explicit embedding of GDD(3, 5, 3; 0, 5) into BIBD(19, 3, 5), s = 4."""
    m, n, s, lam = 3, 5, 4, 5
    assert min_necessary_s(m, n, lam) == s
    S = list(range(m * n, m * n + s))
    sts9 = [
        (0, 1, 2), (3, 4, 5), (6, 7, 8),
        (0, 3, 6), (1, 4, 7), (2, 5, 8),
        (0, 4, 8), (1, 5, 6), (2, 3, 7),
        (0, 5, 7), (1, 3, 8), (2, 4, 6),
    ]
    blocks = []
    for i in range(m):
        G = list(range(i * n, (i + 1) * n))
        pts = G + S
        for a, b, c in sts9:
            blocks.append((pts[a], pts[b], pts[c]))
        c5_a = [(G[0], G[1]), (G[1], G[2]), (G[2], G[3]), (G[3], G[4]), (G[4], G[0])]
        c5_b = [(G[0], G[2]), (G[2], G[4]), (G[4], G[1]), (G[1], G[3]), (G[3], G[0])]
        for _ in range(2):
            for a_s, cyc in zip(S, [c5_a, c5_a, c5_b, c5_b]):
                for u, w in cyc:
                    blocks.append((a_s, u, w))
    blocks.extend([
        (S[0], S[1], S[2]), (S[0], S[1], S[3]), (S[0], S[2], S[3]), (S[1], S[2], S[3])
    ])
    return verify_embedding(m, n, s, lam, blocks)


def verify_m7_n5_s2_lam7():
    """Explicit embedding of GDD(7, 5, 3; 0, 7) into BIBD(37, 3, 7), s = 2."""
    m, n, s, lam = 7, 5, 2, 7
    assert min_necessary_s(m, n, lam) == s
    a_s, b_s = m * n, m * n + 1
    blocks = []
    for i in range(m):
        G = list(range(i * n, (i + 1) * n))
        inf, x1, x2, x3, x4 = G
        blocks.append((a_s, b_s, inf))
        A_edges = [
            (inf, x1), (inf, x1), (inf, x2), (inf, x2), (inf, x3), (inf, x4),
            (x1, x2), (x1, x3), (x1, x3), (x1, x4), (x1, x4),
            (x2, x3), (x2, x3), (x2, x4), (x2, x4), (x3, x4), (x3, x4),
        ]
        B_edges = [
            (inf, x3), (inf, x3), (inf, x4), (inf, x4), (inf, x1), (inf, x2),
            (x3, x4), (x1, x3), (x1, x3), (x1, x4), (x1, x4),
            (x2, x3), (x2, x3), (x2, x4), (x2, x4), (x1, x2), (x1, x2),
        ]
        for u, w in A_edges:
            blocks.append((a_s, u, w))
        for u, w in B_edges:
            blocks.append((b_s, u, w))
        for u, w in [
            (x1, x2), (x1, x2), (x3, x4), (x3, x4),
            (x1, x3), (x1, x4), (x2, x3), (x2, x4),
        ]:
            blocks.append((inf, u, w))
        blocks.extend([
            (x1, x2, x3), (x1, x2, x4), (x1, x3, x4), (x2, x3, x4)
        ])
    return verify_embedding(m, n, s, lam, blocks)


def main():
    total_blocks = 0
    for m in [7, 13, 19, 25]:
        nb = verify_thm2_boundary(m)
        total_blocks += nb
    total_blocks += verify_m3_n5_s6()
    total_blocks += verify_m3_n11_s6()
    total_blocks += verify_m3_n5_s4_lam5()
    total_blocks += verify_m7_n5_s2_lam7()
    # Cross-check necessary bounds for m = 3, lam = 1 across n = 5, 11, 17, 23, 29
    for n in [5, 11, 17, 23, 29]:
        assert min_necessary_s(3, n, 1) == 6
        assert min_necessary_s(3, n, 5) == 4
    print(
        f"PASS: verified exact necessary bounds (N1)-(N4) and 8 explicit BIBD embeddings "
        f"({total_blocks} total extra blocks): Thm 2 boundary m in {{7,13,19,25}} (s=m+1), "
        f"Thm 3 (m=3, n=5,11, lam=1 -> s=6), Thm 4 (m=3, n=5, lam=5 -> s=4), "
        f"and Thm 5 (m=7, n=5, lam=7 -> s=2), refuting Sarvate-Zhang's s=mn+1,mn+3 conjecture."
    )


if __name__ == "__main__":
    main()
