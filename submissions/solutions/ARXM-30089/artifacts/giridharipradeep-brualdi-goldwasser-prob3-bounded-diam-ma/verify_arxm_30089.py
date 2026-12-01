"""Exact rational verification for Brualdi-Goldwasser (1984) Problem 3 on ARXM-30089.

Verifies:
1. Direct matrix-permanent computation per(L(T)) / prod_v d(v) matches the tree
   matching-polynomial identity sum_{M in M(T)} prod_{uv in M} 1/(d(u)d(v)) on all
   non-isomorphic trees of orders n = 4..8.
2. Exhaustive exact rational verification across all 5,444 non-isomorphic trees on
   4 <= n <= 14 vertices of the exact closed-form maxima and unique extremal trees for:
   - T_1(n, 2): star S_n, pi = 2 (n >= 3)
   - T_1(n, 3): balanced double star DS(floor(n/2), ceil(n/2)),
     pi = 4 - 2(n - 1) / (floor(n/2) * ceil(n/2)) (n >= 4)
   - T_1(n, 4): radius-<=2 star-partition theorem:
       * odd n = 2q + 1 >= 5: subdivided star T(2^q), pi = 2 * (3/2)^(q - 1)
       * even n in {6, 8, 10} (q in {3, 4, 5}): T(2^(q - 1), 1),
         pi = ((2q + 1) / q) * (3/2)^(q - 2)
       * even n = 2q >= 12 (q >= 6): phase transition to T(3, 2^(q - 2)),
         pi = ((20q - 22) / (9 * (q - 1))) * (3/2)^(q - 2)
   - T_2(n, 1): star S_n, pi = 2 (n >= 3)
   - T_2(n, 2): balanced 2-cover tree H(floor((n-1)/2), ceil((n-1)/2)),
     pi = 4 - (n - 1) / (floor((n-1)/2) * ceil((n-1)/2)) (n >= 5)
3. Exhaustive integer-partition verification of all radius-<=2 trees (diameter <= 4)
   for 5 <= n <= 30, confirming the strict local-improvement proof and the exact
   phase transition at n = 12 (441/40 > 351/32).
"""

from collections import deque
from fractions import Fraction
import sys


def gen_rooted_trees(n, memo=None):
    if memo is None:
        memo = {}
    if n in memo:
        return memo[n]
    if n == 1:
        memo[1] = [()]
        return memo[1]
    items = []
    for s in range(1, n):
        subs = gen_rooted_trees(s, memo)
        for idx in range(len(subs)):
            items.append((s, idx))
    items.reverse()
    out = []

    def backtrack(start_i, rem, acc):
        if rem == 0:
            out.append(tuple(gen_rooted_trees(s, memo)[idx] for s, idx in acc))
            return
        for i in range(start_i, len(items)):
            s, idx = items[i]
            if s <= rem:
                acc.append((s, idx))
                backtrack(i, rem - s, acc)
                acc.pop()

    backtrack(0, n - 1, [])
    memo[n] = out
    return out


def rooted_to_edges(rt):
    edges = []
    counter = [0]

    def build(node_rep):
        u = counter[0]
        counter[0] += 1
        for child_rep in node_rep:
            v = build(child_rep)
            edges.append((u, v))
        return u

    build(rt)
    return counter[0], edges


def canon_unrooted(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    deg = [len(adj[i]) for i in range(n)]
    leaves = [i for i in range(n) if deg[i] <= 1]
    rem = n
    while rem > 2:
        rem -= len(leaves)
        new_leaves = []
        for u in leaves:
            for v in adj[u]:
                deg[v] -= 1
                if deg[v] == 1:
                    new_leaves.append(v)
        leaves = new_leaves

    def encode(u, p):
        ch = sorted(encode(v, u) for v in adj[u] if v != p)
        return "(" + "".join(ch) + ")"

    return min(encode(c, -1) for c in leaves)


def gen_unlabeled_trees(n, memo):
    seen = {}
    for rt in gen_rooted_trees(n, memo):
        _, ed = rooted_to_edges(rt)
        c = canon_unrooted(n, ed)
        if c not in seen:
            seen[c] = ed
    return list(seen.values())


def ryser_permanent(mat):
    n = len(mat)
    row_sums = [0] * n
    total = 0
    full = 1 << n
    prev_gray = 0
    sign = 1 if (n % 2 == 0) else -1
    for k in range(1, full):
        gray = k ^ (k >> 1)
        diff = gray ^ prev_gray
        col = diff.bit_length() - 1
        adding = (gray & diff) != 0
        if adding:
            for r in range(n):
                row_sums[r] += mat[r][col]
        else:
            for r in range(n):
                row_sums[r] -= mat[r][col]
        prod = 1
        for r in range(n):
            prod *= row_sums[r]
        bits = gray.bit_count()
        term_sign = 1 if ((n - bits) % 2 == 0) else -1
        total += term_sign * prod
        prev_gray = gray
    return total


def laplacian_ratio_permanent(n, edges):
    deg = [0] * n
    mat = [[0] * n for _ in range(n)]
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
        mat[u][v] = -1
        mat[v][u] = -1
    prod_d = 1
    for i in range(n):
        mat[i][i] = deg[i]
        prod_d *= deg[i]
    return Fraction(ryser_permanent(mat), prod_d)


def tree_dp_stats(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    deg = [len(adj[i]) for i in range(n)]

    def bfs(src):
        dist = [-1] * n
        dist[src] = 0
        q = deque([src])
        far = src
        while q:
            u = q.popleft()
            far = u
            for v in adj[u]:
                if dist[v] == -1:
                    dist[v] = dist[u] + 1
                    q.append(v)
        return far, dist[far]

    u0, _ = bfs(0)
    _, diam = bfs(u0)

    order = []
    parent = [-1] * n
    q = deque([0])
    parent[0] = -2
    while q:
        u = q.popleft()
        order.append(u)
        for v in adj[u]:
            if parent[v] == -1:
                parent[v] = u
                q.append(v)

    f0 = [Fraction(1)] * n
    f1 = [Fraction(0)] * n
    m0 = [0] * n
    m1 = [-10**9] * n
    for u in reversed(order):
        children = [v for v in adj[u] if v != parent[u]]
        prod_tot = Fraction(1)
        sum_m = 0
        for v in children:
            prod_tot *= f0[v] + f1[v]
            sum_m += max(m0[v], m1[v])
        f0[u] = prod_tot
        m0[u] = sum_m
        s1 = Fraction(0)
        best_m1 = -10**9
        for v in children:
            w = Fraction(1, deg[u] * deg[v])
            s1 += w * f0[v] * (prod_tot / (f0[v] + f1[v]))
            cand = 1 + m0[v] + (sum_m - max(m0[v], m1[v]))
            if cand > best_m1:
                best_m1 = cand
        f1[u] = s1
        m1[u] = best_m1
    return diam, max(m0[0], m1[0]), f0[0] + f1[0]


def formula_t1_d3(n):
    p = n // 2
    q = n - p
    return Fraction(4) - Fraction(2 * (n - 1), p * q)


def formula_t1_d4(n):
    if n == 4:
        return Fraction(5, 2)
    three_halves = Fraction(3, 2)
    if n % 2 == 1:
        q = (n - 1) // 2
        return Fraction(2) * (three_halves ** (q - 1))
    q = n // 2
    if q in (3, 4, 5):
        return Fraction(2 * q + 1, q) * (three_halves ** (q - 2))
    return Fraction(20 * q - 22, 9 * (q - 1)) * (three_halves ** (q - 2))


def formula_t2_nu2(n):
    if n == 4:
        return Fraction(5, 2)
    p = (n - 1) // 2
    q = (n - 1) - p
    return Fraction(4) - Fraction(n - 1, p * q)


def pi_rad2_partition(parts):
    m = len(parts)
    prod = Fraction(1)
    s_inv = Fraction(0)
    for s in parts:
        prod *= Fraction(2 * s - 1, s)
        s_inv += Fraction(1, 2 * s - 1)
    return prod * (Fraction(1) + s_inv / m)


def check_partitions_up_to_30():
    for n in range(5, 31):
        best_val = Fraction(0)
        winners = []

        def dfs(rem, max_s, cur):
            nonlocal best_val, winners
            if rem == 0:
                val = pi_rad2_partition(cur)
                if val > best_val:
                    best_val = val
                    winners = [tuple(cur)]
                elif val == best_val:
                    winners.append(tuple(cur))
                return
            for s in range(min(rem, max_s), 0, -1):
                cur.append(s)
                dfs(rem - s, s, cur)
                cur.pop()

        dfs(n - 1, n - 1, [])
        expected = formula_t1_d4(n)
        if best_val != expected or len(winners) != 1:
            raise AssertionError(f"Partition check failed at n={n}: got {best_val} {winners}, expected {expected}")
        if n % 2 == 1:
            exp_part = (2,) * ((n - 1) // 2)
        elif n in (6, 8, 10):
            exp_part = (2,) * (n // 2 - 1) + (1,)
        else:
            exp_part = (3,) + (2,) * (n // 2 - 2)
        if winners[0] != exp_part:
            raise AssertionError(f"Unexpected winning partition at n={n}: {winners[0]} != {exp_part}")


def main():
    memo = {}
    expected_counts = {4: 2, 5: 3, 6: 6, 7: 11, 8: 23, 9: 47, 10: 106, 11: 235, 12: 551, 13: 1301, 14: 3159}
    total_trees = 0

    for n in range(4, 15):
        trees = gen_unlabeled_trees(n, memo)
        if len(trees) != expected_counts[n]:
            raise AssertionError(f"Tree count mismatch at n={n}: {len(trees)} != {expected_counts[n]}")
        total_trees += len(trees)

        stats = []
        for ed in trees:
            diam, nu, pi_dp = tree_dp_stats(n, ed)
            if n <= 8:
                pi_perm = laplacian_ratio_permanent(n, ed)
                if pi_perm != pi_dp:
                    raise AssertionError(f"Permanent vs DP mismatch at n={n}: {pi_perm} != {pi_dp}")
            stats.append((diam, nu, pi_dp))

        # Check T_1(n, 2) and T_2(n, 1)
        d2 = [p for d, _, p in stats if d <= 2]
        nu1 = [p for _, nu, p in stats if nu <= 1]
        if max(d2) != Fraction(2) or d2.count(Fraction(2)) != 1:
            raise AssertionError(f"T_1({n}, 2) failed")
        if max(nu1) != Fraction(2) or nu1.count(Fraction(2)) != 1:
            raise AssertionError(f"T_2({n}, 1) failed")

        # Check T_1(n, 3)
        d3 = [p for d, _, p in stats if d <= 3]
        exp_d3 = formula_t1_d3(n)
        if max(d3) != exp_d3 or d3.count(exp_d3) != 1:
            raise AssertionError(f"T_1({n}, 3) failed: max={max(d3)}, exp={exp_d3}")

        # Check T_1(n, 4)
        d4 = [p for d, _, p in stats if d <= 4]
        exp_d4 = formula_t1_d4(n)
        if max(d4) != exp_d4 or d4.count(exp_d4) != 1:
            raise AssertionError(f"T_1({n}, 4) failed at n={n}: max={max(d4)}, exp={exp_d4}")

        # Check T_2(n, 2)
        nu2 = [p for _, nu, p in stats if nu <= 2]
        exp_nu2 = formula_t2_nu2(n)
        if max(nu2) != exp_nu2 or nu2.count(exp_nu2) != 1:
            raise AssertionError(f"T_2({n}, 2) failed at n={n}: max={max(nu2)}, exp={exp_nu2}")

    # Explicit check of the n = 12 phase transition in T_1(n, 4)
    val_3_2s = pi_rad2_partition((3, 2, 2, 2, 2))
    val_2s_1 = pi_rad2_partition((2, 2, 2, 2, 2, 1))
    if val_3_2s != Fraction(441, 40) or val_2s_1 != Fraction(351, 32) or not (val_3_2s > val_2s_1):
        raise AssertionError("Phase transition check at n=12 failed")

    check_partitions_up_to_30()
    print(f"PASS: verified {total_trees} non-isomorphic trees (n=4..14) and all radius-<=2 partitions (n=5..30).")
    print(f"n=12 T_1(12,4) phase transition: pi(3,2,2,2,2) = {val_3_2s} > pi(2,2,2,2,2,1) = {val_2s_1}.")


if __name__ == "__main__":
    main()
