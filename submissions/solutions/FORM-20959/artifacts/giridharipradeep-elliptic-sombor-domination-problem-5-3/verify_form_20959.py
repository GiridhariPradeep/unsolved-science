"""Verification for FORM-20959: Sekar et al. (Ars Combinatoria 167, 2026) Open Problem 5.3.

Verifies for both the standard Gutman-Furtula-Oz elliptic Sombor index
  ESO(G) = sum_{uv in E(G)} (d_u + d_v) * sqrt(d_u^2 + d_v^2)
and the variant printed in Section 5 of Sekar et al. (2026)
  ESO_prt(G) = sum_{uv in E(G)} (d_u^2 + d_v^2)^(3/2):

1. Exhaustive verification over all 5,444 non-isomorphic trees on 4 <= n <= 14 vertices:
   - Sharp upper bound for fixed independence number beta = alpha(T): uniquely attained
     by S_{n, beta} (star K_{1, beta} with n - beta - 1 pendant edges attached to distinct leaves).
   - Sharp upper bound for fixed domination number Upsilon (Open Problem 5.3, all 1 <= Upsilon <= floor(n/2)):
     uniquely attained by T_{n, Upsilon} = S_{n, n - Upsilon}.
   - Sharp lower bound for Open Problem 5.3 at Upsilon = 1 (S_n), Upsilon = 2 (P_4, P_5, and the
     balanced leaf-joined star pair D(floor((n-2)/2), ceil((n-2)/2)) for all n >= 6), and
     Upsilon = ceil(n/3) (path P_n).
2. Analytical induction-step and monotonicity inequalities verified across 4 <= n <= 200.
3. Exact witness showing that in Theorem 3.2 of Sekar et al. (2026) for EU(T), the claimed
   equality family T_{n, Upsilon} is empty whenever n > 4*Upsilon (e.g. n = 9, Upsilon = 2,
   where min EU(T) = 34.0733326... > g(9, 2) = 31.6742371...).
"""

from collections import deque
import math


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


def tree_dom_and_indep(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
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

    inf = 10**9
    dp0 = [0] * n
    dp1 = [0] * n
    dp2 = [0] * n
    inc = [0] * n
    exc = [0] * n
    for u in reversed(order):
        ch = [v for v in adj[u] if v != parent[u]]
        dp0[u] = 1 + sum(min(dp0[v], dp1[v], dp2[v]) for v in ch)
        dp2[u] = sum(min(dp0[v], dp1[v]) for v in ch)
        if not ch:
            dp1[u] = inf
        else:
            base = sum(min(dp0[v], dp1[v]) for v in ch)
            extra = min(max(0, dp0[v] - dp1[v]) for v in ch)
            dp1[u] = base + extra
        inc[u] = 1 + sum(exc[v] for v in ch)
        exc[u] = sum(max(inc[v], exc[v]) for v in ch)
    return min(dp0[0], dp1[0]), max(inc[0], exc[0])


def f_std(x, y):
    return (x + y) * math.hypot(x, y)


def f_prt(x, y):
    return (x * x + y * y) ** 1.5


def upper_indep_formula(f, n, beta):
    return (2 * beta - n + 1) * f(beta, 1) + (n - beta - 1) * (f(beta, 2) + f(2, 1))


def min_dom2_formula(f, n):
    if n == 4:
        return 2 * f(2, 1) + f(2, 2)
    if n == 5:
        return 2 * f(2, 1) + 2 * f(2, 2)
    a = (n - 2) // 2
    b = (n - 2) - a
    return (a - 1) * f(a, 1) + f(a, 2) + f(2, 2) + f(b, 2) + (b - 1) * f(b, 1)


def path_formula(f, n):
    if n == 2:
        return f(1, 1)
    return 2 * f(2, 1) + (n - 3) * f(2, 2)


def main():
    memo = {}
    total_trees = 0

    for n in range(4, 15):
        trees = gen_unlabeled_trees(n, memo)
        total_trees += len(trees)
        by_dom = {}
        by_ind = {}

        for ed in trees:
            deg = [0] * n
            for u, v in ed:
                deg[u] += 1
                deg[v] += 1
            gm, al = tree_dom_and_indep(n, ed)
            vs = sum(f_std(deg[u], deg[v]) for u, v in ed)
            vp = sum(f_prt(deg[u], deg[v]) for u, v in ed)
            by_dom.setdefault(gm, []).append((vs, vp, max(deg), ed))
            by_ind.setdefault(al, []).append((vs, vp, max(deg), ed))

        # Check sharp upper bound for every feasible independence number beta
        for beta, arr in by_ind.items():
            exp_s = upper_indep_formula(f_std, n, beta)
            exp_p = upper_indep_formula(f_prt, n, beta)
            mx_s = max(x[0] for x in arr)
            mx_p = max(x[1] for x in arr)
            win_s = [x for x in arr if abs(x[0] - exp_s) < 1e-7]
            win_p = [x for x in arr if abs(x[1] - exp_p) < 1e-7]
            if abs(mx_s - exp_s) > 1e-7 or len(win_s) != 1 or win_s[0][2] != beta:
                raise AssertionError(f"Indep std max fail n={n} beta={beta}")
            if abs(mx_p - exp_p) > 1e-7 or len(win_p) != 1 or win_p[0][2] != beta:
                raise AssertionError(f"Indep prt max fail n={n} beta={beta}")

        # Check Open Problem 5.3 sharp upper bound for every domination number Upsilon
        for gm, arr in by_dom.items():
            exp_s = upper_indep_formula(f_std, n, n - gm)
            exp_p = upper_indep_formula(f_prt, n, n - gm)
            mx_s = max(x[0] for x in arr)
            mx_p = max(x[1] for x in arr)
            win_s = [x for x in arr if abs(x[0] - exp_s) < 1e-7]
            win_p = [x for x in arr if abs(x[1] - exp_p) < 1e-7]
            if abs(mx_s - exp_s) > 1e-7 or len(win_s) != 1 or win_s[0][2] != n - gm:
                raise AssertionError(f"Dom std max fail n={n} gm={gm}")
            if abs(mx_p - exp_p) > 1e-7 or len(win_p) != 1 or win_p[0][2] != n - gm:
                raise AssertionError(f"Dom prt max fail n={n} gm={gm}")

        # Check Open Problem 5.3 sharp lower bound at Upsilon = 2
        arr2 = by_dom[2]
        exp_min2_s = min_dom2_formula(f_std, n)
        exp_min2_p = min_dom2_formula(f_prt, n)
        if abs(min(x[0] for x in arr2) - exp_min2_s) > 1e-7 or sum(1 for x in arr2 if abs(x[0] - exp_min2_s) < 1e-7) != 1:
            raise AssertionError(f"Dom=2 std min fail n={n}")
        if abs(min(x[1] for x in arr2) - exp_min2_p) > 1e-7 or sum(1 for x in arr2 if abs(x[1] - exp_min2_p) < 1e-7) != 1:
            raise AssertionError(f"Dom=2 prt min fail n={n}")

        # Check Open Problem 5.3 sharp lower bound at Upsilon = ceil(n/3) (path P_n)
        gm_path = (n + 2) // 3
        arr_p = by_dom[gm_path]
        if abs(min(x[0] for x in arr_p) - path_formula(f_std, n)) > 1e-7:
            raise AssertionError(f"Path std min fail n={n}")
        if abs(min(x[1] for x in arr_p) - path_formula(f_prt, n)) > 1e-7:
            raise AssertionError(f"Path prt min fail n={n}")

    # Verify analytical induction step inequalities up to n = 200
    for n in range(4, 201):
        for beta in range((n + 1) // 2, n):
            rhs_s = upper_indep_formula(f_std, n, beta) - upper_indep_formula(f_std, n - 1, beta - 1)
            for d in range(2, beta):
                lhs_s = f_std(d, 1) + (d - 1) * (f_std(d, 1) - f_std(d - 1, 1)) + (n - 1 - d)
                if lhs_s >= rhs_s - 1e-8:
                    raise AssertionError(f"Analytical std step failed at n={n}, beta={beta}, d={d}")
            if beta >= 3:
                rhs_p = upper_indep_formula(f_prt, n, beta) - upper_indep_formula(f_prt, n - 1, beta - 1)
                for d in range(2, beta):
                    gd1 = f_prt(d, 1) - f_prt(d - 1, 1)
                    gdb = f_prt(d, beta - 1) - f_prt(d - 1, beta - 1)
                    cap = min(float(d - 1), (n - 1 - d) / float(beta - 2))
                    lhs_p = f_prt(d, 1) + (d - 1) * gd1 + cap * (gdb - gd1)
                    if lhs_p >= rhs_p - 1e-8:
                        raise AssertionError(f"Analytical prt step failed at n={n}, beta={beta}, d={d}")

    # Verify Theorem 3.2 emptiness witness for EU(T) at (n = 9, Upsilon = 2)
    trees9 = gen_unlabeled_trees(9, memo)
    g_9_2 = (
        (3 * math.sqrt(19) + math.sqrt(7) - 6 * math.sqrt(3)) * 9
        + (24 * math.sqrt(3) - 9 * math.sqrt(19) - 3 * math.sqrt(7)) * 2
        + 2 * math.sqrt(7) - 6 * math.sqrt(3)
    )
    min_eu_9_2 = min(
        sum(math.sqrt(deg[u] ** 2 + deg[v] ** 2 + deg[u] * deg[v]) for u, v in ed)
        for ed in trees9
        if tree_dom_and_indep(9, ed)[0] == 2
        for deg in [[sum(1 for a, b in ed if a == i or b == i) for i in range(9)]]
    )
    if not (min_eu_9_2 > g_9_2 + 2.39):
        raise AssertionError("Expected EU(T) strict gap at (n=9, Upsilon=2)")

    print(f"PASS: verified Open Problem 5.3 across {total_trees} trees (n=4..14) and analytical bounds (n=4..200).")
    print(f"Bonus EU(T) Theorem 3.2 gap at (n=9, Upsilon=2): min EU = {min_eu_9_2:.6f} > g(9,2) = {g_9_2:.6f}.")


if __name__ == "__main__":
    main()
