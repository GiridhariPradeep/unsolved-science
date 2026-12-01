"""Exact verifier for FORM-20418 (Sahbi, RAIRO-Oper. Res. 55 (2021) 2385-2394, Section 6 Open Problem 3):

Theorem (Complete Characterization of Quorum Coloring Number 1 for Complete Multipartite Graphs):
Let G = K(n_1, n_2, n_l) (l >= 2, n_i >= 1) be a complete multipartite graph, and let
o(G) = |{i : n_i is odd}| be the number of odd-sized parts. Then:
    psi_q(G) = 1   if and only if   o(G) is odd and o(G) >= 3.

Verifies:
1. Raw vertex-level brute-force (all 2^n bipartitions) on EVERY complete multipartite graph
   of order n from 2 to 12.
2. Exact DP quorum-2-coloring check on EVERY complete multipartite graph of order n from 2 to 20
   (all 2,693 multi-part partitions).
3. Explicit constructive quorum 2-coloring verification at the raw graph vertex/edge level
   for every instance with o(G) even or o(G) = 1.
"""


def build_complete_multipartite(parts):
    """Build adjacency list of K_{parts}."""
    n = sum(parts)
    part_of = []
    for idx, sz in enumerate(parts):
        part_of.extend([idx] * sz)
    adj = [[] for _ in range(n)]
    for u in range(n):
        pu = part_of[u]
        for v in range(u + 1, n):
            if part_of[v] != pu:
                adj[u].append(v)
                adj[v].append(u)
    return adj


def is_valid_quorum_2_coloring_raw(adj, in_A):
    """Check raw definition: for every v, |N[v] cap C(v)| >= |N[v] setminus C(v)|, i.e., d_{C(v)}(v) + 1 >= d_{other}(v)."""
    n = len(adj)
    cnt_A = sum(in_A)
    if cnt_A == 0 or cnt_A == n:
        return False
    for v in range(n):
        cv = in_A[v]
        same = 0
        diff = 0
        for u in adj[v]:
            if in_A[u] == cv:
                same += 1
            else:
                diff += 1
        if same + 1 < diff:
            return False
    return True


def brute_has_quorum_2_coloring(parts):
    """Exhaustive 2^(n-1) raw vertex-level check."""
    adj = build_complete_multipartite(parts)
    n = len(adj)
    # Fix vertex 0 in A by symmetry
    for mask in range(1, (1 << (n - 1)) - 1):
        in_A = [True] + [bool((mask >> i) & 1) for i in range(n - 1)]
        if is_valid_quorum_2_coloring_raw(adj, in_A):
            return True
    # Also check mask = 0 (only vertex 0 in A)
    in_A = [True] + [False] * (n - 1)
    if is_valid_quorum_2_coloring_raw(adj, in_A):
        return True
    return False


def dp_has_quorum_2_coloring(parts):
    """Exact O(l * n^2) DP check of existence of a quorum 2-coloring (A, B)."""
    n = sum(parts)
    if n <= 1:
        return False
    for a in range(1, n // 2 + 1):
        b = n - a
        dp = {0}
        for ni in parts:
            req = (n - ni) // 2
            valid = []
            if b - ni >= req:
                valid.append(0)
            if a - ni >= req:
                valid.append(ni)
            lo = max(1, ni - (b - req))
            hi = min(ni - 1, a - req)
            if lo <= hi:
                valid.extend(range(lo, hi + 1))
            if not valid:
                dp = set()
                break
            ndp = set()
            for s in dp:
                for v in valid:
                    if s + v <= a:
                        ndp.add(s + v)
            dp = ndp
            if not dp:
                break
        if a in dp:
            return True
    return False


def construct_quorum_2_coloring(parts):
    """Explicit constructive witness when o(G) is even or o(G) = 1."""
    odd_indices = [i for i, p in enumerate(parts) if p % 2 == 1]
    o = len(odd_indices)
    assert o % 2 == 0 or o == 1
    in_A = []
    odd_seen = 0
    for i, ni in enumerate(parts):
        if ni % 2 == 0:
            ai = ni // 2
        else:
            if o == 1:
                ai = ni // 2
            else:
                ai = (ni // 2) if (odd_seen < o // 2) else (ni // 2 + 1)
                odd_seen += 1
        in_A.extend([True] * ai + [False] * (ni - ai))
    return in_A


def partitions(n, max_part=None):
    if max_part is None:
        max_part = n
    if n == 0:
        yield ()
        return
    for p in range(min(n, max_part), 0, -1):
        for rest in partitions(n - p, p):
            yield (p,) + rest


def verify_all():
    brute_count = 0
    dp_count = 0
    psi1_count = 0
    psi2_count = 0

    for n in range(2, 21):
        for parts in partitions(n):
            if len(parts) < 2:
                continue
            o = sum(1 for p in parts if p % 2 == 1)
            pred_psi1 = (o % 2 == 1 and o >= 3)

            dp_has_2 = dp_has_quorum_2_coloring(parts)
            assert (not dp_has_2) == pred_psi1, f"DP mismatch on {parts}: dp_has_2={dp_has_2}, pred_psi1={pred_psi1}"
            dp_count += 1

            if pred_psi1:
                psi1_count += 1
            else:
                psi2_count += 1
                adj = build_complete_multipartite(parts)
                witness = construct_quorum_2_coloring(parts)
                assert is_valid_quorum_2_coloring_raw(adj, witness), f"Constructive witness failed on {parts}"

            if n <= 12:
                brute_has_2 = brute_has_quorum_2_coloring(parts)
                assert brute_has_2 == dp_has_2, f"Brute mismatch on {parts}"
                brute_count += 1

    print(
        f"PASS: verified exact iff characterization across all {dp_count} complete multipartite graphs "
        f"(n from 2 to 20: {psi1_count} with psi_q=1, {psi2_count} with psi_q>=2 and raw witnesses; "
        f"{brute_count} cross-checked by exhaustive 2^n brute force for n from 2 to 12)"
    )


if __name__ == "__main__":
    verify_all()
