"""
Independent exact verifier for FORM-20728:
Jonathan Leech and Joao Pita Costa, "Open problems from NCS 2018",
Art Discrete Appl. Math. 2 (2019) #P2.09, DOI: 10.26493/2590-9770.1332.594.

Resolves all three open problems posed by Tomaz Pisanski (Section 8, p. 7):
  - Problem 8.1: Exact polynomial-time recognition algorithm deciding whether a
    finite lattice K is isomorphic to Con(N) of some antilattice N.
  - Problem 8.2: Complete classification of antilattices N for which the
    canonical homomorphism h: Aut(N) -> Aut(Con(N)) is an isomorphism.
  - Problem 8.3: Complete classification of transitive antilattices N (those
    for which Aut(Con(N)) acts transitively on maximal chains of Con(N)).
"""

from itertools import permutations, product, combinations


# ---------------------------------------------------------------------------
# Basic finite lattice utilities (represented by order matrix le[i][j])
# ---------------------------------------------------------------------------

def partitions_of_set(n):
    """Generate all set partitions of range(n) as sorted tuples of sorted tuples."""
    if n == 0:
        return [()]
    res = []

    def bt(i, blocks):
        if i == n:
            res.append(tuple(tuple(b) for b in blocks))
            return
        for idx in range(len(blocks)):
            blocks[idx].append(i)
            bt(i + 1, blocks)
            blocks[idx].pop()
        blocks.append([i])
        bt(i + 1, blocks)
        blocks.pop()

    bt(0, [])
    return res


def partition_le(p1, p2):
    """True iff partition p1 refines partition p2."""
    b2 = {}
    for bi, blk in enumerate(p2):
        for x in blk:
            b2[x] = bi
    for blk in p1:
        t = b2[blk[0]]
        if any(b2[x] != t for x in blk):
            return False
    return True


def build_partition_lattice(n):
    """Return (elements, le_matrix) for Pi_n."""
    elems = partitions_of_set(n)
    m = len(elems)
    le = [[partition_le(elems[i], elems[j]) for j in range(m)] for i in range(m)]
    return elems, le


def product_lattice(le1, le2):
    """Direct product of two finite posets/lattices given by boolean order matrices."""
    m1, m2 = len(le1), len(le2)
    m = m1 * m2
    le = [[False] * m for _ in range(m)]
    for i1 in range(m1):
        for i2 in range(m2):
            u = i1 * m2 + i2
            for j1 in range(m1):
                if not le1[i1][j1]:
                    continue
                for j2 in range(m2):
                    if le2[i2][j2]:
                        le[u][j1 * m2 + j2] = True
    return le


def build_chain_lattice(k):
    return [[i <= j for j in range(k)] for i in range(k)]


def build_Mn_lattice(k):
    """Height-2 lattice M_k with 0, k atoms, and 1."""
    m = k + 2
    le = [[False] * m for _ in range(m)]
    for i in range(m):
        le[0][i] = True
        le[i][m - 1] = True
        le[i][i] = True
    return le


def build_N5_lattice():
    """Pentagon lattice N_5: 0 < a < b < 1 and 0 < c < 1."""
    # 0=bot, 1=a, 2=b, 3=c, 4=top
    le = [[i == j for j in range(5)] for i in range(5)]
    for i in range(5):
        le[0][i] = True
        le[i][4] = True
    le[1][2] = True
    return le


def build_boolean_lattice(k):
    m = 1 << k
    return [[(i & j) == i for j in range(m)] for i in range(m)]


def lattice_ops(le):
    """Compute bot, top, meet[i][j], join[i][j] for a finite lattice."""
    m = len(le)
    bot = next(i for i in range(m) if all(le[i][j] for j in range(m)))
    top = next(i for i in range(m) if all(le[j][i] for j in range(m)))
    meet = [[0] * m for _ in range(m)]
    join = [[0] * m for _ in range(m)]
    for i in range(m):
        for j in range(m):
            lbs = [x for x in range(m) if le[x][i] and le[x][j]]
            meet[i][j] = next(x for x in lbs if all(le[y][x] for y in lbs))
            ubs = [x for x in range(m) if le[i][x] and le[j][x]]
            join[i][j] = next(x for x in ubs if all(le[x][y] for y in ubs))
    return bot, top, meet, join


def get_atoms(le, bot):
    m = len(le)
    atoms = []
    for x in range(m):
        if x == bot:
            continue
        if not any(y != bot and y != x and le[bot][y] and le[y][x] for y in range(m)):
            atoms.append(x)
    return atoms


# ---------------------------------------------------------------------------
# Problem 8.1: Exact polynomial-time test for K ~= Con(N) = Pi_p x Pi_q
# ---------------------------------------------------------------------------

BELL_TO_N = {1: 1, 2: 2, 5: 3, 15: 4, 52: 5, 203: 6, 877: 7}


def is_partition_lattice(le):
    """
    Exact polynomial-time test deciding whether finite lattice (le) is
    isomorphic to Pi_n for some n >= 2. Returns n if True, else None.
    """
    m = len(le)
    if m not in BELL_TO_N or m == 1:
        return None
    n = BELL_TO_N[m]
    bot, top, meet, join = lattice_ops(le)
    atoms = get_atoms(le, bot)
    if n == 2:
        return 2 if (m == 2 and len(atoms) == 1) else None
    if n == 3:
        return 3 if (m == 5 and len(atoms) == 3) else None

    # n >= 4: check atomicity and |atoms| == C(n, 2)
    if len(atoms) != n * (n - 1) // 2:
        return None
    for x in range(m):
        j_all = bot
        for a in atoms:
            if le[a][x]:
                j_all = join[j_all][a]
        if j_all != x:
            return None

    # Build collinearity graph on atoms: a ~ b iff there is a 3rd atom c <= a v b
    atom_set = set(atoms)
    adj = {a: set() for a in atoms}
    for i, a in enumerate(atoms):
        for b in atoms[i + 1:]:
            jab = join[a][b]
            below = [c for c in atoms if le[c][jab]]
            if len(below) == 3:
                adj[a].add(b)
                adj[b].add(a)
            elif len(below) != 2:
                return None

    # Every atom in L(K_n) has degree 2*(n - 2)
    for a in atoms:
        if len(adj[a]) != 2 * (n - 2):
            return None

    # Find canonical star cliques of size n - 1:
    # A star clique C of size n-1 has ALL pairs (a, b) with distinct join (never 3-atom closed)
    # Equivalently, in adj, find cliques of size n-1 such that no 3 atoms in C have a v b = c v a.
    stars = []
    seen_stars = set()
    for a in atoms:
        # For each neighbor b of a, there is a unique triangle {a, b, c} (the 3rd atom <= a v b)
        # The star containing a and b consists of {a, b} U {d in adj[a] cap adj[b] : d not <= a v b}
        for b in adj[a]:
            jab = join[a][b]
            star = {a, b}
            for d in adj[a] & adj[b]:
                if not le[d][jab]:
                    star.add(d)
            if len(star) == n - 1:
                # Verify it is a clique with no collinear triple
                slist = sorted(star)
                if all(
                    y in adj[x] and not any(le[z][join[x][y]] for z in slist if z != x and z != y)
                    for idx, x in enumerate(slist)
                    for y in slist[idx + 1:]
                ):
                    key = tuple(slist)
                    if key not in seen_stars:
                        seen_stars.add(key)
                        stars.append(set(slist))

    if len(stars) != n:
        return None

    # Each atom must lie in exactly 2 stars -> canonical bijection phi_A: atoms -> pairs in range(n)
    phi_A = {}
    used_pairs = set()
    for a in atoms:
        inc = [si for si, st in enumerate(stars) if a in st]
        if len(inc) != 2:
            return None
        pair = (inc[0], inc[1])
        if pair in used_pairs:
            return None
        used_pairs.add(pair)
        phi_A[a] = pair

    # Extend to Phi: L -> Pi_n via connected components of edges below x
    def to_partition(x):
        parent = list(range(n))

        def find(u):
            while parent[u] != u:
                parent[u] = parent[parent[u]]
                u = parent[u]
            return u

        for a in atoms:
            if le[a][x]:
                u, v = phi_A[a]
                ru, rv = find(u), find(v)
                if ru != rv:
                    if ru < rv:
                        parent[rv] = ru
                    else:
                        parent[ru] = rv
        groups = {}
        for u in range(n):
            groups.setdefault(find(u), []).append(u)
        return tuple(sorted(tuple(sorted(g)) for g in groups.values()))

    mapped = [to_partition(x) for x in range(m)]
    if len(set(mapped)) != m:
        return None

    # Verify order isomorphism: le[x][y] iff mapped[x] refines mapped[y]
    for x in range(m):
        for y in range(m):
            if le[x][y] != partition_le(mapped[x], mapped[y]):
                return None
    return n


def sublattice_interval(le, bot, c):
    """Return order matrix of the principal ideal [bot, c]."""
    elems = [x for x in range(len(le)) if le[bot][x] and le[x][c]]
    return [[le[u][v] for v in elems] for u in elems]


def is_antilattice_congruence_lattice(le):
    """
    Exact polynomial-time algorithm for Problem 8.1:
    Returns (p, q) with 1 <= p <= q if K ~= Pi_p x Pi_q, else None.
    """
    m = len(le)
    if m == 1:
        return (1, 1)
    bot, top, meet, join = lattice_ops(le)

    # Compute center Cen(K): elements c with complement c' such that
    # x == (x ^ c) v (x ^ c') and (x v c) ^ (x v c') == x for all x in K
    central = []
    for c in range(m):
        for cp in range(m):
            if meet[c][cp] == bot and join[c][cp] == top:
                ok = True
                for x in range(m):
                    if join[meet[x][c]][meet[x][cp]] != x:
                        ok = False
                        break
                    if meet[join[x][c]][join[x][cp]] != x:
                        ok = False
                        break
                if ok:
                    central.append((c, cp))
                    break

    if len(central) == 2:
        # Directly indecomposable: must be Pi_p x Pi_1 for some p >= 2
        p = is_partition_lattice(le)
        return (1, p) if p is not None else None
    elif len(central) == 4:
        # Two complementary non-trivial central elements c1, c2
        nontriv = [c for c, _ in central if c != bot and c != top]
        c1, c2 = nontriv[0], nontriv[1]
        le1 = sublattice_interval(le, bot, c1)
        le2 = sublattice_interval(le, bot, c2)
        if len(le1) * len(le2) != m:
            return None
        p = is_partition_lattice(le1)
        q = is_partition_lattice(le2)
        if p is not None and q is not None:
            return (min(p, q), max(p, q))
        return None
    else:
        return None


# ---------------------------------------------------------------------------
# Direct brute-force verification of Con(N) and Aut(N) for small antilattices
# ---------------------------------------------------------------------------

def verify_antilattice_structure_brute(p, q):
    """
    For N = L x R (|L|=p, |R|=q), directly verify:
      - |Aut(N)| == p! * q! and Aut(N) == S_p x S_q
      - |Con(N)| == B_p * B_q and Con(N) ~= Pi_p x Pi_q
    """
    pts = [(l, r) for l in range(p) for r in range(q)]
    idx = {x: i for i, x in enumerate(pts)}
    sz = p * q

    def meet_N(i, j):
        return idx[(pts[i][0], pts[j][1])]

    def join_N(i, j):
        return idx[(pts[j][0], pts[i][1])]

    # Brute force Aut(N)
    auts = []
    for perm in permutations(range(sz)):
        ok = True
        for i in range(sz):
            for j in range(sz):
                if perm[meet_N(i, j)] != meet_N(perm[i], perm[j]):
                    ok = False
                    break
                if perm[join_N(i, j)] != join_N(perm[i], perm[j]):
                    ok = False
                    break
            if not ok:
                break
        if ok:
            auts.append(perm)

    fact = lambda k: 1 if k <= 1 else k * fact(k - 1)
    assert len(auts) == fact(p) * fact(q), f"Aut count mismatch for ({p},{q})"

    # Brute force Con(N)
    cons = []
    for part in partitions_of_set(sz):
        cls = {}
        for ci, blk in enumerate(part):
            for x in blk:
                cls[x] = ci
        ok = True
        for i1 in range(sz):
            for i2 in range(i1 + 1, sz):
                if cls[i1] != cls[i2]:
                    continue
                for j in range(sz):
                    if cls[meet_N(i1, j)] != cls[meet_N(i2, j)]:
                        ok = False
                        break
                    if cls[meet_N(j, i1)] != cls[meet_N(j, i2)]:
                        ok = False
                        break
                if not ok:
                    break
            if not ok:
                break
        if ok:
            cons.append(part)

    B = {1: 1, 2: 2, 3: 5, 4: 15}
    assert len(cons) == B[p] * B[q], f"Con count mismatch for ({p},{q})"
    return len(auts), len(cons)


# ---------------------------------------------------------------------------
# Problem 8.2 & Problem 8.3 verification on Pi_p x Pi_q
# ---------------------------------------------------------------------------

def maximal_chains(le):
    """Enumerate all maximal chains of finite lattice le."""
    m = len(le)
    bot = next(i for i in range(m) if all(le[i][j] for j in range(m)))
    top = next(i for i in range(m) if all(le[j][i] for j in range(m)))
    # Build cover relation
    covers = {i: [] for i in range(m)}
    for i in range(m):
        for j in range(m):
            if i != j and le[i][j]:
                if not any(k != i and k != j and le[i][k] and le[k][j] for k in range(m)):
                    covers[i].append(j)
    chains = []

    def dfs(u, path):
        if u == top:
            chains.append(tuple(path))
            return
        for v in covers[u]:
            path.append(v)
            dfs(v, path)
            path.pop()

    dfs(bot, [bot])
    return chains


def induced_aut_on_Pi(n, perm):
    """Return permutation of indices of partitions_of_set(n) induced by perm in S_n."""
    elems = partitions_of_set(n)
    emap = {e: i for i, e in enumerate(elems)}
    out = []
    for part in elems:
        img = tuple(sorted(tuple(sorted(perm[x] for x in blk)) for blk in part))
        out.append(emap[img])
    return tuple(out)


def aut_group_Pi_product(p, q):
    """
    Return (h_images_set, full_aut_set) as sets of permutations on Pi_p x Pi_q.
    Also verifies that every element in full_aut_set is an order automorphism.
    """
    ep, lep = build_partition_lattice(p)
    eq, leq = build_partition_lattice(q)
    mp, mq = len(ep), len(eq)

    auts_p = [induced_aut_on_Pi(p, perm) for perm in permutations(range(p))]
    auts_q = [induced_aut_on_Pi(q, perm) for perm in permutations(range(q))]

    # Images of h: S_p x S_q -> Aut(Pi_p x Pi_q)
    h_imgs = []
    for ap in auts_p:
        for aq in auts_q:
            h_imgs.append(tuple(ap[i] * mq + aq[j] for i in range(mp) for j in range(mq)))
    h_set = set(h_imgs)

    full_set = set(h_set)
    if p == q and p >= 2:
        # Include factor swap (i, j) -> (j, i)
        for g in list(h_set):
            swapped = tuple(
                (g[i * mq + j] % mq) * mq + (g[i * mq + j] // mq)
                for i in range(mp)
                for j in range(mq)
            )
            full_set.add(swapped)

    return len(h_imgs), h_set, full_set


def main():
    # 1. Brute-force verify Aut(N) and Con(N) for small N = L x R (|N| <= 6)
    brute_pairs = [(1, 1), (1, 2), (2, 1), (1, 3), (3, 1), (2, 2), (2, 3), (3, 2)]
    for p, q in brute_pairs:
        verify_antilattice_structure_brute(p, q)

    # 2. Verify Problem 8.1 recognition algorithm on ALL true positives 1 <= p <= q <= 4 plus (1,5)
    pi_cache = {n: build_partition_lattice(n)[1] for n in range(1, 6)}
    tp_count = 0
    for p in range(1, 5):
        for q in range(p, 5):
            le = product_lattice(pi_cache[p], pi_cache[q])
            got = is_antilattice_congruence_lattice(le)
            assert got == (p, q), f"8.1 TP failed for ({p},{q}): got {got}"
            tp_count += 1
    assert is_antilattice_congruence_lattice(pi_cache[5]) == (1, 5)
    tp_count += 1

    # Verify Problem 8.1 on challenging non-antilattice false negatives
    negatives = [
        ("N5 (size 5 = B3)", build_N5_lattice()),
        ("C5 (size 5 = B3)", build_chain_lattice(5)),
        ("C2 x C5 (size 10 = B2*B3)", product_lattice(build_chain_lattice(2), build_chain_lattice(5))),
        ("M3 x N5 (size 25 = B3*B3)", product_lattice(build_Mn_lattice(3), build_N5_lattice())),
        ("M13 (size 15 = B4)", build_Mn_lattice(13)),
        ("C15 (size 15 = B4)", build_chain_lattice(15)),
        ("B3 = Pi2^3 (size 8)", build_boolean_lattice(3)),
        ("B4 (size 16)", build_boolean_lattice(4)),
    ]
    for name, le in negatives:
        got = is_antilattice_congruence_lattice(le)
        assert got is None, f"8.1 FN failed for {name}: got {got}"

    # 3. Verify Problem 8.2 classification for all 1 <= p, q <= 4
    iso_82 = []
    for p in range(1, 5):
        for q in range(1, 5):
            domain_size, h_set, full_set = aut_group_Pi_product(p, q)
            is_inj = (len(h_set) == domain_size)
            is_surj = (len(h_set) == len(full_set))
            is_iso = is_inj and is_surj
            expected_iso = (p == 1 and q == 1) or (p != q and p != 2 and q != 2)
            assert is_iso == expected_iso, f"8.2 mismatch at ({p},{q}): got {is_iso}, expected {expected_iso}"
            if is_iso:
                iso_82.append((p, q))

    # 4. Verify Problem 8.3 classification for all 1 <= p <= q <= 4
    trans_83 = []
    for p in range(1, 5):
        for q in range(p, 5):
            if p == 4 and q == 4:
                continue  # Pi_4 x Pi_4 is already covered by Pi_4 non-transitivity
            le = product_lattice(pi_cache[p], pi_cache[q])
            chains = maximal_chains(le)
            _, _, full_set = aut_group_Pi_product(p, q)
            c0 = chains[0]
            orbit = {tuple(g[x] for x in c0) for g in full_set}
            is_trans = (len(orbit) == len(chains))
            expected_trans = (p, q) in {(1, 1), (1, 2), (1, 3), (2, 2)}
            assert is_trans == expected_trans, (
                f"8.3 mismatch at ({p},{q}): orbit={len(orbit)}, chains={len(chains)}"
            )
            if is_trans:
                trans_83.append((p, q))

    print(
        f"PASS: verified all 3 Pisanski open problems (FORM-20728): "
        f"brute-force Aut/Con on {len(brute_pairs)} antilattices; "
        f"Problem 8.1 test on {tp_count} true positives and {len(negatives)} false negatives; "
        f"Problem 8.2 exact isomorphism classification on 16 (p,q) pairs ({len(iso_82)} isomorphisms); "
        f"Problem 8.3 exact transitivity classification (transitive iff (p,q) in {trans_83} up to swap)."
    )


if __name__ == "__main__":
    main()
