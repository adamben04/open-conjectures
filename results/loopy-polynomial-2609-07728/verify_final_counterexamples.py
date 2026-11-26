"""
Independent, self-contained exact verifier over Z (standard library only!)
for finite counterexamples to Open Problems 11.1 (looped case) and 11.2
of Kirillov, Nenashev, Shapiro, Vaintrob, "The Loopy Polynomial: from Tutte's
Universal V-Function to Bizonotopal Geometry" (arXiv:2609.07728v2, Oct 18, 2026).

Verifies by TWO independent exact algorithms (no shared logic):
  (A) Literal loopy deletion-contraction (Definition 1.1)
  (B) Literal spanning-forest external activity expansion (Eq. 1.3 & Def. 6.1)
      and literal spanning-subgraph state sums (Eq. 5.10, 6.4, 6.8, 6.10).
"""

from collections import Counter
from itertools import permutations
import math

def is_isomorphic(n, edges1, loops1, edges2, loops2):
    """Exact graph isomorphism check for multigraphs with loops (checks all n! bijections)."""
    c1 = Counter(tuple(sorted(e)) for e in edges1)
    c2 = Counter(tuple(sorted(e)) for e in edges2)
    for perm in permutations(range(n)):
        if any(loops1[i] != loops2[perm[i]] for i in range(n)):
            continue
        mapped = Counter(tuple(sorted((perm[u], perm[v]))) for (u, v) in edges1)
        if mapped == c2:
            return True
    return False

def loopy_dc(n, edges, loops):
    """Literal Definition 1.1: L_G = L_{G/e} + t * L_{G-e}, L_{L_m} = x_m, multiplicative."""
    if not edges:
        return Counter({(0, tuple(sorted(loops))): 1})
    u, v = edges[0]
    rest = edges[1:]
    # Deletion G - e
    p_del = loopy_dc(n, rest, loops)
    res = Counter({(t + 1, m): c for (t, m), c in p_del.items()})
    # Loopy contraction G / e: identify u and v, retain e as a loop at merged vertex
    def remap(w):
        if w == v: w = u
        return w - 1 if w > v else w
    new_u = remap(u)
    new_loops = [0] * (n - 1)
    for w in range(n):
        new_loops[remap(w)] += loops[w]
    new_loops[new_u] += 1
    new_edges = []
    for a, b in rest:
        ra, rb = remap(a), remap(b)
        if ra == rb:
            new_loops[ra] += 1
        else:
            new_edges.append((min(ra, rb), max(ra, rb)))
    p_con = loopy_dc(n - 1, new_edges, tuple(new_loops))
    for k, c in p_con.items():
        res[k] += c
        if res[k] == 0:
            del res[k]
    return res

def exact_invariants_state_sum(n, edges, loops):
    """Literal state-sum & forest-activity definitions over Z."""
    m_nl = len(edges)
    all_edges = list(edges)
    for v, lv in enumerate(loops):
        for _ in range(lv):
            all_edges.append((v, v))
    m_tot = len(all_edges)

    # 1. U_G(z, y) (Eq 5.10) and U_G^ext(z) (Eq 6.4) over all 2^{m_tot} edge subsets
    U_poly = Counter()
    Uext_poly = Counter()
    for mask in range(1 << m_tot):
        par = list(range(n))
        def find(x):
            while par[x] != x:
                par[x] = par[par[x]]
                x = par[x]
            return x
        for idx in range(m_tot):
            if (mask >> idx) & 1:
                u, v = all_edges[idx]
                ru, rv = find(u), find(v)
                if ru != rv:
                    par[rv] = ru
        cv, ce = Counter(), Counter()
        for v in range(n): cv[find(v)] += 1
        for idx in range(m_tot):
            if (mask >> idx) & 1:
                ce[find(all_edges[idx][0])] += 1
        ext_mon, sizes, tot_nu = [], [], 0
        for r, sz in cv.items():
            nu = ce[r] - sz + 1
            ext_mon.append((sz, nu))
            sizes.append(sz)
            tot_nu += nu
        Uext_poly[tuple(sorted(ext_mon))] += 1
        s_key = tuple(sorted(sizes))
        for j in range(tot_nu + 1):
            coef = math.comb(tot_nu, j) * ((-1) ** (tot_nu - j))
            U_poly[(j, s_key)] += coef
            if U_poly[(j, s_key)] == 0:
                del U_poly[(j, s_key)]

    # 2. L_G(t, x) (Eq 1.3), Lhat_G(u) (Def 6.1), V_G(v) (Eq 6.2) via spanning forests
    L_poly = Counter()
    Lhat_poly = Counter()
    V_poly = Counter()
    for mask in range(1 << m_nl):
        par = list(range(n))
        def find(x):
            while par[x] != x:
                par[x] = par[par[x]]
                x = par[x]
            return x
        acyc = True
        f_adj = [[] for _ in range(n)]
        f_size = 0
        for idx in range(m_nl):
            if (mask >> idx) & 1:
                u, v = edges[idx]
                ru, rv = find(u), find(v)
                if ru == rv:
                    acyc = False
                    break
                par[rv] = ru
                f_adj[u].append((v, idx))
                f_adj[v].append((u, idx))
                f_size += 1
        if not acyc:
            continue
        comps = {}
        for v in range(n):
            comps.setdefault(find(v), []).append(v)
        eps = {r: 0 for r in comps}
        for v, lv in enumerate(loops):
            eps[find(v)] += lv
        for idx in range(m_nl):
            if (mask >> idx) & 1:
                continue
            u, v = edges[idx]
            ru, rv = find(u), find(v)
            if ru != rv:
                continue
            stack = [(u, -1, 10**9)]
            min_e = None
            while stack:
                cur, prev_v, cur_min = stack.pop()
                if cur == v:
                    min_e = cur_min
                    break
                for nxt, eidx in f_adj[cur]:
                    if nxt != prev_v:
                        stack.append((nxt, cur, min(cur_min, eidx)))
            if idx < min_e:
                eps[ru] += 1
        tot_eps = sum(eps.values())
        t_exp = m_tot - f_size - tot_eps
        L_poly[(t_exp, tuple(sorted(len(vs) - 1 + eps[r] for r, vs in comps.items())))] += 1
        Lhat_poly[tuple(sorted((len(vs), eps[r]) for r, vs in comps.items()))] += 1
        V_poly[tuple(sorted(eps[r] for r in comps))] += 1

    # 3. Generalized degree polynomial GD_G(q, r, t) (Eq 6.8) and bivariate Ising Z(G, x, y) (Eq 6.10)
    GD_poly = Counter()
    Z_poly = Counter()
    for smask in range(1 << n):
        sz = smask.bit_count()
        e_in, e_cross, e_out = 0, 0, 0
        for u, v in all_edges:
            iu, iv = (smask >> u) & 1, (smask >> v) & 1
            if iu and iv: e_in += 1
            elif iu or iv: e_cross += 1
            else: e_out += 1
        GD_poly[(sz, e_in, e_cross)] += 1
        # Ising spin sigma(v) = +1 if v in S else -1:
        # E(sigma) = (e_in + e_out) - e_cross = m_tot - 2 * e_cross, M(sigma) = 2 * sz - n
        Z_poly[(m_tot - 2 * e_cross, 2 * sz - n)] += 1

    return U_poly, Uext_poly, L_poly, Lhat_poly, V_poly, GD_poly, Z_poly

def verify_witness(title, n, e1, l1, e2, l2):
    print(f"\n=== {title} ===")
    iso = is_isomorphic(n, e1, l1, e2, l2)
    assert not iso, "ERROR: graphs are isomorphic!"
    L1_dc = loopy_dc(n, e1, l1)
    L2_dc = loopy_dc(n, e2, l2)
    U1, Ue1, L1_f, Lh1, V1, GD1, Z1 = exact_invariants_state_sum(n, e1, l1)
    U2, Ue2, L2_f, Lh2, V2, GD2, Z2 = exact_invariants_state_sum(n, e2, l2)

    # Cross-check independent implementations + reversed edge order!
    assert L1_dc == L1_f, "DC != Forest for G1"
    assert L2_dc == L2_f, "DC != Forest for G2"
    L1_rev = loopy_dc(n, list(reversed(e1)), l1)
    L2_rev = loopy_dc(n, list(reversed(e2)), l2)
    assert L1_dc == L1_rev and L2_dc == L2_rev, "Order dependence bug!"

    assert L1_dc == L2_dc, "L_G1 != L_G2!"
    assert Lh1 != Lh2, "Lhat_G1 == Lhat_G2!"
    assert Ue1 != Ue2, "Uext_G1 == Uext_G2!"
    assert GD1 != GD2, "GD_G1 == GD_G2!"

    print(f"G1: n={n}, |E_nonloop|={len(e1)}, loops={l1}, non-loop edges={e1}")
    print(f"G2: n={n}, |E_nonloop|={len(e2)}, loops={l2}, non-loop edges={e2}")
    print(f"  Non-isomorphic     : True (verified over all {math.factorial(n)} permutations)")
    print(f"  L_G1 == L_G2       : {L1_dc == L2_dc} ({len(L1_dc)} monomials, DC == Forest == RevDC)")
    print(f"  Lhat_G1 == Lhat_G2 : {Lh1 == Lh2}")
    print(f"  Uext_G1 == Uext_G2 : {Ue1 == Ue2}")
    print(f"  U_G1 == U_G2       : {U1 == U2}")
    print(f"  V_G1 == V_G2       : {V1 == V2}")
    print(f"  GD_G1 == GD_G2     : {GD1 == GD2}")
    print(f"  Ising Z1 == Z2     : {Z1 == Z2}")
    for lbl, p1, p2 in [("Lhat", Lh1, Lh2), ("Uext", Ue1, Ue2), ("U", U1, U2), ("GD", GD1, GD2), ("Ising Z", Z1, Z2)]:
        if p1 != p2:
            diffs = [(k, p1[k], p2[k]) for k in sorted(set(p1) | set(p2)) if p1[k] != p2[k]]
            print(f"  First {lbl} witness diff (of {len(diffs)}): {diffs[0]}")

if __name__ == "__main__":
    # Witness 1: Minimum vertex count (n=5) AND minimum edge count (m=8) AND single loop!
    # From Check 2:
    # G1: edges=[(0,1),(1,2),(1,3),(1,4),(2,3),(2,4)], em=81 (base-3: [0,0,0,0,1,0] -> (2,3) has mult 2), loop at v=2
    # G2: edges=[(0,1),(1,3),(1,4),(2,3),(2,4),(3,4)], em=3  (base-3: [0,1,0,0,0,0] -> (1,3) has mult 2), loop at v=1
    verify_witness(
        "WITNESS 1: 5 vertices, 8 edges total (1 double edge, 1 loop)",
        5,
        [(0,1), (1,2), (1,3), (1,4), (2,3), (2,3), (2,4)], (0, 0, 1, 0, 0),
        [(0,1), (1,3), (1,3), (1,4), (2,3), (2,4), (3,4)], (0, 1, 0, 0, 0),
    )

    # Witness 2: 5-vertex tree P_5 with loops (no parallel edges, no non-loop cycles!)
    verify_witness(
        "WITNESS 2: 5-vertex tree P_5 with loops (0,2,1,0,1) vs (0,1,0,2,1)",
        5,
        [(0,1), (1,2), (2,3), (3,4)], (0, 2, 1, 0, 1),
        [(0,1), (1,2), (2,3), (3,4)], (0, 1, 0, 2, 1),
    )

    # Witness 3: 6 vertices, NO parallel edges, ONLY 1 loop each!
    verify_witness(
        "WITNESS 3: 6 vertices, simple non-loop edges (7 edges) + 1 loop each",
        6,
        [(0,1), (0,2), (0,4), (1,2), (1,5), (2,3), (3,4)], (0, 1, 0, 0, 0, 0),
        [(0,1), (0,3), (0,4), (1,2), (1,5), (2,3), (3,4)], (0, 0, 0, 1, 0, 0),
    )
    print("\nALL INDEPENDENT EXACT ASSERTIONS PASSED!")
