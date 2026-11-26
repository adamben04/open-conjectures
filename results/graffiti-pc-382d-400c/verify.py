"""Exact WOWII #382d and #400c checks; Python standard library only."""

import argparse
import json
from collections import deque
from itertools import combinations
from pathlib import Path


def graph_382d():
    # Keep these squares of the 4-by-6 rook board, in row-major order.
    squares = [(0, 5)] + [(r, c) for r in range(1, 4) for c in range(6)
                          if (r, c) != (1, 0)]
    edges = [(i, j) for i, j in combinations(range(len(squares)), 2)
             if any(x == y for x, y in zip(squares[i], squares[j]))]
    edges += [(squares.index(s), 18) for s in [(0, 5), (1, 1), (2, 2), (3, 3)]]
    return 19, edges


CROSS = [
    (2, 12), (3, 13), (3, 33), (4, 14), (4, 19), (4, 38), (5, 15), (5, 16),
    (5, 28), (5, 29), (6, 16), (6, 18), (6, 19), (6, 27), (6, 36), (7, 17),
    (7, 18), (7, 27), (7, 37), (7, 38), (7, 39), (8, 15), (8, 18), (8, 26),
    (8, 29), (8, 37), (8, 38), (8, 39), (9, 15), (9, 17), (9, 18), (9, 19),
    (9, 26), (9, 29), (9, 36), (9, 39), (13, 23), (14, 25), (14, 27), (15, 34),
    (16, 27), (16, 28), (16, 35), (17, 26), (17, 28), (17, 38), (17, 39), (18, 35),
    (18, 36), (18, 39), (19, 26), (19, 27), (19, 28), (19, 29), (19, 38), (22, 32),
    (23, 33), (24, 34), (24, 36), (24, 39), (25, 35), (25, 37), (25, 39), (26, 36),
    (27, 37), (28, 34), (28, 37), (28, 38), (29, 35), (29, 37), (29, 38), (29, 39),
]


def graph_400c():
    edges = [e for b in range(0, 40, 10) for e in combinations(range(b, b + 10), 2)]
    return 40, edges + CROSS


def neighbors(n, edges):
    out = [set() for _ in range(n)]
    for u, v in edges:
        assert 0 <= u < v < n and v not in out[u]
        out[u].add(v)
        out[v].add(u)
    return out


def eccentricities(adj):
    answer = []
    for u in range(len(adj)):
        dist = {u: 0}
        queue = deque([u])
        while queue:
            v = queue.popleft()
            for w in adj[v] - dist.keys():
                dist[w] = dist[v] + 1
                queue.append(w)
        assert len(dist) == len(adj), "Disconnected graph"
        answer.append(max(dist.values()))
    return answer


def alpha(adj, vertices):
    for k in range(len(vertices), -1, -1):
        for s in combinations(vertices, k):
            if all(v not in adj[u] for u, v in combinations(s, 2)):
                return k
    raise AssertionError("the empty set is independent")


def two_dominates(adj, vertices):
    s = set(vertices)
    return all(v in s or len(n & s) >= 2 for v, n in enumerate(adj))


def check_382d(n, edges):
    adj = neighbors(n, edges)
    diam = max(eccentricities(adj))
    ind = alpha(adj, range(n))
    # Def. 4: take an independent set in the open neighborhood, with
    # adjacency inherited from G (not in its complement or among two-hop neighbors).
    local = [alpha(adj, s) for s in adj]
    x = [v for v in range(n) if local[v] == max(local)]
    gamma = next(k for k in range(n + 1)
                 if any(two_dominates(adj, s) for s in combinations(range(n), k)))
    assert (n, len(edges), diam, ind, x, gamma) == (19, 63, 2, 4, [18], 6)
    assert 2 * gamma > diam * (ind + len(x))
    print(f"#382d: n={n}, m={len(edges)}, diam={diam}, alpha={ind}, X={x}, "
          f"gamma_2={gamma} > {diam * (ind + len(x)) // 2}")
    print(f"  local independence by vertex: {local}")


def check_400c(n, edges):
    adj = neighbors(n, edges)
    eccentricities(adj)  # checks all-pairs reachability
    degree = [len(s) for s in adj]
    disparity = min(len({degree[u] for u in s}) for s in adj)
    ranked = sorted(degree)
    m = len(edges)
    assert sum(ranked) == 2 * m
    a = max(k for k in range(n + 1) if sum(ranked[:k]) <= m)
    # Each block has two different vertices with no external neighbors.
    # If the block contains at most one chosen vertex, one of those two
    # vertices is outside the chosen set and has at most one chosen neighbor.
    # Disjoint blocks therefore require two chosen vertices each.
    witness = []
    for b in range(0, n, 10):
        block = set(range(b, b + 10))
        assert adj[b] == block - {b} and adj[b + 1] == block - {b + 1}
        witness += [b, b + 1]
    assert two_dominates(adj, witness)
    gamma = len(witness)
    assert (n, m, a, disparity, gamma) == (40, 252, 23, 9, 8)
    assert sum(ranked[:23]) == 243 and sum(ranked[:24]) == 256
    assert gamma > (3 * a) // disparity
    print(f"#400c: n={n}, m={m}, A={a}, disp_min={disparity}, "
          f"gamma_2={gamma} > {(3 * a) // disparity}")
    print("  23 and 24 degree prefixes: 243 <= 252 < 256")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lane-json", type=Path, help="also compare exact edges with Lane 2")
    args = parser.parse_args()
    lane = json.loads(args.lane_json.read_bytes()) if args.lane_json else None
    for label, graph, check in [("382d_smallest_n19", graph_382d, check_382d),
                                ("400c_smallest_n40", graph_400c, check_400c)]:
        n, edges = graph()
        if lane is not None:
            assert n == lane[label]["n"] and sorted(map(list, edges)) == lane[label]["edges"]
        check(n, edges)


if __name__ == "__main__":
    main()
