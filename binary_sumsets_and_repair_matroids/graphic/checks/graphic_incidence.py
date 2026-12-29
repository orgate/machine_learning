#!/usr/bin/env python3
"""Exhaustive tests of reduced incidence span and constructive path decomposition.
Vertex 0 is root. The graph is simple in this test; the theorem also allows
arbitrary edge relations, including loops and directed edge occurrences.
"""
from itertools import combinations
from collections import deque


def delta(v):
    return 0 if v == 0 else 1 << (v - 1)


def xor_span(edges):
    out = {0}
    for a, b in edges:
        e = delta(a) ^ delta(b)
        out |= {x ^ e for x in out}
    return out


def components_and_paths(n, edges):
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    rep = [-1] * n
    parent = [-1] * n
    for a in range(n):
        if rep[a] >= 0:
            continue
        rep[a] = a
        parent[a] = a
        q = deque([a])
        while q:
            v = q.popleft()
            for w in adj[v]:
                if rep[w] < 0:
                    rep[w] = a
                    parent[w] = v
                    q.append(w)
    return rep, parent


def verify_graph(n, edges):
    rep, parent = components_and_paths(n, edges)
    blocks = {}
    for v in range(1, n):
        if rep[v] != 0:
            blocks[rep[v]] = blocks.get(rep[v], 0) | delta(v)
    span = xor_span(edges)
    count = 0
    for x in range(1 << (n - 1)):
        even = all((x & b).bit_count() % 2 == 0 for b in blocks.values())
        assert even == (x in span), (n, edges, x)
        # Path telescoping for every vertex, not just those selected by x.
        for v in range(n):
            z, w = 0, v
            while w != parent[w]:
                z ^= delta(w) ^ delta(parent[w])
                w = parent[w]
            assert z == delta(v) ^ delta(rep[v])
        # For every parity-zero x, explicitly reconstruct it from paths.
        if even:
            z = 0
            for v in range(1, n):
                if x & delta(v):
                    w = v
                    while w != parent[w]:
                        z ^= delta(w) ^ delta(parent[w])
                        w = parent[w]
            assert z == x
            count += 1
    assert len(span) == 1 << (n - 1 - len(blocks))
    return len(span), count, len(blocks)


def main():
    graphs = targets = witnesses = disconnected = 0
    for n in range(1, 6):
        all_edges = list(combinations(range(n), 2))
        for mask in range(1 << len(all_edges)):
            edges = [e for i, e in enumerate(all_edges) if mask >> i & 1]
            size, count, blocks = verify_graph(n, edges)
            graphs += 1
            targets += 1 << (n - 1)
            witnesses += count
            disconnected += blocks > 0
    print(f'PASS: all {graphs} labeled simple graphs on 1–5 vertices (root fixed), {targets} graph/target comparisons, {witnesses} explicit edge-sum reconstructions, {disconnected} disconnected graphs.')
    print('PASS: component parity equivalence, path telescoping, rank by rootless-component count.')


if __name__ == '__main__':
    main()
