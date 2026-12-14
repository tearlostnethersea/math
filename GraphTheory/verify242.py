"""Verify 2 gamma_t >= diameter + c(T[N[S]]) for nonisomorphic trees."""
import sys
from itertools import combinations
import networkx as nx


def total_domination(g):
    # State (x,y): root selected iff x, dominated by a child iff y.
    # Every non-root is already totally dominated in its subtree with root.
    def visit(v, parent):
        tab = {(0, 0): 0, (1, 0): 1}
        for u in g[v]:
            if u == parent:
                continue
            sub = visit(u, v)
            out = {}
            for (x, y), a in tab.items():
                for (z, w), b in sub.items():
                    if x or w:
                        key = x, y | z
                        out[key] = min(out.get(key, len(g)+1), a+b)
            tab = out
        return tab
    return min(a for (x,y), a in visit(next(iter(g)), None).items() if y)


def brute(g):
    for k in range(2, len(g)+1):
        for choice in combinations(g, k):
            if len(set().union(*(set(g[v]) for v in choice))) == len(g):
                return k


def check(g):
    s = {v for v in g if g.degree(v) == 2}
    closed = s.union(*(set(g[v]) for v in s))
    c = nx.number_connected_components(g.subgraph(closed))
    d = nx.diameter(g)
    t = total_domination(g)
    if len(g) <= 10 and t != brute(g):
        raise AssertionError(('DP', list(g.edges())))
    gap = 2*t - d - c
    if gap < 0:
        raise AssertionError((list(g.edges()), t, d, c))
    return gap


if __name__ == '__main__':
    total = 0
    print('n trees equality min_gap')
    for n in range(2, int(sys.argv[1]) + 1 if len(sys.argv)>1 else 17):
        gaps = [check(g) for g in nx.nonisomorphic_trees(n)]
        print(n, len(gaps), gaps.count(0), min(gaps), flush=True)
        total += len(gaps)
    print('total', total)
