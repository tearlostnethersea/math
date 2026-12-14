"""Exact verification of the 22-vertex example. Python standard library only."""
from collections import deque
from itertools import combinations

k = 4
C = ['a'] + [f'{s}{i}' for i in range(1, k+1) for s in 'bc']
edges = list(combinations(C, 2))
for i in range(1, k+1):
    u,y,z,b,c = (s+str(i) for s in 'uyzbc')
    edges.extend([('x',u), (u,'a'), (u,y), (y,z), (y,b), (z,c)])
V = sorted({v for e in edges for v in e})
G = {v:set() for v in V}
for u,v in edges:
    if u == v or u in G[v]:
        raise ValueError((u,v))
    G[u].add(v)
    G[v].add(u)
H = {v:set(V)-G[v]-{v} for v in V}


def distances(v):
    d = {v:0}
    q = deque([v])
    while q:
        a = q.popleft()
        for b in G[a]:
            if b not in d:
                d[b] = d[a]+1
                q.append(b)
    if len(d) != len(V):
        raise ValueError('disconnected')
    return d


def independence(s):
    if not s:
        return 0
    v = max(s, key=lambda w:len(H[w]&s))
    r = s-{v}
    return max(independence(r), 1+independence(r-H[v]))


def minimum_total():
    masks = [sum(1 << V.index(w) for w in G[v]) for v in V]
    full = (1<<len(V))-1
    tested = 0
    for size in range(len(V)+1):
        for idx in combinations(range(len(V)), size):
            mask = 0
            for j in idx:
                mask |= masks[j]
            if mask == full:
                return size, [V[j] for j in idx], tested
            tested += 1
    raise ValueError('no total dominating set')


if __name__ == '__main__':
    print('vertices', len(V), 'edges',len(edges))
    print('edges:', ' '.join(a+'-'+b for a,b in edges))
    even = {v:sum(d%2 == 0 for d in distances(v).values()) for v in V}
    local = {v:independence(H[v]) for v in V}
    freq = sum(a == max(local.values()) for a in local.values())
    print('even counts including self', even)
    print('local independence in complement', local)
    t, witness, tested = minimum_total()
    print('total domination', t, 'witness', witness, 'failed subsets before witness',tested)
    print('rhs with self', min(even.values())+freq, 'without self', min(even.values())-1+freq)
    if (t, min(even.values()), max(local.values()), freq) != (8,6,9,1):
        raise AssertionError('unexpected result')
