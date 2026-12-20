"""Capacitated protection for ordered top-(n-2). All amounts are integers.
See notes/top-k-quota.md. No subset or cycle enumeration.
"""
from collections import Counter, deque
import json
import sys


def allocate(demand, menus, quota):
    """Return assignments or a violating Hall cut. Empty menus are allowed."""
    source, sink = object(), object()
    graph = {source: {}, sink: {}}

    def edge(u, v, c):
        if type(c) is not int or c < 0:
            raise ValueError("nonnegative integer capacities required")
        graph.setdefault(u, {})[v] = c
        graph.setdefault(v, {})[u] = 0

    total = sum(demand.values())
    for c, q in quota.items():
        edge((1, c), sink, q)
    for j, d in demand.items():
        edge(source, (0, j), d)
        for c in menus[j]:
            if c not in quota:
                raise ValueError("slot has no stated quota")
            edge((0, j), (1, c), total + 1)

    # Shortest augmenting paths, with identical copies grouped by menu.
    while True:
        parent, queue = {source: None}, deque([source])
        while queue and sink not in parent:
            u = queue.popleft()
            for v, left in graph[u].items():
                if left and v not in parent:
                    parent[v] = u
                    queue.append(v)
        if sink not in parent:
            break
        v, add = sink, total
        while v != source:
            u = parent[v]
            add = min(add, graph[u][v])
            v = u
        v = sink
        while v != source:
            u = parent[v]
            graph[u][v] -= add
            graph[v][u] += add
            v = u

    if any(graph[source].values()):
        slots = {c for c in quota if (1, c) in parent}
        forced = sum(d for j, d in demand.items() if set(menus[j]) <= slots)
        budget = sum(quota[c] for c in slots)
        if forced <= budget:
            raise AssertionError("invalid cut")
        return None, dict(slots=sorted(slots), forced=forced, budget=budget)
    allocation = {j: {c: graph[1, c][0, j] for c in menus[j]} for j in demand}
    used = Counter()
    for j, row in allocation.items():
        if sum(row.values()) != demand[j] or min(row.values(), default=0) < 0:
            raise AssertionError("unbalanced assignment")
        used.update(row)
    if any(used[c] > q for c, q in quota.items()):
        raise AssertionError("quota exceeded")
    return allocation, None


def veto(ballots, ranks, pool, charged, copies):
    """Veto in batches. charged[i] maps the unprotected name to a copy count."""
    tokens = Counter()
    for r in ballots:
        tokens[next(a for a in r if a in pool)] += copies
    for rank, row in zip(ranks, charged, strict=True):
        if sum(row.values()) != copies:
            raise AssertionError("wrong number of copies")
        for a, left in row.items():
            while left:
                label = max(tokens, key=lambda b: (rank[b], b != a, b))
                amount = min(left, tokens[label])
                tokens[label] -= amount
                left -= amount
                if not tokens[label]:
                    del tokens[label]
    return label


def budgets(size, copies, t, h):
    """Select one admissible (ordinary, exceptional) quota, in scaled counts."""
    N, T, H = size * copies, t * copies, h * copies
    M = N - T
    if 2*T < N or not 0 <= H <= T:
        raise ValueError("each name in the pool must have at least half coverage")
    base = min(M//2, 3*N//13)
    # Favor plans that permit the greatest total charge, then more exceptions.
    B, E = base, 0
    free = max(N//7, M-H-1)
    B, E = max((B, E), (free, free))
    # Maximum ordinary rate 1/2. Take the entire ordinary half where
    # the endpoint inequalities also allow a positive exceptional budget.
    room = min((5*H-N)//8, (13*(T+H)-10*N)//8, (5*(T+H)-2*N-4*M)//16)
    if room >= 0:
        B, E = max((B, E), (M//2 + room, room))
    if not (B < M-H or 7*B <= N or (E == 0 and 2*B <= M and 13*B <= 3*N)
            or (N+8*E <= 5*H and 2*N+8*(B+E) <= 5*(T+H) and 10*N+8*E <= 13*(T+H))):
        raise AssertionError("unsafe budget")
    return B-E, E


def certify(ballots, ranks, targets):
    """Return a locally safe edge or a cut for these particular budgets."""
    n, size, k = len(ranks[0]), len(ballots), len(ballots[0])
    pool = set(targets)
    if n != k+2 or len(pool) < 3 or any(b not in pool or b == a for a,b in targets.items()):
        raise ValueError("need a closed target map without loops on at least three names")
    # Exact denominators for the half, 1/7, 3/13 and endpoint constraints.
    copies = 16*7*13
    quota = {}
    for a in range(n):
        ordinary, extra = 0, copies*size
        if a in pool:
            b = targets[a]
            ordinary, extra = budgets(size, copies, sum(r[a] < k for r in ranks),
                                      sum(r[a] < r[b] for r in ranks))
        quota[a, 0], quota[a, 1] = ordinary, extra
    demand, menus = {}, {}
    for i, row in enumerate(ranks):
        a,b = (j for j, rank in enumerate(row) if rank == k)
        for x in (a,b):
            demand[i,x] = copies//2
            menus[i,x] = ((x,0),(a,1),(b,1))
    assignment, cut = allocate(demand, menus, quota)
    result = dict(copies=copies, budgets=[[quota[a,0], quota[a,1]] for a in range(n)])
    if cut is not None:
        return dict(result, cut=cut)
    fees = [Counter() for _ in ballots]
    for (i,_), row in assignment.items():
        for (a,_), count in row.items():
            fees[i][a] += count
    w = veto(ballots, ranks, pool, fees, copies)
    return dict(result, edge=[w, targets[w]], charges=[sorted(row.items()) for row in fees])


def six(ballots, ranks, targets):
    """One simultaneous 4:2 or 3:3 split. Return an edge if the mean test applies."""
    k, size = len(ballots[0]), len(ballots)
    donors = {a for a,b in targets.items()
              if 3*sum(r[a] < r[b] for r in ranks) < sum(r[a] == k for r in ranks)}
    fees = []
    for r in ranks:
        a,b = (i for i,v in enumerate(r) if v == k)
        extra = int(a in donors)-int(b in donors)
        fees.append({a:3+extra, b:3-extra})
    w = veto(ballots, ranks, set(targets), fees, 6)
    if w in donors:
        raise AssertionError("a donor cannot win")
    cost = sum(row.get(w, 0) for row in fees)
    return w if 13*cost <= 18*size else None


if __name__ == "__main__":
    req = json.load(sys.stdin)
    ballots = req["ballots"]
    k = len(ballots[0])
    ranks = []
    for vote in ballots:
        if (len(vote) != k or len(set(vote)) != k or
                any(type(a) is not int or not 0 <= a < k+2 for a in vote)):
            raise ValueError("invalid ballot")
        r = [k]*(k+2)
        for j,a in enumerate(vote):
            r[a] = j
        ranks.append(r)
    targets = {a:b for a,b in enumerate(req["targets"]) if b is not None}
    if len(req["targets"]) != k+2 or any(type(b) is not int for b in targets.values()):
        raise ValueError("one target or null per candidate")
    print(json.dumps(certify(ballots, ranks, targets), indent=2))
