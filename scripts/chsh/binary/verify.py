"""Check the two finite witnesses directly from won events. No LP solver."""
from itertools import product, combinations
from pathlib import Path
import json


def det_bareiss(rows):
    a = [row[:] for row in rows]
    sign = prev = 1
    n = len(a)
    for k in range(n - 1):
        pivot = next((i for i in range(k, n) if a[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            sign *= -1
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                v = a[k][k] * a[i][j] - a[i][k] * a[k][j]
                a[i][j], rem = divmod(v, prev)
                assert rem == 0
        prev = a[k][k]
    return sign * a[-1][-1]


def pattern(row):
    # Each entry is the sign that wins. 0 wins on both letters.
    if len(row) == 3:
        return row, [1]*3, [[-1 if j == i else 1 for j in range(3)]
                              for i in range(3)], 1
    if len(row) == 4:
        return row, [1]*4, [[1]*4, [-1]*4], 2
    assert len(row) == 5
    r = row[1:] if row[0] == 0 else row
    m = len(r) - 3
    return r, [1, 1, 2]+[2]*m, [
        [1, 1, 1]+[1]*m, [1, 1, -1]+[-1]*m, [-1]*3+[0]*m], 2


def check(n):
    data = json.loads(Path(__file__).with_name(f'final{n}.json').read_text())
    cube = list(product([1,-1], repeat=n))
    assert len(data) == len(cube)
    columns, weights = [], []
    for row, lam in data:
        assert type(lam) is int and lam > 0
        r, w, events, factor = pattern(row)
        assert len(set(map(abs, r))) == len(r) and all(1 <= abs(i) <= n for i in r)
        k, m = len(events), len(r)
        ties, col = {}, []
        equations = []
        for point in cube:
            word = tuple((1 if i > 0 else -1)*point[abs(i)-1] for i in r)
            scores = [[int(x == b or x == 0) for x,b in zip(ev,word)] for ev in events]
            value = [sum(a*b for a,b in zip(w,v)) for v in scores]
            best = max(value)
            col.append(factor*best)
            for a,b in combinations([i for i in range(k) if value[i]==best],2):
                ties.setdefault((a,b),[]).append(word)
                equations.append(tuple(x-y for x,y in zip(scores[a], scores[b])))
        # A spanning tree of tied answers with variation in each relevant bit.
        reached = {0}
        for _ in range(k):
            for (a,b), words in ties.items():
                if a not in reached and b not in reached:
                    continue
                if all(len(set(v)) == 2 for v in zip(*words)):
                    reached.update((a,b))
        assert len(reached) == k
        # Nonzero minor of the within-row tie equations.
        assert all(sum(x*y for x,y in zip(e,w))==0 for e in equations)
        assert any(det_bareiss([list(e[:-1]) for e in es])
                   for es in combinations(sorted(set(equations)), m-1))
        columns.append(col)
        weights.append(lam)
    matrix = list(map(list,zip(*columns)))
    sums = {sum(x*y for x,y in zip(row,weights)) for row in matrix}
    assert len(sums) == 1
    determinant = det_bareiss(matrix)
    assert determinant != 0
    print(f'n={n} rows={len(data)} constant={sums.pop()} determinant={determinant}')
    print('tie connectivity, coordinate variation, weight rigidity: OK')


if __name__ == '__main__':
    check(4)
    check(5)
